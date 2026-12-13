# -*- coding: utf-8 -*-
# Saki Social Pro — runtime de interacciones con transporte AltAmino.
# Configuración editable: COMMUNITY_LINKS, WALL_WELCOME_ENABLED y los intervalos.
# Los TXT originales tienen prioridad y se leen sin modificar. No se persiste historial.
"""Saki Social Pro: Bot de bienvenida en el muro y acciones básicas.
Proximamente Nuevas funciones
"""
import os
import sys
import time
import random
import re
import base64
import unicodedata
from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from contextvars import ContextVar
from datetime import datetime
from dataclasses import dataclass
from types import MappingProxyType
from typing import Final, Hashable
from getpass import getpass
from io import BytesIO
from pathlib import Path
from threading import Event, Lock, Semaphore, Thread
import altamino
from altamino.utils.generators import Generator
try:
    from PIL import Image
except ImportError:
    Image = None
COMMUNITY_LINKS = ['https://altamino.top/c/anime-es']
BASE_DIR = Path(__file__).resolve().parent
COMMUNITIES_FILE = BASE_DIR / 'bienvenida_comunidades.txt'
WALL_WELCOME_MESSAGE_FILE = BASE_DIR / 'bienvenida_muro.txt'
DEVICE_ID_FILE = BASE_DIR / 'altamino_device_id.txt'
IMAGE_DIR = BASE_DIR / 'bot_imagenes'
WALL_WELCOME_ENABLED = false
WALL_WELCOME_SCAN_SECONDS = 120
WALL_WELCOME_COMMENT_DELAY_SECONDS = 3
WALL_WELCOME_MAX_PER_SCAN = 5
PAGE_SIZE = 100
MAX_IMAGE_BYTES = 650 * 1024
MAX_LOCAL_IMAGE_BYTES = 8 * 1024 * 1024
PRESENCE_REFRESH_SECONDS = 60
CHAT_REGISTRY_REFRESH_SECONDS = 90
COMMAND_COOLDOWN = 2.0
MAX_WORKERS = 3
MAX_EVENT_IDS = 512
EVENT_TTL_SECONDS = 180

@dataclass(frozen=True, slots=True)
class InteractionSpec:
    asset_namespace: str
    template: str
    aliases: tuple[str, ...]
_INTERACTION_SCHEMA: Final = (InteractionSpec('pat', '🐾 {actor} le ha dado pat a {target}.', ('!pat',)), InteractionSpec('abrazo', '🫂 {actor} le dio un abrazo a {target}.', ('!abrazo', '!hug', '!abrazar')), InteractionSpec('saludo', '👋 {actor} saludó a {target}.', ('!saludo', '!wave')), InteractionSpec('choca', '🙌 {actor} chocó los cinco con {target}.', ('!choca', '!highfive')), InteractionSpec('aplauso', '👏 {actor} aplaudió a {target}.', ('!aplauso',)), InteractionSpec('consuelo', '💛 {actor} le dio ánimos a {target}.', ('!consuelo',)), InteractionSpec('beso', '😘 {actor} le mandó un beso a {target}.', ('!beso',)), InteractionSpec('apapacho', '🫂 {actor} le dio un apapacho a {target}.', ('!apapacho',)), InteractionSpec('poke', '👉 {actor} le dio un toque a {target}.', ('!poke',)), InteractionSpec('animar', '✨ {actor} animó a {target}.', ('!animar',)), InteractionSpec('cumplido', '🌟 {actor} le dedicó un cumplido a {target}.', ('!cumplido',)), InteractionSpec('baila', '💃 {actor} bailó con {target}.', ('!baila',)))
_INTERACTION_INDEX: Final = MappingProxyType({alias: spec for spec in _INTERACTION_SCHEMA for alias in spec.aliases})
_CONTROL_ALIASES: Final = frozenset(('!ayuda', '!comandos'))

def _encode_media_under_budget(image_bytes: bytes, max_bytes: int=MAX_IMAGE_BYTES) -> bytes:
    """Reduce a static image or animated GIF to the upload limit when needed."""
    max_bytes = max(64 * 1024, int(max_bytes))
    if len(image_bytes) <= max_bytes:
        return image_bytes
    if Image is None:
        raise RuntimeError(f'La imagen supera {max_bytes // 1024} KiB. Para comprimirla automáticamente instala Pillow: py -m pip install Pillow')
    try:
        with Image.open(BytesIO(image_bytes)) as source:
            image_format = (source.format or '').upper()
            is_gif = image_format == 'GIF'
            width, height = source.size
            if width * height * getattr(source, 'n_frames', 1) > 35000000:
                raise ValueError('Imagen o GIF demasiado complejo para la versión ligera.')
            if is_gif:
                frames = []
                durations = []
                for frame_index in range(source.n_frames):
                    source.seek(frame_index)
                    frames.append(source.convert('RGBA').copy())
                    durations.append(source.info.get('duration', 100))
                loop = source.info.get('loop', 0)
                animated = True
            else:
                source.load()
                frames = [source.copy()]
                durations = []
                loop = 0
                animated = False
    except Exception as exc:
        raise ValueError(f'No se pudo leer o comprimir la imagen: {exc}') from exc
    scales = (1.0, 0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2)
    color_counts = (256, 192, 128, 96, 64, 48, 32, 16)
    if animated:
        for scale in scales:
            target_size = (max(1, int(width * scale)), max(1, int(height * scale)))
            for colors in color_counts:
                optimized_frames = []
                for frame in frames:
                    resized = frame.resize(target_size, Image.Resampling.LANCZOS)
                    quantized = resized.convert('P', palette=Image.Palette.ADAPTIVE, colors=colors)
                    optimized_frames.append(quantized)
                output = BytesIO()
                optimized_frames[0].save(output, format='GIF', save_all=True, append_images=optimized_frames[1:], duration=durations, loop=loop, optimize=True, disposal=2)
                candidate = output.getvalue()
                if len(candidate) <= max_bytes:
                    return candidate
    else:
        original = frames[0]
        has_alpha = original.mode in {'RGBA', 'LA'} or 'transparency' in original.info
        output_format = image_format if image_format in {'PNG', 'JPEG'} else 'PNG' if has_alpha else 'JPEG'
        for scale in scales:
            target_size = (max(1, int(width * scale)), max(1, int(height * scale)))
            resized = original.resize(target_size, Image.Resampling.LANCZOS)
            for colors in color_counts:
                output = BytesIO()
                if output_format == 'JPEG':
                    resized.convert('RGB').save(output, format='JPEG', quality=max(25, 92 - (256 - colors) // 4), optimize=True, progressive=True)
                else:
                    resized.convert('RGBA').quantize(colors=colors, method=Image.Quantize.FASTOCTREE).save(output, format='PNG', optimize=True)
                candidate = output.getvalue()
                if len(candidate) <= max_bytes:
                    return candidate
    raise ValueError(f'No se pudo reducir esta imagen o GIF a {max_bytes // 1024} KiB; prueba con una resolución o duración menor.')

def _resolve_ndc_namespace(client: altamino.Client, value: str) -> str:
    value = value.strip()
    if value.lower().startswith('x') and value[1:].isdigit():
        return value[1:]
    if value.isdigit():
        return value
    community = client.get_from_link(value)
    if not community.comId:
        raise ValueError('No se pudo obtener el ID de la comunidad desde el enlace.')
    return str(community.comId)

def _enumerate_joined_threads(client: altamino.Client, com_id: str) -> list:
    """Get joined chats directly from the community-scoped endpoint."""
    chats = []
    start = 0
    while True:
        response = client.req.make_request('GET', f'/x{com_id}/s/chat/thread?type=joined-me&start={start}&size={PAGE_SIZE}').json()
        thread_list = response.get('threadList', []) if isinstance(response, dict) else []
        page = [altamino.respObject.Chat(item) for item in thread_list]
        chats.extend((chat for chat in page if chat.chatId))
        if len(thread_list) < PAGE_SIZE:
            break
        start += len(thread_list)
    return chats

def _load_wall_template() -> str:
    """Lee la plantilla del muro o usa un saludo predeterminado para la comunidad."""
    default = '¡Hola, {usuario}! ✨ Te doy la bienvenida a nuestra comunidad ANIME-ES. Lee las reglas, pásate por el chat y disfruta tu estancia. ¡Nos alegra tenerte aquí!'
    try:
        message = WALL_WELCOME_MESSAGE_FILE.read_text(encoding='utf-8-sig').strip()
    except FileNotFoundError:
        return default
    if not message:
        return default
    if '{usuario}' not in message:
        message += '\n\n Gracias por unirte: {usuario}'
    return message

def _normalize_wall_identity(nickname: str) -> str:
    """Reduce nombres con caracteres decorativos a texto aceptable para comentarios."""
    normalized = unicodedata.normalize('NFKC', str(nickname or ''))
    allowed_punctuation = set(" .,_-'!")
    cleaned = ''.join((char for char in normalized if char.isalnum() or char.isspace() or char in allowed_punctuation))
    cleaned = re.sub('\\s+', ' ', cleaned).strip(" .,_-'!")
    return cleaned[:40] or 'nuevo miembro'

def _coerce_event_epoch_ms(message) -> int | None:
    raw_timestamp = getattr(message, 'createdTime', None)
    if isinstance(raw_timestamp, (int, float)):
        value = int(raw_timestamp)
        return value if value > 10 ** 11 else value * 1000
    if isinstance(raw_timestamp, str) and raw_timestamp.strip():
        value = raw_timestamp.strip()
        try:
            numeric = int(value)
            return numeric if numeric > 10 ** 11 else numeric * 1000
        except ValueError:
            try:
                parsed = datetime.fromisoformat(value.replace('Z', '+00:00'))
                if parsed.tzinfo is None:
                    parsed = parsed.replace(tzinfo=datetime.now().astimezone().tzinfo)
                return int(parsed.timestamp() * 1000)
            except ValueError:
                return None
    return None

def _resolve_community_configuration():
    if COMMUNITIES_FILE.is_file():
        links = [line.strip() for line in COMMUNITIES_FILE.read_text(encoding='utf-8-sig').splitlines() if line.strip() and (not line.lstrip().startswith('#'))]
        if links:
            return links
    return COMMUNITY_LINKS

def _resolve_session_device():
    value = os.getenv('ALTAMINO_DEVICE_ID', '').strip()
    if not value and DEVICE_ID_FILE.is_file():
        value = DEVICE_ID_FILE.read_text(encoding='utf-8').strip()
    if not value:
        print('[Login] Device ID temporal. Para reutilizarlo, configura ALTAMINO_DEVICE_ID o usa el TXT original.')
        value = Generator.gen_deviceId()
    return value

def _normalize_display_identity(value):
    return str(value or 'Usuario').replace('<@', '').replace('@>', '').replace('\n', ' ')[:80]

def _extract_single_mention(event, argument):
    ids = list(dict.fromkeys(getattr(event.message, 'mentionUserIds', None) or []))
    if len(ids) != 1:
        return None
    name = ''.join((c for c in argument if unicodedata.category(c) != 'Cf'))
    return (str(ids[0]), _normalize_display_identity(name.strip().lstrip('@').replace('<@', '').replace('@>', '') or 'usuario'))
COMMANDS: Final = frozenset(_INTERACTION_INDEX) | _CONTROL_ALIASES
HELP = '[B]SAKI SOCIAL PRO · INTERACCIONES SOCIALES\n\n🐾 !pat · !abrazo (!hug, !abrazar) · !saludo (!wave) · !choca (!highfive)\n!aplauso · !consuelo · !beso · !apapacho · !poke · !animar · !cumplido · !baila\n\nUsa una mención: !pat @usuario.\n!ayuda · !comandos. Sin contadores ni historial.'

class _TemporalIndex(OrderedDict):
    __slots__ = ('_ttl', '_capacity')

    def __init__(self, ttl: float, capacity: int = MAX_EVENT_IDS):
        super().__init__()
        self._ttl, self._capacity = ttl, capacity

    def expire(self, epoch: float) -> None:
        while self and epoch - next(iter(self.values())) >= self._ttl:
            self.popitem(last=False)

    def register(self, identity: Hashable, epoch: float) -> None:
        self[identity] = epoch
        self.move_to_end(identity)
        while len(self) > self._capacity:
            self.popitem(last=False)


class SocialInteractionRuntime:

    def __init__(self, client, communities, template):
        self.client = client
        self.communities = communities
        self.template = template
        self.stop = Event()
        self.context = ContextVar('community', default='')
        self.lock = Lock()
        self.registry = set()
        self.events = _TemporalIndex(EVENT_TTL_SECONDS)
        self.cooldowns = _TemporalIndex(COMMAND_COOLDOWN)
        self.wall_seen = {}
        self.wall_pending = {}
        self.pool = ThreadPoolExecutor(max_workers=MAX_WORKERS, thread_name_prefix='saki')
        self.slots = Semaphore(MAX_WORKERS)
        self.started_ms = int(time.time() * 1000)

    def _active_namespace(self):
        return self.context.get()

    def _active_transport(self):
        return self.communities[self.context.get()]

    def _emit_text(self, chat_id, text, mention_user_ids=None):
        self._active_transport().send_message(chatId=chat_id, message=unicodedata.normalize('NFC', text), mentionUserIds=mention_user_ids)

    def _reconcile_thread_registry(self):
        for cid in self.communities:
            try:
                chats = _enumerate_joined_threads(self.client, cid)
                new = {(cid, str(chat.chatId)) for chat in chats if chat.chatId}
                with self.lock:
                    self.registry = {key for key in self.registry if key[0] != cid} | new
            except Exception as exc:
                print(f'[Chats] No se pudo actualizar x{cid}: {type(exc).__name__}')

    def _registry_reconciliation_loop(self):
        while not self.stop.wait(CHAT_REGISTRY_REFRESH_SECONDS):
            self._reconcile_thread_registry()

    def _reconcile_recent_members(self, cid):
        sub = self.communities[cid]
        payload = sub.req.make_request('GET', f'/x{cid}/s/user-profile?type=recent&start=0&size={PAGE_SIZE}').json()
        rows = payload.get('userProfileList', [])
        if not rows:
            return
        members = {str(row.get('uid') or row.get('userId')): str(row.get('nickname') or 'nuevo miembro') for row in rows if isinstance(row, dict) and (row.get('uid') or row.get('userId'))}
        if not members:
            return
        if cid not in self.wall_seen:
            self.wall_seen[cid] = set(members)
            self.wall_pending[cid] = OrderedDict()
            print(f'[Muro] x{cid}: línea base en RAM ({len(members)} perfiles).')
            return
        pending = self.wall_pending[cid]
        for uid in reversed(members):
            if uid != str(self.client.userId) and uid not in self.wall_seen[cid]:
                pending.setdefault(uid, members[uid])
        self.wall_seen[cid] = set(members)
        for uid in list(pending):
            if uid not in members:
                pending.pop(uid, None)
        for uid, nick in list(pending.items())[:WALL_WELCOME_MAX_PER_SCAN]:
            if self.stop.is_set():
                return
            text = self.template.replace('{usuario}', _normalize_wall_identity(nick))
            endpoint = f'/x{cid}/s/user-profile/{uid}/comment'
            try:
                comments = sub.req.make_request('GET', endpoint + '?sort=newest&start=0&size=15').json().get('commentList', [])
                if not isinstance(comments, list):
                    raise ValueError('Lista de comentarios inválida')
                prefix = self.template.split('{usuario}', 1)[0].strip()
                suffix = self.template.rsplit('{usuario}', 1)[-1].strip()

                def is_welcome(comment):
                    if not isinstance(comment, dict):
                        return False
                    author = comment.get('author') or {}
                    body = str(comment.get('content') or '')
                    return str(author.get('uid') or author.get('userId') or '') == str(self.client.userId) and (body == text or (len(prefix) + len(suffix) >= 20 and body.startswith(prefix) and body.endswith(suffix)))
                if not any((is_welcome(c) for c in comments)):
                    result = sub.req.make_request('POST', endpoint, {'content': text, 'mediaList': [], 'eventSource': 'UserProfileView'}).json()
                    if not isinstance(result, dict) or result.get('api:statuscode', 0) != 0:
                        raise RuntimeError('Comentario rechazado')
                    print(f'[Muro] x{cid}: bienvenida publicada.')
                pending.pop(uid, None)
            except Exception as exc:
                pending.pop(uid, None)
                print(f'[Muro] x{cid}: bienvenida omitida ({type(exc).__name__}).')
                break
            if self.stop.wait(WALL_WELCOME_COMMENT_DELAY_SECONDS):
                return

    def _wall_reconciliation_loop(self):
        while not self.stop.is_set():
            for cid in self.communities:
                if self.stop.is_set():
                    return
                try:
                    self._reconcile_recent_members(cid)
                except Exception as exc:
                    print(f'[Muro] x{cid}: consulta no disponible ({type(exc).__name__}).')
            self.stop.wait(WALL_WELCOME_SCAN_SECONDS)

    def _presence_heartbeat_loop(self):
        while not self.stop.is_set():
            if self.client.active and self.client.socket is not None:
                for cid in self.communities:
                    try:
                        self.client.online(int(cid))
                    except Exception as exc:
                        print(f'[WS] Presencia: {type(exc).__name__}')
            self.stop.wait(PRESENCE_REFRESH_SECONDS)

    def _transport_supervisor_loop(self):
        misses = 0
        while not self.stop.wait(10):
            thread = getattr(self.client, 'socket_thread', None)
            if self.client.active and self.client.socket is not None and (thread is not None) and thread.is_alive():
                misses = 0
                continue
            misses += 1
            if misses < 3:
                continue
            try:
                self.client.ws_disconnect()
                if self.stop.wait(5):
                    return
                if self.client.socket is None:
                    self.client.active = False
                    self.client.socket_enable = True
                    self.client.ws_connect()
            except Exception as exc:
                print(f'[WS] Reconexión: {type(exc).__name__}')
            misses = 0

    def _ingest_text_event(self, event):
        msg = event.message
        author = str(getattr(msg.author, 'userId', '') or '')
        chat = str(getattr(msg, 'chatId', '') or '')
        cid = str(getattr(event, 'comId', '') or '')
        content = getattr(msg, 'content', None)
        if not author or author == str(self.client.userId) or (not isinstance(content, str)):
            return
        parts = content.strip().split(maxsplit=1)
        if not parts or parts[0].casefold() not in COMMANDS:
            return
        command, arg = (parts[0].casefold(), parts[1].strip() if len(parts) > 1 else '')
        if len(arg) > 500:
            return
        timestamp = _coerce_event_epoch_ms(msg)
        if timestamp is not None and timestamp < self.started_ms - 2000:
            return
        mid = str(getattr(msg, 'messageId', '') or '')
        now = time.monotonic()
        with self.lock:
            if not cid:
                matches = [c for c, ch in self.registry if ch == chat]
                if len(matches) != 1:
                    return
                cid = matches[0]
            if (cid, chat) not in self.registry or self.stop.is_set():
                return
            for index in (self.events, self.cooldowns):
                index.expire(now)
            event_key = (cid, chat, mid)
            user_key = (cid, chat, author)
            if (mid and event_key in self.events) or user_key in self.cooldowns:
                return
            if not self.slots.acquire(blocking=False):
                return
            if mid:
                self.events.register(event_key, now)
            self.cooldowns.register(user_key, now)
        try:
            self.pool.submit(self._execute_contextual_command, cid, chat, author, event, command, arg)
        except RuntimeError:
            self.slots.release()

    def _execute_contextual_command(self, cid, chat, author, event, command, arg):
        token = self.context.set(cid)
        try:
            self._route_interaction(chat, author, event, command, arg)
        except Exception as exc:
            print(f'[Comando] {command}: {type(exc).__name__}')
            try:
                self._emit_text(chat, 'No pude completar esa acción ahora. Inténtalo más tarde.')
            except Exception:
                pass
        finally:
            self.context.reset(token)
            self.slots.release()

    def _emit_binary_media(self, chat_id, image_bytes):
        image_bytes = _encode_media_under_budget(image_bytes)
        payload = {'type': altamino.args.MessageTypes.Text, 'content': None, 'mediaType': 100, 'mediaUploadValue': base64.b64encode(image_bytes).decode('ascii')}
        if image_bytes.startswith((b'GIF87a', b'GIF89a')):
            payload['mediaUploadValueContentType'] = 'image/gif'
        response = self.client.req.make_request('POST', f'/x{self._active_namespace()}/s/chat/thread/{chat_id}/message', payload)
        result = response.json()
        if not isinstance(result, dict) or result.get('api:statuscode', 0) != 0:
            raise RuntimeError('Imagen rechazada')

    def _dispatch_local_asset(self, chat, folder, name='random', gif_only=False):
        if not folder.is_dir():
            return False
        extensions = {'.gif'} if gif_only else {'.gif', '.png', '.jpg', '.jpeg'}
        choices = [p for p in folder.iterdir() if p.is_file() and (not p.is_symlink()) and (p.suffix.lower() in extensions) and (p.stat().st_size <= MAX_LOCAL_IMAGE_BYTES)]
        if name != 'random':
            choices = [p for p in choices if p.name == name]
        if not choices:
            return False
        self._emit_binary_media(chat, random.choice(choices).read_bytes())
        return True

    def _route_interaction(self, chat_id, author_id, event, command, argument):
        if command in _CONTROL_ALIASES:
            self._emit_text(chat_id, HELP)
            return
        spec = _INTERACTION_INDEX.get(command)
        if spec is None or (command == '!pat' and (argument.casefold() == 'top' or argument.casefold().startswith('historial'))):
            return
        target = _extract_single_mention(event, argument)
        if target is None:
            self._emit_text(chat_id, f'Uso: {command} @usuario (una mención real).')
            return
        target_id, target_name = target
        actor = _normalize_display_identity(event.message.author.nickname)
        ids = list(dict.fromkeys((author_id, target_id)))
        message = spec.template.format(actor=f'<@{actor}@>', target=f'<@{target_name}@>')
        try:
            self._dispatch_local_asset(chat_id, IMAGE_DIR / spec.asset_namespace, gif_only=True)
        except Exception as exc:
            print(f'[GIF] {spec.asset_namespace}: {type(exc).__name__}; se enviará texto.')
        self._emit_text(chat_id, message, ids)

    def serve_forever(self):
        self._reconcile_thread_registry()

        @self.client.event(altamino.args.wsEvent.on_text_message)
        def on_text_message(event):
            self._ingest_text_event(event)
        self.started_ms = int(time.time() * 1000)
        self.client.socket_enable = True
        try:
            self.client.ws_connect()
            workers = [self._registry_reconciliation_loop, self._presence_heartbeat_loop, self._transport_supervisor_loop]
            if WALL_WELCOME_ENABLED:
                workers.append(self._wall_reconciliation_loop)
            for worker in workers:
                Thread(target=worker, daemon=True, name=worker.__name__).start()
            print(f'[OK] Saki Social Pro activo: {len(self.communities)} comunidad(es), {len(self.registry)} chat(s). Ctrl+C para detener.')
            self.stop.wait()
        finally:
            self.stop.set()
            self.client.socket_enable = False
            try:
                self.client.ws_disconnect()
            finally:
                self.pool.shutdown(wait=True, cancel_futures=True)

def main():
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding='utf-8', errors='replace')
        except (AttributeError, OSError):
            pass
    print('=== SAKI SOCIAL PRO | MUROS + INTERACCIONES SOCIALES ===')
    email = os.getenv('ALTAMINO_EMAIL', '').strip() or input('Correo: ').strip()
    password = os.getenv('ALTAMINO_PASSWORD', '') or getpass('Contraseña: ')
    client = altamino.Client(deviceId=_resolve_session_device(), socket_enable=False, socket_daemon=True)
    client.login(email, password)
    del password
    communities = {}
    for link in _resolve_community_configuration():
        try:
            cid = _resolve_ndc_namespace(client, link)
            if cid.isdigit() and cid not in communities:
                communities[cid] = client.get_community_client(comId=cid)
        except Exception as exc:
            print(f'[Inicio] Comunidad omitida: {type(exc).__name__}')
    if not communities:
        raise RuntimeError('No hay comunidades válidas')
    SocialInteractionRuntime(client, communities, _load_wall_template()).serve_forever()
if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        print('\nBot detenido.')
    except Exception as exc:
        print(f'[DETENIDO] {type(exc).__name__}. Revisa la conexión, configuración y compatibilidad de altamino.')
        if sys.stdin.isatty():
            try:
                input('Presiona ENTER para cerrar...')
            except (EOFError, KeyboardInterrupt):
                pass
