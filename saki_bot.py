# -*- coding: utf-8 -*-
# Saki Social Pro — runtime de interacciones con transporte AltAmino.
# Configuración editable: COMMUNITY_LINKS, WALL_WELCOME_ENABLED y los intervalos.
# Los TXT originales tienen prioridad y se leen sin modificar. No se persiste historial.
"""Saki Social Pro: Bot de bienvenida en el muro y acciones básicas.
Interacciones, juegos rápidos, perfiles, consultas y multimedia.
"""
import os
import sys
import time
import random
import re
import base64
import binascii
import hashlib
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
from urllib.parse import urlencode, urlsplit

import altamino
import httpx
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
WALL_WELCOME_ENABLED = False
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
_INTERACTION_SCHEMA += (
    InteractionSpec('marry', '💍 {actor} y {target} celebran una boda ficticia.', ('!matrimonio',)),
    InteractionSpec('wanted', '🔎 {actor} puso a {target} en un cartel de «Se busca».', ('!wanted',)),
    InteractionSpec('medal', '🏅 {actor} le entregó una medalla a {target}.', ('!medal',)),
    InteractionSpec('beso', '🎬 {actor} le mandó un beso de película a {target}.', ('!lip',)),
    InteractionSpec('slap', '💥 {actor} y {target} protagonizaron una escena de caricatura.', ('!slap',)),
    InteractionSpec('door', '🚪 ¡Toc, toc! {actor} llamó a la puerta de {target}.', ('!door',)),
    InteractionSpec('jail', '🔒 {actor} mandó a {target} a una celda de caricatura.', ('!jail',)),
    InteractionSpec('disable', '⏸️ {actor} puso en pausa la carrera de {target}.', ('!disable',)),
    InteractionSpec('gay', '🌈 {actor} celebró el orgullo con {target}.', ('!gay',)),
    InteractionSpec('slipper', '🩴 {actor} y {target} protagonizaron un chanclazo de caricatura.', ('!slipper',)),
    InteractionSpec('wtf', '😵 {actor} se quedó sin palabras por lo que hizo {target}.', ('!wtf',)),
    InteractionSpec('trash', '♻️ {actor} activó el modo reciclaje con {target}.', ('!trash',)),
)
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
_TEXT_CHOICES = {'!frase': ['La suerte favorece a quien se atreve.',
            'Cada gran aventura empieza con un primer paso.',
            'Hoy es buen día para aprender algo nuevo.',
            'La creatividad también cuenta como superpoder.'],
 '!8ball': ['Sí, parece una buena idea.',
            'Las señales apuntan que sí.',
            'Mejor espera un poco.',
            'No contaría con ello.',
            'Pregunta otra vez después de comer algo.',
            'El destino dice: quizá.'],
 '!chiste': ['¿Qué hace una abeja en el gimnasio? ¡ zum-ba!',
             '¿Cuál es el colmo de un jardinero? Que siempre lo dejen plantado.',
             '¿Qué le dijo un bit al otro? Nos vemos en el bus.',
             '¿Por qué el libro de matemáticas estaba triste? Porque tenía muchos problemas.',
             '¿Qué hace una computadora cuando tiene frío? Cierra Windows.'],
 '!verdad': ['¿Qué canción te sabes casi completa aunque te dé un poco de vergüenza admitirlo?',
             '¿Qué talento inútil te gustaría dominar?',
             '¿Cuál fue tu mejor descubrimiento reciente?',
             '¿Qué personaje de ficción invitarías a conversar?',
             '¿Qué comida podrías repetir durante una semana?',
             '¿Qué pequeño detalle siempre consigue alegrarte el día?',
             '¿Qué juego o serie recomendarías sin pensarlo?',
             '¿Cuál es una meta divertida que te gustaría cumplir este año?'],
 '!reto': ['Describe tu día usando solo tres emojis.',
           'Escribe una frase como si fueras el narrador de una película épica.',
           'Recomienda una canción al chat y explica tu elección en una línea.',
           'Inventa un nombre de superhéroe para la persona que escribió antes.',
           'Cuenta un chiste malo; cuanto peor, mejor.',
           'Escribe un cumplido amable para alguien del chat.',
           'Resume tu película favorita como si fuera una noticia urgente.',
           'Crea un lema para este chat en menos de diez palabras.'],
 '!dato': ['Los pulpos tienen tres corazones.', 'Los caballitos de mar nadan erguidos.'],
 '!cartacuriosa': ['Los pulpos tienen tres corazones.', 'Los caballitos de mar nadan erguidos.'],
 '!consejo': ['Si una tarea te abruma, elige el paso más pequeño que puedas completar hoy.']}

_ASSET_COMMANDS = {
    "!perrito": "perrito", "!gato": "gato", "!zorro": "zorro", "!panda": "panda",
    "!pandarojo": "pandarojo", "!mapache": "mapache", "!koala": "koala",
    "!canguro": "canguro", "!ballena": "ballena", "!ave": "ave",
    "!meme": "meme", "!neko": "neko", "!animefoto": "animefoto",
}
_PROFILE_COMMANDS = frozenset(("!ficha", "!perfil", "!perfilbot", "!icon", "!tarjeta"))
_ANILIST_COMMANDS = frozenset(("!anime", "!manga", "!personaje", "!opening"))
_IMAGE_COMMANDS = frozenset(("!sticker", "!miniatura", "!comprimir", "!descarga", "!stickerimg", "!stickergif"))
_QUICK_COMMANDS = frozenset((
    "!ping", "!dado", "!moneda", "!elige", "!rps", "!ship", "!imagen",
    "!quizuma", "!anagrama", "!pokemon", "!clima",
))
COMMANDS: Final = (
    frozenset(_INTERACTION_INDEX) | _CONTROL_ALIASES | _TEXT_CHOICES.keys()
    | _ASSET_COMMANDS.keys() | _PROFILE_COMMANDS | _ANILIST_COMMANDS | _IMAGE_COMMANDS | _QUICK_COMMANDS
)
_HELP_SECTIONS = {
    "interacciones": "🐾 " + " · ".join(spec.aliases[0] for spec in _INTERACTION_SCHEMA) + " · !ship\nUsa una mención, por ejemplo !pat @usuario.",
    "juegos": "🎲 !dado [caras] · !moneda · !rps piedra|papel|tijera · !elige opción | opción\n"
              "!8ball <pregunta> · !verdad · !reto · !chiste · !frase · !dato · !consejo · !cartacuriosa\n"
              "!quizuma [personajes|cumpleaños|música] · !anagrama",
    "perfil": "👤 !ficha [@usuario] · !perfil [@usuario] · !perfilbot · !icon [@usuario]\n"
              "!tarjeta [@usuario] · !anime <título> · !manga <título> · !personaje <nombre>\n"
              "!pokemon <nombre o número> · !opening <anime> · !clima <ciudad> · !ping",
    "multimedia": "🖼️ !imagen [archivo|random] | [texto]\n"
                  "Responde a una imagen: !sticker · !miniatura · !comprimir · !descarga · !stickerimg · !stickergif\n"
                  "Imágenes locales: " + " · ".join(_ASSET_COMMANDS),
}
HELP = "[B]SAKI SOCIAL PRO\n\n" + "\n\n".join(_HELP_SECTIONS.values())


_QUIZ_UMA = {
    "personajes": (
        ("¿Qué corredora protagoniza la primera temporada del anime?", "Special Week"),
        ("¿Qué corredora es conocida como la Emperatriz?", "Symboli Rudolf"),
    ),
    "cumpleaños": (("¿En qué mes cumple años Tokai Teio?", "Abril"),),
    "música": (("Completa el título de la canción de Uma Musume «Umapyoi ___».", "Densetsu"),),
}
_ANAGRAMAS = ("estadio", "carrera", "entrenador", "victoria", "trofeo", "uniforme")


def _consulta_pokemon(argumento: str) -> str:
    nombre = re.sub(r"\s+", "-", argumento.casefold())
    if not re.fullmatch(r"[a-z0-9-]{1,80}", nombre):
        return "Uso: !pokemon <nombre o número>"
    respuesta = httpx.get(f"https://pokeapi.co/api/v2/pokemon/{nombre}", timeout=10)
    if respuesta.status_code == 404:
        return "No encontré ese Pokémon."
    respuesta.raise_for_status()
    datos = respuesta.json()
    tipos = " / ".join(item["type"]["name"] for item in datos["types"])
    mensaje = f"Pokémon #{datos['id']} · {datos['name'].title()}\nTipos: {tipos}"
    sprite = datos.get("sprites", {}).get("front_default")
    return f"{mensaje}\n{sprite}" if sprite else mensaje


def _consulta_clima(ciudad: str) -> str:
    buscar = httpx.get(
        "https://geocoding-api.open-meteo.com/v1/search",
        params={"name": ciudad, "count": 1, "language": "es"}, timeout=10,
    )
    buscar.raise_for_status()
    lugares = buscar.json().get("results") or []
    if not lugares:
        return "No encontré esa ciudad."
    lugar = lugares[0]
    pronostico = httpx.get(
        "https://api.open-meteo.com/v1/forecast",
        params={
            "latitude": lugar["latitude"], "longitude": lugar["longitude"],
            "current": "temperature_2m",
            "daily": "temperature_2m_min,temperature_2m_max,precipitation_probability_max",
            "timezone": "auto", "forecast_days": 1,
        }, timeout=10,
    )
    pronostico.raise_for_status()
    datos = pronostico.json()
    diario = datos["daily"]
    ubicacion = ", ".join(filter(None, (lugar["name"], lugar.get("country"))))
    return (
        f"🌤️ {ubicacion}\nAhora: {datos['current']['temperature_2m']} °C\n"
        f"Hoy: {diario['temperature_2m_min'][0]}–{diario['temperature_2m_max'][0]} °C\n"
        f"Probabilidad máxima de precipitación: {diario['precipitation_probability_max'][0]} %"
    )


def _consulta_anilist(command: str, argumento: str) -> str:
    if command == "!personaje":
        consulta = """
        query ($search: String!) {
            Character(search: $search) { name { full } siteUrl }
        }"""
        variables = {"search": argumento}
    else:
        consulta = """
        query ($search: String!, $type: MediaType!) {
            Media(search: $search, type: $type) {
                title { romaji english } episodes chapters averageScore siteUrl
            }
        }"""
        variables = {"search": argumento, "type": "ANIME" if command == "!anime" else "MANGA"}
    respuesta = httpx.post(
        "https://graphql.anilist.co", json={"query": consulta, "variables": variables}, timeout=10,
    )
    if respuesta.status_code == 404:
        return "No encontré resultados en AniList."
    respuesta.raise_for_status()
    datos = respuesta.json().get("data") or {}
    if command == "!personaje":
        personaje = datos.get("Character")
        if personaje:
            return f"👤 {personaje['name']['full']}\n{personaje['siteUrl']}"
    else:
        ficha = datos.get("Media")
        if ficha:
            titulo = ficha["title"].get("english") or ficha["title"]["romaji"]
            if command == "!opening":
                busqueda = urlencode({"search_query": f"{titulo} anime opening official"})
                return f"🎵 Openings de {titulo}\nhttps://www.youtube.com/results?{busqueda}"
            filas = [f"📚 {titulo}"]
            for campo, etiqueta in (("episodes", "Episodios"), ("chapters", "Capítulos"), ("averageScore", "Valoración de AniList")):
                if ficha.get(campo) is not None:
                    filas.append(f"{etiqueta}: {ficha[campo]}")
            return "\n".join([*filas, ficha["siteUrl"]])
    return "No encontré resultados en AniList."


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

    def _perfil_sin_historial(self, chat_id, command, author_id, event, argument):
        if command == "!perfilbot":
            user_id = self.client.userId
        elif argument:
            target = _extract_single_mention(event, argument)
            if target is None:
                return f"Uso: {command} @usuario (una mención real)."
            user_id = target[0]
        else:
            user_id = author_id
        respuesta = self.client.req.make_request(
            "GET", f"/x{self._active_namespace()}/s/user-profile/{user_id}"
        ).json()
        perfil = respuesta.get("userProfile") or {}
        if not perfil:
            return "AltAmino no devolvió el perfil."
        if command == "!icon":
            return perfil.get("icon") or "Este perfil no tiene una imagen disponible."
        filas = [f"👤 {_normalize_display_identity(perfil.get('nickname'))}"]
        for campo, etiqueta in (("level", "Nivel"), ("reputation", "Reputación"), ("aminoId", "Amino ID")):
            if perfil.get(campo) is not None:
                filas.append(f"{etiqueta}: {perfil[campo]}")
        if command == "!tarjeta":
            if Image is None:
                return "Instala Pillow para generar tarjetas."
            from PIL import ImageDraw, ImageFont

            tarjeta = Image.new("RGB", (780, 300), "#20192e")
            dibujo = ImageDraw.Draw(tarjeta)
            dibujo.rectangle((0, 0, 780, 10), fill="#c792ea")
            dibujo.text((32, 32), "SAKI SOCIAL PRO  /  PERFIL", fill="#c792ea", font=ImageFont.load_default(size=22))
            fuente = ImageFont.load_default(size=25)
            for i, fila in enumerate(filas):
                dibujo.text((32, 85 + i * 44), fila.replace("👤 ", "")[:48], fill="white", font=fuente)
            salida = BytesIO()
            tarjeta.save(salida, format="PNG")
            self._emit_binary_media(chat_id, salida.getvalue())
            return None
        return "\n".join(filas)

    def _imagen_citada(self, chat_id, event, command):
        citado = getattr(event.message, "replyMessage", None)
        if not isinstance(citado, dict):
            return "Responde a un mensaje que contenga una imagen."
        datos_inline = citado.get("mediaUploadValue")
        url = citado.get("mediaValue")
        if isinstance(datos_inline, str) and len(datos_inline) <= MAX_LOCAL_IMAGE_BYTES * 4 // 3 + 4:
            try:
                datos = base64.b64decode(datos_inline, validate=True)
            except binascii.Error:
                return "La imagen citada no es válida."
        elif isinstance(url, str):
            origen = urlsplit(url)
            host = origen.hostname or ""
            permitidos = ("altamino.top", "narvii.com", "aminoapps.com")
            if (
                origen.scheme != "https" or origen.username or origen.password
                or not any(host == dominio or host.endswith("." + dominio) for dominio in permitidos)
            ):
                return "El archivo citado no está en un servidor de imágenes compatible."
            with httpx.stream("GET", url, timeout=10, follow_redirects=False) as respuesta:
                respuesta.raise_for_status()
                buffer = bytearray()
                for bloque in respuesta.iter_bytes():
                    buffer.extend(bloque)
                    if len(buffer) > MAX_LOCAL_IMAGE_BYTES:
                        return "La imagen supera el tamaño permitido."
                datos = bytes(buffer)
        else:
            return "AltAmino no proporcionó una imagen en el mensaje citado."
        if Image is None:
            return "Instala Pillow para usar los comandos de imagen."
        with Image.open(BytesIO(datos)) as imagen:
            if imagen.width * imagen.height > 20_000_000:
                return "La imagen supera las dimensiones permitidas."
            if command == "!stickergif":
                if imagen.format != "GIF" or imagen.n_frames < 2:
                    return "Responde a un GIF animado."
                if imagen.width * imagen.height * imagen.n_frames > 35_000_000:
                    return "El GIF supera el límite de procesamiento."
                salida = _encode_media_under_budget(datos)
                if not salida.startswith((b"GIF87a", b"GIF89a")):
                    return "No se pudo conservar la animación dentro del límite."
                self._emit_binary_media(chat_id, salida)
                return None
            if command == "!miniatura":
                imagen.thumbnail((300, 300))
            elif command in ("!sticker", "!stickerimg"):
                imagen.thumbnail((480, 480))
            salida = BytesIO()
            imagen.convert("RGBA").save(salida, format="PNG", optimize=True)
        self._emit_binary_media(chat_id, salida.getvalue())
        return None

    def _comando_sin_estado(self, chat_id, author_id, event, command, argument):
        if command in _CONTROL_ALIASES:
            ayuda = _HELP_SECTIONS.get(argument.casefold())
            return ayuda or (HELP if not argument else "Categorías: interacciones, juegos, perfil y multimedia.")
        if command in _TEXT_CHOICES:
            if command == "!8ball" and not argument:
                return "Uso: !8ball <pregunta>"
            return random.choice(_TEXT_CHOICES[command])
        if command == "!ping":
            return "🏓 Saki está activa."
        if command == "!quizuma":
            tema = argument.casefold()
            if tema == "cumpleanos":
                tema = "cumpleaños"
            if tema == "musica":
                tema = "música"
            if tema and tema not in _QUIZ_UMA:
                return "Uso: !quizuma [personajes|cumpleaños|música]"
            preguntas = _QUIZ_UMA[tema] if tema else [pregunta for grupo in _QUIZ_UMA.values() for pregunta in grupo]
            pregunta, respuesta = random.choice(preguntas)
            return f"🏇 {pregunta}\n\nRespuesta al revés: {respuesta[::-1]}"
        if command == "!anagrama":
            palabra = random.choice(_ANAGRAMAS)
            letras = list(palabra)
            random.shuffle(letras)
            if "".join(letras) == palabra:
                letras.reverse()
            return f"🔤 Ordena estas letras: {' '.join(letras).upper()}\nPista: carreras.\nRespuesta al revés: {palabra[::-1]}"
        if command == "!pokemon":
            return _consulta_pokemon(argument) if argument else "Uso: !pokemon <nombre o número>"
        if command == "!clima":
            return _consulta_clima(argument) if argument else "Uso: !clima <ciudad>"
        if command == "!moneda":
            return f"🪙 Salió {random.choice(('cara', 'cruz'))}."
        if command == "!dado":
            try:
                caras = int(argument or "6")
            except ValueError:
                caras = 0
            return f"🎲 Salió {random.randint(1, caras)} (d{caras})." if 2 <= caras <= 100 else "Uso: !dado [2–100 caras]"
        if command == "!elige":
            opciones = [parte.strip() for parte in argument.split("|") if parte.strip()]
            return f"🤔 Elijo: {random.choice(opciones)}" if len(opciones) >= 2 else "Uso: !elige pizza | sushi"
        if command == "!rps":
            jugadas = ("piedra", "papel", "tijera")
            jugada = argument.casefold()
            if jugada not in jugadas:
                return "Uso: !rps piedra|papel|tijera"
            saki = random.choice(jugadas)
            resultado = ("Empate", "Ganaste", "Saki ganó")[(jugadas.index(jugada) - jugadas.index(saki)) % 3]
            return f"Saki eligió {saki}. {resultado}."
        if command == "!ship":
            target = _extract_single_mention(event, argument)
            if target is None:
                return "Uso: !ship @usuario (una mención real)."
            pareja = "|".join(sorted((author_id, target[0])))
            porcentaje = int.from_bytes(hashlib.sha256(pareja.encode()).digest()[:4], "big") % 101
            actor = _normalize_display_identity(event.message.author.nickname)
            self._emit_text(
                chat_id, f"💞 <@{actor}@> y <@{target[1]}@> — {porcentaje}% de compatibilidad ficticia.",
                list(dict.fromkeys((author_id, target[0]))),
            )
            return None
        if command in _PROFILE_COMMANDS:
            return self._perfil_sin_historial(chat_id, command, author_id, event, argument)
        if command in _ANILIST_COMMANDS:
            return _consulta_anilist(command, argument) if argument else f"Uso: {command} <búsqueda>"
        if command in _IMAGE_COMMANDS:
            return self._imagen_citada(chat_id, event, command)
        if command == "!imagen":
            archivo, _, texto = argument.partition("|")
            if not self._dispatch_local_asset(chat_id, IMAGE_DIR, archivo.strip() or "random"):
                return "No encontré esa imagen en la carpeta bot_imagenes."
            return texto.strip() or None
        carpeta = IMAGE_DIR / _ASSET_COMMANDS[command]
        if not self._dispatch_local_asset(chat_id, carpeta):
            return f"No hay imágenes disponibles en bot_imagenes/{carpeta.name}."
        return None

    def _route_interaction(self, chat_id, author_id, event, command, argument):
        spec = _INTERACTION_INDEX.get(command)
        if spec is None:
            respuesta = self._comando_sin_estado(chat_id, author_id, event, command, argument)
            if respuesta:
                self._emit_text(chat_id, respuesta)
            return
        if command == '!pat' and (argument.casefold() == 'top' or argument.casefold().startswith('historial')):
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
