"""Genera índices de AC sin publicar las fuentes de los jueces."""
import json
import math
import re
import shutil
import time
import sys
from collections import defaultdict
from pathlib import Path
from urllib.request import urlopen
from urllib.parse import urlencode

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'Lab/local'
USER = 'phibrain'
DATA.mkdir(parents=True,exist_ok=True)


def fetch(path):
    time.sleep(1.5)
    with urlopen('https://kenkoooo.com/atcoder/' + path,timeout=25) as response:
        return json.load(response)


def refresh_atcoder():
    seen = {}
    start = 0
    while True:
        params = urlencode(dict(user=USER,from_second=start))
        rows = fetch('atcoder-api/v3/user/submissions?' + params)
        for row in rows:
            if row['user_id']==USER and row['result']=='AC':
                seen[row['id']] = row
        if len(rows)<500:
            break
        end = max(r['epoch_second'] for r in rows)
        if end <= start:
            raise ValueError('Paginación sin avance')
        start = end
    if not seen:
        raise ValueError('No se encontraron AC')
    ids = {r['problem_id'] for r in seen.values()}
    titles = {p['id']:p['title'] for p in fetch('resources/problems.json') if p['id'] in ids}
    models = fetch('resources/problem-models.json')
    difficulty = {k:r['difficulty'] for k,r in models.items() if k in ids and r.get('difficulty') is not None}
    (DATA/'atcoder-difficulty.json').write_text(json.dumps(difficulty))
    (DATA/'atcoder-ac.json').write_text(json.dumps(list(seen.values())))
    (DATA/'atcoder-titles.json').write_text(json.dumps(titles))


def read(name):
    return json.loads((DATA/name).read_text())


def load_spoj(file):
    text = file.read_text(encoding='utf-8-sig',errors='replace')
    if not re.search(r'\bphibrain\b',text,re.I):
        raise ValueError('No se pudo confirmar la cuenta de SPOJ.')
    unique = {}
    for line in text.splitlines():
        fields = [f.strip() for f in line.split('|')]
        if len(fields)<8 or fields[4]!='AC' or not fields[1].isdigit():
            continue
        num,code,lang = fields[1],fields[3],fields[7]
        if not re.fullmatch(r'[A-Za-z0-9_-]+',code):
            raise ValueError('Código de SPOJ inválido')
        unique[num] = dict(id=num,code=code,lang=lang)
    if not unique:
        raise ValueError('El historial no contiene filas AC.')
    (DATA/'spoj-ac.json').write_text(json.dumps(list(unique.values())))


def downloads(base, judge):
    for file in base.glob(judge.lower()+'-phibrain-ac*.json'):
        yield from json.loads(file.read_text())
    if judge == 'SPOJ':
        for file in base.glob('spoj-*.txt'):
            match = re.fullmatch(r'spoj-([0-9]+)\.txt', file.name)
            if match:
                yield dict(id=match[1], source=file.read_text(encoding='utf-8-sig'))


def import_sources(judge, records):
    if not records:
        return
    out = DATA/(judge.lower()+'-sources')
    for pid,(code,_) in records.items():
        if not re.fullmatch(r'[A-Za-z0-9_-]+',code) or not re.fullmatch(r'[0-9]+',pid):
            raise ValueError('ID incorrecto')
    home = next((p.parent for p in ROOT.parents if p.name == 'Desktop'), Path.home())
    folders = [Path(arg) for arg in sys.argv[1:] if not arg.startswith('--')]
    imported = {}
    for base in folders or [home/'Downloads']:
        for row in downloads(base, judge):
            pid = str(row['id'])
            if pid not in records:
                raise ValueError('Envío ausente en el historial AC: '+pid)
            code,lang = records[pid]
            ext = 'cpp' if re.search(r'cpp|c\+\+',lang,re.I) else 'py' if re.search(r'py',lang,re.I) else 'txt'
            dest = out/(code+'-'+pid+'.'+ext)
            src = row['source']
            if not isinstance(src,str) or not src.strip() or re.match(r'\s*<(?:!doctype|html)',src,re.I):
                raise ValueError('Respuesta no válida para '+pid)
            if imported.get(pid) == src:
                continue
            imported[pid] = src
            out.mkdir(exist_ok=True,parents=True)
            if dest.exists():
                if dest.read_bytes()!=src.encode():
                    raise ValueError('Se conserva la versión local de '+pid)
            else:
                dest.write_bytes(src.encode())
    folder = DATA/'export-ac'
    if folder.is_dir():
        newest = {}
        saved = {p.stem.rsplit('-',1)[0] for p in out.glob('*') if p.is_file()}
        if judge=='AtCoder':
            contests = {str(r['id']):r['contest_id'] for r in read('atcoder-ac.json')}
        for pid in sorted(records,key=int,reverse=True):
            code = records[pid][0]
            if code in newest or code in saved:
                continue
            newest[code] = dict(id=pid,code=code)
            if judge=='AtCoder':
                newest[code]['contest'] = contests[pid]
        (folder/(judge.lower()+'.json')).write_text(json.dumps(list(newest.values())))
    print(f'  {judge:<12} Fuentes locales ·', sum(1 for p in out.glob('*') if p.is_file()))


def atcoder_rating(value):
    # AtCoder Problems clipDifficulty, with JavaScript rounding.
    adjusted = value if value >= 400 else 400 * math.exp(value/400 - 1)
    return math.floor(adjusted + 0.5)


def spoj_levels():
    meta = {}
    for line in (ROOT/'tools/spoj-levels.txt').read_text().splitlines():
        key,codes = line.split(': ')
        start,tags = key.split(' ',1)
        for code in codes.split():
            if code in meta or int(start) not in range(800,3201,400):
                raise ValueError('Revisar clasificación de '+code)
            meta[code] = dict(rating=int(start),title=tags)
    return meta


def rated_index(judge,rows):
    folder = ROOT/'Solutions'/judge
    if judge=='AtCoder':
        difficulty = read('atcoder-difficulty.json')
        meta = {code:dict(title=title,rating=atcoder_rating(difficulty[code]) if code in difficulty else -1)
                for code,title in read('atcoder-titles.json').items()}
        source_dir = DATA/'atcoder-sources'
        width = 400
        note = 'Dificultad estimada por [AtCoder Problems](https://kenkoooo.com/atcoder/), en intervalos de 400 puntos. Sin rating agrupa los problemas sin estimación.'
    elif judge=='SPOJ':
        meta = spoj_levels()
        source_dir = DATA/'spoj-sources'
        width = 400
        note = ('Estimación personal provisional en rangos de 400 puntos, según la técnica y la complejidad de las soluciones. '
                'SPOJ no asigna estos ratings. Cada ID enlaza al historial del problema para phibrain.')
    else:
        meta = read('chef-meta.json') if (DATA/'chef-meta.json').exists() else {}
        source_dir = folder/'sources'
        width = 100
        note = 'Dificultad del [catálogo de CodeChef](https://www.codechef.com/practice). Se agrupan los problemas por intervalos de 100 puntos. Sin rating indica que no se encontró una dificultad positiva.'
    sources = {p.stem:p for p in source_dir.glob('*') if p.is_file()}
    groups = defaultdict(list)
    problems = defaultdict(list)
    for code,_,url,num,link in rows:
        if not re.fullmatch(r'[A-Za-z0-9_-]+',code) or not str(num).isdigit():
            raise ValueError('ID inválido')
        problems[code].append((int(num),url,link))
    if not problems:
        return
    for code,items in sorted(problems.items()):
        info = meta.get(code,{})
        rating = int(info.get('rating',-1))
        start = rating // width * width
        rated = rating >= 0 if judge=='AtCoder' else rating > 0
        group = f'{start}-{start+width-1}' if rated else 'Sin rating'
        title = re.sub(r'[\[\]|<>\n\r]', ' ', info.get('title','')).strip()
        _,url,_ = max(items)
        links = ' · '.join(f'[AC {num}]({link})' for num,_,link in sorted(items,reverse=True))
        label = (code+' '+title).strip()
        value = group if judge=='SPOJ' else rating
        groups[group].append((rating, f'| [{label}]({url}) | {value if rated else "—"} | {links} |'))
        name = re.sub(r'[^\w .+-]+',' ',title).strip()[:90] or code
        if judge=='SPOJ':
            name = ' '.join(name.split())
        dest = folder/group
        dest.mkdir(exist_ok=True,parents=True)
        for num,_,_ in items:
            src = sources.get(f'{code}-{num}')
            if src:
                target = dest/f'{code} - {name} - {num}{src.suffix}'
                if target.exists() and target.read_bytes()!=src.read_bytes():
                    raise ValueError('Se conserva la fuente local de '+code)
                if not target.exists():
                    shutil.copyfile(src,target)
    md = ['# '+judge+' · '+USER,'',f'**{len(problems)} problemas** · **{len(rows)} envíos AC**','',note,'',
          '| Dificultad | Problemas |','|---|---:|']
    ordered = sorted(groups,key=lambda g:max(r for r,_ in groups[g]),reverse=True)
    for group in ordered:
        md.append(f'| [{group}]({group.replace(" ","%20")}/README.md) | {len(groups[group])} |')
    for group in ordered:
        columns = '| Problema y técnicas | Rango estimado | Envíos aceptados |' if judge=='SPOJ' else '| Problema | Dificultad | Envíos aceptados |'
        table = [columns,'|---|---:|---|']
        table.extend(row for _,row in sorted(groups[group],key=lambda pair:-pair[0]))
        heading = 'Rating '+group if group!='Sin rating' else group
        md.extend(['','## '+heading,'',*table])
        page = ['# '+judge+' · '+group,'','[Todos los niveles](../README.md)','',*table]
        if judge=='SPOJ':
            page[4:4] = [note,'']
        (folder/group/'README.md').write_text('\n'.join(page)+'\n')
    (folder/'README.md').write_text('\n'.join(md)+'\n')
    print(f'  {judge:<12} {len(problems)} problemas  ·  {len(rows)} AC')


if __name__=='__main__':
    if '--extension' in sys.argv:
        folder = DATA/'export-ac'
        folder.mkdir(exist_ok=True)
        for name in ('manifest.json','popup.html','popup.js','export.js'):
            shutil.copyfile(ROOT/'tools/export-ac'/name,folder/name)
        print('  Directorio  ', folder)
    raw = ROOT.parent/'spoj.txt'
    if raw.exists():
        load_spoj(raw)
    if (DATA/'spoj-ac.json').is_file():
        rows = read('spoj-ac.json')
        out = [(r['code'],'','https://www.spoj.com/problems/'+r['code']+'/',r['id'],
                'https://www.spoj.com/status/'+r['code']+','+USER+'/') for r in rows]
        import_sources('SPOJ',{str(r['id']):(r['code'],r['lang']) for r in rows})
        rated_index('SPOJ',out)
    if '--atcoder' in sys.argv:
        refresh_atcoder()
    if (DATA/'atcoder-ac.json').is_file():
        titles = read('atcoder-titles.json')
        out = []
        for r in read('atcoder-ac.json'):
            if r['user_id']!=USER or r['result']!='AC':
                continue
            if not re.fullmatch('[a-zA-Z0-9_-]+',r['contest_id']):
                raise ValueError('Concurso inválido')
            base='https://atcoder.jp/contests/'+r['contest_id']
            pid=r['problem_id']
            out.append((pid,titles.get(pid,''),base+'/tasks/'+pid,r['id'],base+'/submissions/'+str(r['id'])))
        import_sources('AtCoder',{str(r['id']):(r['problem_id'],r['language']) for r in read('atcoder-ac.json')
                                  if r['result']=='AC' and r['user_id']==USER})
        rated_index('AtCoder',out)
    if (DATA/'chef-ac.json').is_file():
        out = []
        for r in read('chef-ac.json'):
            if r['handle']!=USER or r['status']!='AC':
                continue
            if not re.fullmatch('/(?:[A-Za-z0-9_-]+/)?problems/'+re.escape(r['code']),r['path']):
                raise ValueError('Problema inválido')
            out.append((r['code'],'','https://www.codechef.com'+r['path'],r['id'],'https://www.codechef.com/viewsolution/'+str(r['id'])))
        rated_index('CodeChef',out)
