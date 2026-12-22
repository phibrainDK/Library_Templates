"""Descarga los AC de una cuenta de Library Checker. Las fuentes se quedan en local."""
import http.client
import json
from collections import Counter, defaultdict
from datetime import datetime, timedelta
from pathlib import Path
import re
import sys
import time
from urllib.parse import urlencode

ROOT = Path(__file__).resolve().parents[1]
ACCOUNT = 'phibrain'
API = 'v3.api.judge.yosupo.jp'
OUT = ROOT / 'Solutions' / 'Yosupo'
CACHE = ROOT / 'Lab' / 'local' / 'yosupo'
EXT = {'cpp': 'cpp', 'cpp17': 'cpp', 'cpp20': 'cpp', 'cpp23': 'cpp',
       'pypy3': 'py', 'python3': 'py', 'rust': 'rs'}
connection = http.client.HTTPSConnection(API, timeout=20)
last_request = 0


def request(endpoint):
    global last_request
    for attempt in range(4):
        time.sleep(max(0, last_request + 1.1 - time.monotonic()))
        last_request = time.monotonic()
        try:
            connection.request('GET', endpoint, headers={'Accept':'application/json'})
            response = connection.getresponse()
            body = response.read()
            if response.status == 200:
                return json.loads(body)
            if response.status not in (429, 500, 502, 503, 504):
                raise ValueError(f'HTTP {response.status}: {endpoint}')
            wait = max(int(response.getheader('Retry-After','0')), 2**(attempt+1))
        except (http.client.HTTPException, OSError):
            wait = 2**(attempt+1)
        connection.close()
        time.sleep(wait)
    raise RuntimeError('No se recibió respuesta de ' + endpoint)


def verify(row):
    if (row.get('user_name') != ACCOUNT or row.get('status') != 'AC' or
            not isinstance(row.get('id'), int) or not re.fullmatch('[a-z0-9_]+', row['problem_name'])):
        raise ValueError('Respuesta incompatible con el filtro de cuenta y veredicto.')


def submissions():
    rows = {}
    while True:
        query = urlencode(dict(user=ACCOUNT, status='AC', limit=1000, skip=len(rows)))
        result = request('/submissions?' + query)
        before = len(rows)
        for row in result['submissions']:
            verify(row)
            rows[row['id']] = row
        if len(rows) == result['count'] and rows:
            return sorted(rows.values(), key=lambda r:r['id'], reverse=True)
        if len(rows) == before:
            raise ValueError('Paginación incompleta. Se conserva el último índice.')


def local_file(row):
    ext = EXT.get(row['lang'],'txt')
    return OUT / 'sources' / row['problem_name'] / (str(row['id']) + '.' + ext)


def download(rows):
    for i,row in enumerate(rows,1):
        dest = local_file(row)
        if not dest.exists():
            detail = request('/submissions/' + str(row['id']))
            meta = detail['overview']
            verify(meta)
            if any(row[k] != meta[k] for k in ('problem_name','lang','id')):
                raise ValueError('Envío distinto al solicitado.')
            text = detail.get('source')
            if not text:
                print('Sin fuente visible:',row['id'], flush=True)
                continue
            dest.parent.mkdir(parents=True,exist_ok=True)
            tmp = dest.with_suffix(dest.suffix + '.part')
            tmp.write_bytes(text.encode('utf8'))
            tmp.replace(dest)
        if i % 25 == 0 or i == len(rows):
            print(f'{i}/{len(rows)}',flush=True)


def date(row):
    utc = row.get('submission_time')
    if not utc:
        return 'Sin fecha'
    return (datetime.fromisoformat(utc[:19]) - timedelta(hours=5)).date().isoformat()


def render(rows):
    OUT.mkdir(exist_ok=True, parents=True)
    categories = {
        'math': 'Matemáticas', 'datastructure': 'Estructuras de datos', 'graph': 'Grafos',
        'string': 'Cadenas', 'geo': 'Geometría', 'sample': 'Introducción', 'other': 'Otros',
    }
    mapping = ROOT / 'tools' / 'yosupo-categories.json'
    tags = json.loads(mapping.read_text()) if mapping.exists() else {}
    lc = ROOT.parent / 'LC' / 'library-checker-problems'
    for p in lc.glob('*/*/info.toml'):
        tags[p.parent.name] = p.parent.parent.name
    for tag, names in {
        'math': 'bell_number min_plus_convolution_concave_arbitrary prefix_sum_of_binomial_coefficient factorization_of_polynomials',
        'graph': 'minimum_diameter_spanning_tree',
        'datastructure': 'ordered_set range_affine_range_sum_large_array persistent_range_affine_range_sum point_set_range_composite_large_array'
    }.items():
        for name in names.split():
            tags.setdefault(name,tag)
    groups = defaultdict(lambda: defaultdict(list))
    for row in sorted(rows,key=lambda r:r['id'],reverse=True):
        name = row['problem_name']
        groups[categories.get(tags.get(name),'Otros')][name].append(row)
    active = {r['problem_name']:tags.get(r['problem_name'],'other') for r in rows}
    mapping.write_text(json.dumps(active,sort_keys=True,indent=2) + '\n')
    md = ['# Library Checker · Yosupo', '',
          f'[{ACCOUNT}](https://judge.yosupo.jp/user/{ACCOUNT}) · **{len(active)} problemas resueltos** · **{len(rows)} envíos AC**', '',
          'Cada fila agrupa los envíos aceptados de un problema. La fecha corresponde al último AC en hora de Bogotá. Los enlaces llevan al juez.', '',
          '| Tema | Problemas | Envíos AC |', '|---|---:|---:|']
    for group, items in sorted(groups.items()):
        md.append(f'| [{group}](#{group.lower().replace(" ","-")}) | {len(items)} | {sum(map(len,items.values()))} |')
    months = Counter(date(r)[:7] for r in rows if r.get('submission_time'))
    md.extend(['','## Actividad','','| Mes | Envíos AC |','|---|---:|'])
    for month in sorted(months,reverse=True):
        md.append(f'| {month} | {months[month]} |')
    missing = len(rows)-sum(months.values())
    if missing:
        md.append(f'| Sin fecha en la API | {missing} |')
    for group, items in sorted(groups.items()):
        md.extend(['','## '+group,'','| Problema | Último AC | Envíos |','|---|---|---|'])
        for name, solves in items.items():
            latest = solves[0]
            title = re.sub(r'[|\[\]<>\r\n]', ' ', latest['problem_title'])
            links = ' · '.join('[AC ' + str(s['id']) + '](https://judge.yosupo.jp/submission/' + str(s['id']) + ')' for s in solves)
            md.append(f'| [{title}](https://judge.yosupo.jp/problem/{name}) | {date(latest)} | {links} |')
    (OUT / 'README.md').write_text('\n'.join(md) + '\n')
    print(sum(local_file(r).is_file() for r in rows),'fuentes en local')


if __name__ == '__main__':
    CACHE.mkdir(exist_ok=True,parents=True)
    index = CACHE / 'accepted.json'
    if '--offline' in sys.argv:
        rows = json.loads(index.read_text())
        for row in rows:
            verify(row)
    else:
        rows = submissions()
        index.write_text(json.dumps(rows,ensure_ascii=False,indent=2))
    print(len(rows),'AC,',len(set(r['problem_name'] for r in rows)),'problemas',flush=True)
    if '--offline' not in sys.argv and '--index-only' not in sys.argv:
        download(rows)
    connection.close()
    render(rows)
