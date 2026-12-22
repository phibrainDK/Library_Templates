const fs = require('node:fs')
const path = require('node:path')
const {fail, save} = require('./templates.cjs')
const read = file => fs.readFileSync(file, 'utf8')
function put(file, text) {
    if (fs.existsSync(file)) save(file, read(file), text)
    else fs.writeFileSync(file, text, {flag: 'wx'})
}

function catalog(root, lib) {
    const md = ['# Plantillas de concurso', '', 'Generado con tk sync. Cada cabecera contiene una plantilla reutilizable sin main. Usa tk deps para consultar el orden de inserción.', '']
    const graph = ['~~~mermaid','graph LR']
    for (const group of new Set([...lib.modules.values()].map(m => m.group))) {
        md.push('## ' + group, '', '| Plantilla | Alias | Dependencias directas |', '|---|---|---|')
        for (const {id, deps, file, group: g} of lib.modules.values()) {
            if (g !== group) continue
            md.push('| [' + id + '](Templates/' + file + ') | ' + (lib.config.aliases[id] || '') + ' | ' + deps.join(', ') + ' |')
            for (const dep of deps) graph.push('  ' + id + ' --> ' + dep)
        }
        md.push('')
    }
    md.push('## Dependencias', '', ...graph, '~~~', '')
    put(path.join(root, 'CATALOG.md'), md.join('\n'))
}

function sync(root, dir, lib) {
    lib.resolve([...lib.modules.keys()])
    catalog(root, lib)
    const matches = new Map()
    const cf = path.join(root,"Solutions","Codeforces")
    if (fs.existsSync(cf)) for (const file of fs.readdirSync(cf,{recursive:true})) {
        const m = path.basename(file).match(/^(\d+[A-Z]\d*)(?: - .+ - |-)\d+\.(?:cpp|py|js)$/)
        if (m) matches.set(m[1],"Solutions/Codeforces/"+encodeURI(file.split(path.sep).join("/")))
    }
    const md = ['# Problemas vinculados', '', 'Enlaces encontrados en los ejemplos. Veredictos sin verificar. Las [soluciones aceptadas](Solutions/README.md) se registran por separado.', '', '| Problema | Referencia | Otro envío AC del mismo problema |', '|---|---|---|']
    for (const dir of ['Problems/Review']) {
        const base = path.join(root, dir)
        if (!fs.existsSync(base)) continue
        for (const f of fs.readdirSync(base,{recursive:true}).sort()) {
            if (!f.endsWith('.cpp')) continue
            const rel = dir + '/' + f.split(path.sep).join('/')
            const urls = read(path.join(base,f)).match(/https?:\/\/(?:codeforces\.com\/(?:contest|gym|problemset)|judge\.yosupo\.jp\/problem|atcoder\.jp\/contests|cses\.fi\/problemset|loj\.ac\/p|www\.codechef\.com\/(?:submit|problems))\/[\w/-]+/g) || []
            if (f === 'suffix_array.cpp') urls.push('https://codeforces.com/contest/235/problem/C')
            const lc = {"binomial_coefficient.cpp":"binomial_coefficient","q_binomial_coefficient_prime_mod.cpp":"q_binomial_coefficient_prime_mod","bflow.cpp":"min_cost_b_flow"}
            if (lc[f]) urls.push("https://judge.yosupo.jp/problem/"+lc[f])
            for (const url of new Set(urls)) {
                const m = url.match(/codeforces\.com\/(?:contest|gym)\/(\d+)\/problem\/(\w+)/)
                const key = m ? m[1]+m[2] : url.split("/").pop()
                const ac = m && matches.get(key)
                md.push("| [" + key + "](" + url + ") | [" + rel + "](" + encodeURI(rel) + ") | " + (ac ? "[AC]("+ac+")" : "Pendiente") + " |")
            }
        }
    }
    put(path.join(root, 'PROBLEMS.md'), md.join('\n') + '\n')
}

function link(text) {
    const u = new URL(text)
    if (u.protocol !== 'https:' || u.username || u.password || u.search || u.hash || /[()|]/.test(text))
        fail('Usa un enlace HTTPS sin credenciales ni parámetros.')
    return u
}

function ac(root, [problem, src, submission]) {
    if (!problem || !src || !src.endsWith('.cpp')) fail('tk ac URL archivo.cpp [URL-envío]')
    const data = read(src)
    if (!/\bmain\s*\(/.test(data) || !/\bvoid\s+handler\s*\(\s*int/.test(data) || !/#define\s+FER\b/.test(data))
        fail('Falta la cabecera de concurso. Usa tk new para iniciar una solución.')
    const url = link(problem)
    const id = url.pathname.split('/').filter(Boolean).join('-').replace(/[^\w-]/g, '_')
    if (!id || !/^[a-z0-9.-]+$/.test(url.hostname)) fail('Falta un identificador de problema.')
    const sol = path.join(root, 'Solutions')
    const rel = url.hostname + '/' + id + '.cpp'
    const index = path.join(sol, 'README.md')
    const old = read(index)
    const used = [...data.matchAll(/^\/\/ tk:begin (\w+)/gm)].map(m => '[' + m[1] + '](../Templates/' + m[1] + '.hpp)')
    const row = '| [' + url.hostname + ' / ' + id + '](' + url.href + ') | ' + rel + ' | ' +
        (used.join(', ') || 'Base') + ' | ' +
        (submission ? '[Envío](' + link(submission).href + ')' : '') + ' |\n'
    fs.mkdirSync(path.join(sol, url.hostname), {recursive:true})
    fs.copyFileSync(src, path.join(sol, rel), fs.constants.COPYFILE_EXCL)
    save(index, old, old.trimEnd() + '\n' + row)
    console.log('Guardada Solutions/' + rel)
}
module.exports = {sync, ac}
