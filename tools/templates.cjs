const fs = require('node:fs')
const path = require('node:path')
const handler = /^[ \t]*(?:inline\s+)?void\s+handler\s*\([^)]*\)\s*\{[^{}]*\}/m
const main = /^[ \t]*(?:int|signed|int32_t)\s+main\s*\(/m
const local = /^[ \t]*#[ \t]*include[ \t]*"([^"]+)"[^\n]*$/gm
function fail(message) { throw new Error(message) }

function library(dir) {
    const config = JSON.parse(fs.readFileSync(path.join(dir, 'catalog.json'), 'utf8'))
    const files = fs.readdirSync(dir).filter(f => f.endsWith('.hpp'))
    const modules = new Map(), names = new Map()
    for (const file of files.sort()) {
        const id = path.parse(file).name
        if (modules.has(id)) fail('Nombre duplicado: ' + id)
        let body = fs.readFileSync(path.join(dir, file), 'utf8').replace(/\r\n/g, '\n')
        if (main.test(body)) fail('Mueve el main de ' + file + ' a Examples o Solutions.')
        // Un include opcional disponible en lib debe quedar disponible en el juez.
        body = body.replace(/^#if __has_include\("([^"]+)"\)\n#include "\1"\n#endif$/gm, '#include "$1"')
        const deps = new Set(config.extra[id] || [])
        body = body.replace(local, (_, include) => {
            if (!files.includes(include)) fail(file + ': falta ' + include)
            deps.add(path.parse(include).name)
            return ''
        }).replace(/^[ \t]*#pragma once[ \t]*$/gm, '').trim()
        // Adapt names from older contest headers only in the exported fragment.
        for (const [from, to] of Object.entries(config.rename[id] || {}))
            body = body.replace(new RegExp('\\b' + from + '\\b', 'g'), to)
        const group = Object.keys(config.groups).find(k => config.groups[k].split(' ').includes(id))
        modules.set(id, {id, file, deps: [...deps], body, group: group || 'Otros'})
        names.set(id, id)
    }
    for (const [id, aliases] of Object.entries(config.aliases)) {
        if (!modules.has(id)) fail('Alias sin plantilla: ' + id)
        for (const alias of aliases.split(' ')) names.set(alias, id)
    }
    function resolve(ids) {
        const order = new Set(), visiting = new Set()
        function visit(name) {
            const id = names.get(name)
            if (!id) fail('Plantilla desconocida: ' + name + '. Usa tk list.')
            if (order.has(id)) return
            if (visiting.has(id)) fail('Ciclo: ' + [...visiting, id].join(' -> '))
            visiting.add(id)
            modules.get(id).deps.forEach(visit)
            visiting.delete(id)
            order.add(id)
        }
        ids.forEach(visit)
        return [...order]
    }
    return {config, modules, resolve}
}

function insert(src, lib, ids) {
    const eol = src.includes('\r\n') ? '\r\n' : '\n'
    const h = handler.exec(src), end = src.search(main)
    if (end < 0 || (h && h.index > end)) fail('No se encontró un main compatible.')
    const start = h ? h.index + h[0].length : end
    const seen = new Set()
    let pos = start
    for (const m of src.matchAll(/^\/\/ tk:begin ([\w-]+)\r?\n[\s\S]*?^\/\/ tk:end \1[ \t]*(?=\r?$)/gm)) {
        if (m.index >= end) fail('Bloque fuera de lugar: ' + m[1])
        seen.add(m[1])
        pos = m.index + m[0].length
    }
    if ((src.match(/^\/\/ tk:(?:begin|end) /gm) || []).length !== seen.size * 2)
        fail('Bloques tk incompletos o duplicados. Revisa sus marcas.')
    const blocks = []
    for (const id of lib.resolve(ids)) {
        if (seen.has(id)) continue
        const {body, file} = lib.modules.get(id)
        if (!body || id === 'mcmf') continue
        const signature = body.match(/^(?:namespace|struct|class)\s+([a-zA-Z_]\w*)\s*\{/m)
        if (signature && new RegExp('^(?:namespace|struct|class)\\s+' + signature[1] + '\\s*\\{', 'm').test(src + '\n' + blocks.join('\n')))
            fail('Ya existe ' + signature[1] + ' en el archivo. No se duplicó ' + file + '.')
        if (src.includes('"' + file + '"') || src.includes('lib/' + file + '"'))
            fail('Ya existe un include de ' + file)
        blocks.push('// tk:begin ' + id + '\n' + body + '\n// tk:end ' + id)
    }
    if (!blocks.length) return src
    const block = blocks.join('\n\n').replace(/\n/g, eol)
    return src.slice(0, pos) + eol + eol + block + eol + src.slice(pos)
}

function save(file, old, next) {
    if (old === next) return
    // Keep the Windows hard links between Work and the contest shortcuts.
    if (fs.statSync(file).nlink > 1) {
        if (fs.readFileSync(file,'utf8') !== old) fail('El archivo cambió durante la operación.')
        return fs.writeFileSync(file,next)
    }
    const tmp = file + '.tk-' + process.pid
    fs.writeFileSync(tmp, next, {flag: 'wx', mode: fs.statSync(file).mode})
    try {
        if (fs.readFileSync(file, 'utf8') !== old) fail('El archivo cambió durante la operación.')
        fs.renameSync(tmp, file)
    } finally {
        if (fs.existsSync(tmp)) fs.unlinkSync(tmp)
    }
}
module.exports = {library, insert, save, fail}
