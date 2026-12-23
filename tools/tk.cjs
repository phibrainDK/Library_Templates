#!/usr/bin/env node
const fs = require('node:fs')
const path = require('node:path')
const {library, insert, save, fail} = require('./templates.cjs')
const root = path.dirname(__dirname)
const base = path.join(__dirname, fs.existsSync(path.join(__dirname,'base.local.cpp')) ? 'base.local.cpp' : 'base.cpp')
function fresh(lib, ids) {
    const poem = path.join(__dirname,'poem.local.txt')
    const prefix = fs.existsSync(poem) ? fs.readFileSync(poem,'utf8') : ''
    return insert(prefix + fs.readFileSync(base,'utf8'), lib, [...lib.defaults, ...ids])
}
const args = process.argv.slice(2)
// Node de Windows no siempre detecta la terminal de WSL.
const color = args[0] === '--color' || (process.stdout.isTTY && !process.env.NO_COLOR && process.env.TERM !== 'dumb')
if (args[0] === '--color') args.shift()
const paint = (text, code) => color ? '\x1b[' + code + 'm' + text + '\x1b[0m' : text
const heading = text => paint(text, '1;36')
const result = (label, detail) => console.log(paint(label.padEnd(12), '1;32'), detail)
let dir = path.join(root, 'Templates')
if (args[0] === '--lib') {
    args.shift()
    dir = path.resolve(args.shift())
}
const help = [
    'tk lazy [cf.cpp]          Inserta después de handler. Por defecto usa main.cpp.',
    'tk lazy dsu a.cpp         Admite varias plantillas.',
    'tk reset main.cpp         Guarda una copia y restaura la cabecera.',
    'tk new ronda.cpp lazy     Crea un archivo con tu cabecera. Nunca sobrescribe.',
    'tk list [texto]           Busca nombres y alias.',
    'tk find 914F              Busca problemas AC por ID o título.',
    'tk deps ntt               Muestra el orden de dependencias.',
    'tk show lazy              Escribe el fragmento en stdout.',
    'tk sync                   Regenera el catálogo y los enlaces locales.',
    'tk ac URL archivo.cpp [URL-envío]   Registra una solución aceptada localmente.'
].join('\n')

function run() {
    const lib = library(dir)
    const work = path.join(root,'Work')
    const fromRoot = [root,path.dirname(root)].includes(process.cwd())
    function contestFile(name) {
        if (!fromRoot || !name || path.basename(name) !== name) return name
        const dest = path.join(work, name)
        if (fs.existsSync(name) && fs.existsSync(dest) &&
            fs.statSync(name,{bigint:true}).ino !== fs.statSync(dest,{bigint:true}).ino)
            fail('Hay dos copias de ' + name + '. Indica una ruta explícita.')
        return fs.existsSync(name) ? name : dest
    }
    if (!args.length || ['help', '-h', '--help'].includes(args[0])) return console.log(help)
    if (args[0] === 'find') {
        const needle = args.slice(1).join(' ').toLowerCase()
        if (!needle) fail('Indica el número o el título del problema.')
        return require('./search.cjs')(root, needle, heading)
    }
    if (args[0] === 'sync' || args[0] === 'ac') {
        const repo = require('./repository.cjs')
        if (args[0] === 'sync') {
            repo.sync(root, dir, lib)
            require('./search.cjs')(root)
            return result('Índices', lib.modules.size + ' plantillas  ·  soluciones actualizadas')
        }
        args[2] = contestFile(args[2])
        return result('Guardada', repo.ac(root, args.slice(1)))
    }
    if (args[0] === 'list') {
        const filter = args.slice(1).join(' ').toLowerCase()
        const groups = new Map()
        let count = 0, width = 0
        for (const {id, group} of lib.modules.values()) {
            const aliases = lib.config.aliases[id] || ''
            if (![id, aliases, group].join('  ').toLowerCase().includes(filter)) continue
            if (!groups.has(group)) groups.set(group, [])
            groups.get(group).push({id, aliases})
            if (aliases) width = Math.max(width, id.length + 2, group.length + 5)
            count++
        }
        if (!count) return console.log('Sin coincidencias para "' + filter + '".')
        console.log(`${count} ${count === 1 ? 'plantilla' : 'plantillas'}  ·  ${groups.size} ${groups.size === 1 ? 'categoría' : 'categorías'}`)
        for (const group of [...groups.keys()].sort((a, b) => a.localeCompare(b, 'es'))) {
            const rows = groups.get(group)
            const title = `${group} (${rows.length})`
            const hasAliases = rows.some(row => row.aliases)
            console.log('\n' + heading(hasAliases ? title.padEnd(width) + '   Alias' : title))
            for (const {id, aliases} of rows) {
                const name = '  ' + id
                console.log(aliases ? name.padEnd(width) + '   ' + aliases.trim().split(/\s+/).join(', ') : name)
            }
        }
        return
    }
    const cmd = ['new','reset','show','deps','add'].includes(args[0]) ? args.shift() : 'add'
    const file = ['new','reset'].includes(cmd) ? args.shift() : /\.(cpp|cc|cxx)$/i.test(args.at(-1)) ? args.pop() : 'main.cpp'
    const ids = args.flatMap(s => s.trim().toLowerCase().split(/[,+\s]+/)).filter(Boolean)
    if (!ids.length && !['new','reset'].includes(cmd)) fail(help)
    const order = lib.resolve(ids)
    if (cmd === 'deps') {
        console.log(heading('Orden de inserción (' + order.length + ')'))
        return console.log('  ' + order.join(' → '))
    }
    if (cmd === 'show') return console.log(order.map(id => lib.modules.get(id).body).join('\n\n'))
    if (!file || !/\.(cpp|cc|cxx)$/i.test(file)) fail('Indica un archivo .cpp, .cc o .cxx.')
    const target = path.resolve(contestFile(file))
    if (target.startsWith(dir + path.sep) || target.startsWith(__dirname + path.sep) ||
        target.startsWith(path.join(root,'Templates') + path.sep) ||
        target.startsWith(path.join(root,'Solutions') + path.sep))
        fail('Elige un archivo de concurso fuera de las plantillas.')
    if (cmd === 'new') {
        fs.writeFileSync(target, fresh(lib, ids), {flag: 'wx'})
        return result('Creado', path.relative(process.cwd(),target))
    }
    if (!fs.lstatSync(target).isFile()) fail('Se necesita un archivo regular.')
    const old = fs.readFileSync(target, 'utf8')
    if (old.includes('\uFFFD') || old.includes('\0')) fail('Guarda el archivo como UTF-8.')
    if (cmd === 'reset') {
        const canonical = path.join(work,path.basename(target))
        if (path.dirname(target) !== work && !(fs.existsSync(canonical) &&
            fs.statSync(canonical,{bigint:true}).ino === fs.statSync(target,{bigint:true}).ino))
            fail('Solo se puede reiniciar un archivo de Work.')
        const next = fresh(lib, ids)
        if (old === next) return result('Sin cambios', file)
        const backups = path.join(work,'.backups')
        fs.mkdirSync(backups,{recursive:true})
        const backup = path.join(backups,Date.now() + '-' + path.basename(target))
        fs.writeFileSync(backup,old,{flag:'wx'})
        result('Respaldo', path.relative(process.cwd(),backup))
        save(target,old,next)
        return result('Restablecido', file)
    }
    const next = old.trim() ? insert(old, lib, ids) : fresh(lib, ids)
    save(target, old, next)
    if (old === next) return result('Sin cambios', file)
    result('Actualizado', file + '  ·  ' + order.join(', '))
}

try { run() } catch (e) {
    console.error(paint('Error       ', '1;31'), e.message)
    process.exitCode = 1
}
