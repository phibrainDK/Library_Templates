# Library_Templates

Biblioteca personal de programación competitiva en C++17.

| Quiero… | Ir a |
|---|---|
| Elegir un algoritmo | [Catálogo y dependencias](CATALOG.md) · [Cabeceras](Templates/) |
| Empezar un problema | [Work](Work/README.md) · [Cabecera inicial](tools/base.cpp) |
| Consultar una solución aceptada | [Soluciones por juez](Solutions/README.md) |
| Revisar versiones anteriores | [Ejemplos](Examples/) |
| Medir o probar un algoritmo | [Lab](Lab/README.md) |

## GNU Make en WSL

Trabaja desde la raíz o desde [Work](Work/README.md). El Makefile usa GCC, Python 3.8+, GNU time y clang-format. Las tareas de plantillas usan Node.js 22. Si no hay Node en WSL, se puede usar node.exe de Windows en una unidad montada.

```bash
make help
make new P=ronda T=lazy
make tk dsu P=ronda
make ronda IN=entrada.txt
make bench P=ronda IN=entrada.txt REPEAT=3
make benches
make check
```

`make ac` formatea, compila y ejecuta tu propio `Work/ac.cpp` con la entrada `in`. También funcionan `make cf`, `make main` y el nombre de cualquier otro archivo de trabajo. En una copia nueva crea primero el archivo con `make new P=ac`. Usa `FMT=0` para omitir el formateo o `make build P=ac` para compilar sin ejecutar. Consulta [Lab](Lab/README.md) para generar casos y comparar soluciones.

## Uso directo de tk

Necesitas Node.js 22. En PowerShell usa `.\tk`. En Linux o WSL usa `./tk`.

```powershell
.\tk new ronda.cpp
.\tk lazy ronda.cpp
.\tk lazy dsu cf.cpp
.\tk list grafos
.\tk deps ntt
.\tk find 914F
```

Sin archivo de destino, `.\tk lazy` inserta la plantilla en main.cpp. Si el archivo está vacío, añade la cabecera personal. Con un archivo existente respeta el código antes de handler y el cuerpo de main. Guarda el archivo antes de usar la tarea de VS Code **tk: insertar plantilla**.

### Lazy propagation

`lazy` incluye el árbol de suma en rango y consulta de mínimo y máximo. Los intervalos son semiabiertos. El siguiente ejemplo suma 5 en los índices 2, 3 y 4.

```cpp
st_min.n = 8;
st_min.build();
st_min.modify(2, 5, M(5), 1, 0, 8);
auto ans = st_min.query(0, 8, 1, 0, 8);
cout << ans.mn << " " << ans.mx << "\n"; // 0 5
```

### Añadir plantillas

1. Crea `Templates/nombre.hpp` con el algoritmo sin main. Se inserta sobre la cabecera de concurso. Algunas plantillas usan sus tipos y macros.
2. Declara las dependencias locales con `#include "otra.hpp"`. Para dependencias implícitas usa `extra` en [catalog.json](Templates/catalog.json). Registra ahí el grupo y los alias.
3. Ejecuta `.\tk sync` para reconstruir el índice y `bash Lab/check.sh` para verificar el resultado. El orden se calcula al insertar. Los fragmentos compartidos aparecen una sola vez.

### Registrar un AC

Una vez aceptado el código, ejecuta `.\tk ac URL_DEL_PROBLEMA ronda.cpp URL_DEL_ENVIO`. El enlace al envío es opcional. Se copia el archivo completo con su cabecera, se enlazan las plantillas marcadas y se conserva cualquier solución previa. El comando confía en tu confirmación del veredicto y solo escribe en local.

El índice público enlaza a los envíos individuales aceptados. Las fuentes quedan en local. Los ejemplos históricos son anteriores a este índice y su versión puede diferir del envío aceptado.
