# Library_Templates

Biblioteca personal de programación competitiva en C++17.

**Práctica de phibrain** · [Codeforces ≥ 2000](Solutions/Codeforces/) · [Yosupo](Solutions/Yosupo/) · [AtCoder](Solutions/AtCoder/) · [CodeChef](Solutions/CodeChef/) · [SPOJ](Solutions/SPOJ/)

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

## Empezar de nuevo y buscar AC

`make new`, `make reset` y la primera inserción en un archivo vacío incluyen `debug_trace`, `mod_arithmetic`, `hashing`, `pbds` y `rng`. Puedes cambiar la lista `defaults` en `Templates/catalog.json`. Usa `make lazy` o `make tk lazy dsu` para añadir plantillas a main.cpp. Los bloques existentes se conservan y las dependencias se insertan una sola vez.

Guarda los cambios del editor antes de usar `make reset`. Reemplaza el contenido del archivo y conserva una copia en `Work/.backups/`. Si existe `tools/poem.local.txt`, se añade antes de la cabecera base.

| Comando | Resultado |
|---|---|
| `make reset` | Reinicia main.cpp con la cabecera y main vacío |
| `make reset P=cf T=lazy` | Reinicia cf.cpp e inserta lazy con sus dependencias |
| `make lazy P=cf` | Añade lazy al código actual |
| `make find q_binomial` | Busca por título, código o ID de envío en los índices |
| `make find Codeforces 2400` | Lista los AC de rating 2400 con sus rutas locales |
| `make find 150E` | Localiza el problema por su ID e indica el rating |
| `make sync` | Actualiza el catálogo y el índice local de fuentes |
| `make yosupo` | Actualiza los AC de phibrain mediante la API de Library Checker |
| `make atcoder` | Actualiza el historial desde AtCoder Problems e importa descargas locales |
| `make import-ac` | Lee el historial local y los JSON de AtCoder y SPOJ en Descargas. Admite `DIR=/ruta` |

El [historial por juez](Solutions/) separa los AC de las plantillas. Los comandos de importación y búsqueda funcionan sin publicar cambios en Git.

En [Codeforces](Solutions/Codeforces/), cada carpeta corresponde al rating del problema. Por ejemplo, [3000](Solutions/Codeforces/3000/) contiene el índice de ese nivel. En la copia local, las fuentes siguen el formato `Solutions/Codeforces/3000/150E - Freezing with Style - 390870906.cpp`.

[Yosupo](Solutions/Yosupo/) conserva el índice por temas y los envíos de cada problema. Los rangos son estimaciones personales de la dificultad de implementar una solución desde cero. Usa `make find Yosupo 2400`, `make find Yosupo NTT` o `make find Yosupo q_binomial`. Las [técnicas y estimaciones](tools/yosupo-levels.txt) se agrupan por límite inferior. Los problemas nuevos quedan en `Sin rating` hasta clasificarlos.

[SPOJ](Solutions/SPOJ/) usa rangos estimados de 400 puntos y etiquetas de técnicas. Prueba `make find SPOJ 2400`, `make find SPOJ HLD` o `make find SPOJ GSS`. La clasificación es provisional y se puede editar en [spoj-levels.txt](tools/spoj-levels.txt). Cada línea agrupa códigos que comparten el límite inferior del rango y las etiquetas. Los nuevos problemas sin clasificar aparecen en `Sin rating`.

[AtCoder](Solutions/AtCoder/) usa la dificultad estimada de AtCoder Problems en intervalos de 400 puntos. Usa `make find AtCoder 2000` para consultar el rango 2000–2399. Los problemas sin estimación aparecen en `Sin rating`.

[CodeChef](Solutions/CodeChef/) agrupa las soluciones en intervalos de 100 puntos. Usa `make find CodeChef 1500` para consultar el intervalo 1500–1599 o `make find INCMEX` para buscar por código. El índice usa los metadatos locales de `Lab/local/chef-meta.json`.

### Cómo asignar y actualizar la dificultad

Los valores de distintos jueces pueden representar esfuerzos distintos. Compara primero problemas del mismo juez. El rating corresponde al problema y se conserva para todos sus AC.

| Juez | Origen y cálculo | Cómo actualizar desde la raíz de Library_Templates |
|---|---|---|
| Codeforces | Rating exacto de `problem.rating` en el historial. Solo AC individuales con rating ≥ 2000. | Actualiza los JSON de `../review` y ejecuta `node tools/import-cf.cjs`. |
| AtCoder | Estimación de AtCoder Problems. Para valores brutos d menores de 400 se usa 400 × exp(d/400 − 1). Se redondea al entero más cercano y se agrupa de 400 en 400. | `make atcoder` actualiza el historial y el modelo. Si falta la estimación, se conserva «Sin rating». |
| CodeChef | Dificultad positiva del catálogo de práctica, en grupos de 100. Sin dato positivo queda «Sin rating». | Actualiza `Lab/local/chef-ac.json` y `Lab/local/chef-meta.json` y ejecuta `make import-ac`. |
| SPOJ | Estimación personal por técnica, complejidad y dificultad de implementación. Intervalos de 400. | Importa el historial con `make import-ac`, edita [spoj-levels.txt](tools/spoj-levels.txt) y repite la importación. |
| Yosupo | Estimación personal del esfuerzo de resolver desde cero. Intervalos de 400 desde 800, con un último grupo de 3200 o más. | Ejecuta `make yosupo`, completa [yosupo-levels.txt](tools/yosupo-levels.txt) y revisa [las categorías](tools/yosupo-categories.json). |

#### Criterio para Yosupo y SPOJ

1. Revisa el enunciado, los límites y la técnica del AC. Estima el trabajo de deducir e implementar una solución eficiente sin copiar una plantilla. El número de envíos y la longitud del código no determinan la dificultad.
2. Busca dos problemas cercanos del mismo juez con `make find Yosupo Gaussian` o `make find SPOJ HLD`. Usa el mismo tramo si exigen un esfuerzo similar. Sube de tramo cuando la variante requiera otra idea, una optimización esencial o un manejo más difícil de casos límite.
3. Registra cada identificador una sola vez con el formato `límite_inferior técnica: id1 id2`. Usa el identificador de la URL de Yosupo o el código de SPOJ. Conserva la capitalización.

Ejemplos de la actualización de Yosupo de diciembre de 2026

| Rango | Referencia y motivo |
|---|---|
| 1600–1999 | Producto y potencia de matrices combinan multiplicación por bloques y exponenciación binaria. |
| 2000–2399 | Rango, determinante e inversa en un cuerpo exigen elegir pivotes y controlar la singularidad. El determinante ya servía de referencia en este tramo. |
| 2400–2799 | Resolver un sistema exige devolver una solución particular y una base del núcleo. Un determinante con módulo compuesto requiere tratar pivotes sin inverso. Los números de Bernoulli usan la inversión de una serie formal. |
| 2800–3199 | El polinomio característico combina una reducción por semejanza a Hessenberg con una recurrencia de polinomios. |

#### Antes de cada publicación

1. Actualiza solo los jueces con historial nuevo. Revisa «Sin rating» en Yosupo y SPOJ y clasifica los nuevos AC con evidencia suficiente. Documenta las dudas pendientes.
2. Tras editar niveles de Yosupo, regenera con `python3 tools/yosupo.py --offline` usando la caché de la última descarga. Si cambia el rango, mueve las fuentes locales al nuevo directorio del problema sin sobrescribir archivos. Verifica el recuento de fuentes y retira únicamente los índices de rangos que hayan quedado vacíos.
3. Ejecuta `make sync` y `make check`. Compara los totales de problemas y AC con la importación, comprueba que se conservan los enlaces anteriores y revisa `git diff --cached --check` tras preparar los cambios. En `Solutions/` publica solo los índices Markdown. Las fuentes, exportaciones y cachés quedan en local.

### Copias locales de AtCoder y SPOJ

1. Usa `make atcoder` para obtener el historial de phibrain. Para SPOJ guarda el historial en texto plano en `../spoj.txt`, junto a la carpeta del repositorio.
2. Ejecuta `make export-ac`. En `chrome://extensions` activa el modo de desarrollador y carga la carpeta descomprimida `Lab/local/export-ac`. Si ya estaba instalada, pulsa **Recargar**.
3. Desde el perfil del juez con sesión iniciada abre **AC locales · phibrain** y pulsa **Iniciar descarga**. Deja abierta la pestaña. El panel permite guardar un JSON parcial si se interrumpe el proceso.
4. Ejecuta `make import-ac` tras descargar el JSON. El importador comprueba el ID contra el historial AC y prepara la lista pendiente para la siguiente descarga. Se busca una fuente por problema, empezando por el AC más reciente.

Para importar un envío individual de SPOJ, abre su ID en el historial y guarda únicamente el texto de la fuente como `spoj-26155937.txt` en Descargas, sustituyendo el número por el ID correspondiente. Ejecuta `make import-ac`. Si el juez deniega el acceso, deja la descarga en pausa.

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
