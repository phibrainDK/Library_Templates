# Bench de bordes del CD — fase 1

Se mide `cf.cpp` sin modificarlo. La fase 2 (optimizaciones) queda pendiente.
Los CSV y la identificacion exacta del entorno/fuente estan en `results_edges/`.

**Resultado:** 1 segundo no esta garantizado para 200000 operaciones. Con pila
ilimitada, 200000 cambios de estado repartidos en la cadena dieron una mediana
de 1278 ms, y en la oruga profunda 1157 ms. Las consultas puras medidas fueron
mas rapidas. No se aplicaron optimizaciones; esa es la fase 2.

## Reproducir

Desde la raiz del proyecto en PowerShell:

```powershell
wsl python3 bench_cd/scripts/bench_edges.py
wsl python3 bench_cd/scripts/bench_edges.py --spread
wsl python3 bench_cd/scripts/bench_edges.py --unlimited
```

Reutiliza `harness/extract_cd_only.py`, compila `harness/bench_edges.cpp` en
`/tmp/bench_cd_edges` y regenera `results_edges/raw.csv`, `summary.csv` y
`environment.json`. La corrida es secuencial, con tres procesos nuevos por
combinacion exitosa y una semilla fija; los fallos se registran y no se repiten.
La primera orden inicia una corrida; las otras agregan cargas repartidas y
la confirmacion con pila ilimitada, respectivamente, sin repetir combinaciones
ya registradas. Se conserva `cf_cd_snapshot.h`, la entrada exacta al compilador.
Se comprueba que la parte del fuente hasta el cierre de CD siga coincidiendo;
ediciones simultaneas de main/HLD no invalidan la medicion aislada del CD.

## Que se mide

- `build_ms`: exclusivamente `cd.build()`, despues de cargar las aristas.
- `ops_ms`: exclusivamente ejecutar las operaciones pregeneradas en memoria.
  Incluye el despacho de tipo, contadores y checksum; no lectura de stdin.
- `build_ops_ms`: mediana de build + operaciones en cada repeticion.
  No es el tiempo completo del programa ni incluye el `map` del main.
- `prep_ms`: activaciones previas para que las consultas puras tengan nodos
  activos. Se informa por separado y no se cuenta entre las q operaciones.
- `rss_kib`: pico RSS del proceso completo, incluido el harness, sus vectores
  para generar operaciones y para estudiar los recorridos. No es memoria
  exclusiva del CD.
- `wall_ms` en el CSV crudo: incluye generacion, analisis estructural y
  preparacion del harness. No sirve para estimar el wall time de la solucion.
- `depth`: maximo numero de centroides visitados por una actualizacion.
- `query_work`: maximo sobre todos los nodos de la suma de iteraciones de los
  bucles de `ST::query` que ejecutaria `CD::query`.
- `update_work`: maximo sobre todos los nodos de las iteraciones de ascenso
  de `ST::modify`, sumadas por todos sus ancestros centroides.

Los benchmarks anteriores (`bench_pure`) incluyen parseo de operaciones en
OPS_MS; esta suite lo excluye. Sus tiempos no son directamente intercambiables.
No hay modificaciones ni instrumentacion dentro de CD/ST. Los contadores de
trabajo se calculan antes del tramo medido reproduciendo solo los indices de
los bucles, sin consultar ni modificar los valores del ST.

## Arboles y razon de incluirlos

| Nombre | Construccion | Que fuerza |
| --- | --- | --- |
| star | Un centro y n-1 hojas | CD de como maximo dos niveles; caso favorable |
| chain | Camino de n nodos | Profundidad original n, CD profundo y riesgo de desbordar pila |
| balanced | Padre de v: (v-1)/2, etiquetas desde 0 | Muchos nodos con cadenas de centroides largas |
| shuffled | El mismo balanceado, aristas insertadas en orden aleatorio | Cambia orden DFS, bloques e indices del ST sin cambiar las distancias del arbol |
| ternary | Padre de v: (v-1)/3 | Mas ramas, menos niveles que el binario |
| random | Cada v se conecta a un nodo anterior uniforme | Referencia no adversarial; no es muestreo uniforme de todos los arboles etiquetados |
| broom | Camino de n/2, resto hojas en su extremo | Mezcla recursion profunda con una region ancha |
| caterpillar | Camino de n/2, resto hojas repartidas en el camino | Espina larga y muchas ramas laterales |

Tambien se prueban binarios de 131070, 131071 y 131072 nodos: alrededor del
arbol binario perfecto de 2^17-1, donde cambian la distribucion de subarboles
y la alineacion de los rangos sobre el ST de tamano M.

## Cargas de operaciones

| Modo | Seleccion de nodos y operaciones |
| --- | --- |
| mixed | Nodo uniforme; probabilidades 40% activate, 20% deactivate, 40% query. Incluye updates redundantes, que el CD actual ejecuta completos |
| query_wide | 100% query; elige al azar entre los 4096 nodos de mayor query_work (o todos si n es menor) |
| query_hot | 100% query al unico nodo de mayor query_work; muestra el efecto de repetir las mismas lecturas |
| toggle_wide | Alterna el estado real de nodos elegidos entre los 4096 de mayor update_work; cada activate/deactivate cambia estado |
| toggle_hot | Alterna activate/deactivate en el unico nodo de mayor update_work |
| root | Repite activate, deactivate, query en la raiz del CD |
| query_uniform | Consultas a nodos uniformes de todo el arbol |
| toggle_uniform | Cambios reales de estado a nodos uniformes de todo el arbol |
| query_deep / toggle_deep | Consulta/cambia estado entre todos los nodos de profundidad maxima en el CD |
| activate_sweep | Activa cada nodo una vez en orden aleatorio; n=q=200000 |
| deactivate_sweep | Desactiva cada nodo una vez en orden aleatorio, partiendo de todos activos; la activacion previa queda en prep_ms |

Los nodos adversariales se eligen a partir del CD construido por esta version,
no suponiendo que una hoja del arbol original tenga el peor recorrido.
Mayor numero de iteraciones no garantiza mayor tiempo: localidad de memoria,
ramificaciones y distribucion de rangos tambien influyen. Esta es una busqueda
de casos exigentes, no una demostracion del maximo tiempo entre todos los
arboles y secuencias posibles.

## Complejidad que explica los casos

Si h es el numero de centroides en la cadena de un nodo y
M = nodes_distance.size(), actualizar cuesta O(h log M). Cada paso hacia un
padre centroide reduce el tamano del componente al menos a la mitad en sentido
descendente, por lo que h <= floor(log2(n))+1, como maximo 18 para n=200000.
La consulta hace una consulta de rango inicial y como maximo dos por cada
ancestro: O(h log M). Las distancias ya se leen del array; el LCA no se ejecuta
en `CD::query`.

M es la suma de longitudes de las cadenas de centroides de todos los nodos,
O(n log n). Una estrella tiene M=2n-1 para n>2; arboles profundos en el CD
requieren muchos mas elementos y mas memoria en el ST.

La profundidad del CD y la profundidad del arbol original son diferentes.
Un camino mantiene h logaritmico, pero el `dfs` de construccion recorre el
arbol original recursivamente y puede agotar la pila antes de medir operaciones.
Se conservaron las mediciones iniciales con pila normal y de 64 MiB. Por
indicacion del usuario, la confirmacion final usa pila ilimitada mediante
`setrlimit(RLIMIT_STACK, RLIM_INFINITY)` solo en los hijos del benchmark.
La pila no se considera un problema pendiente de esta evaluacion.

## Resultados

Entorno: Intel Core i9-12900H, WSL2, g++ 9.4.0, `-O2 -std=c++17` mas el
`pragma O3,unroll-loops` del fuente. Medianas de tres ejecuciones; CPU no
reservada. No equivalen a una garantia para otro equipo o para el juez.

### Escala de n y q juntos

Cada celda indica **build / operaciones en ms**, carga mixed, primera tanda.
Para n=1, las ocho formas coinciden: build 0.57-0.99 ms, operaciones por debajo
de la resolucion de 0.001 ms del reporte. En la cadena de 200000 se muestra la
tanda con 64 MiB; la confirmacion ilimitada aparece mas abajo.

| Arbol | n=q=1000 | 10000 | 50000 | 100000 | 200000 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Estrella | 1.0 / 0.10 | 3 / 2 | 8 / 9 | 20 / 23 | 31 / 60 |
| Cadena | 1.7 / 0.55 | 7 / 13 | 39 / 110 | 76 / 337 | 155 / 750 |
| Binario | 1.5 / 0.55 | 6 / 12 | 26 / 116 | 69 / 351 | 106 / 538 |
| Binario reordenado | 1.7 / 0.52 | 11 / 15 | 42 / 98 | 93 / 240 | 201 / 523 |
| Ternario | 1.5 / 0.39 | 5 / 7 | 17 / 64 | 41 / 145 | 83 / 374 |
| Random | 1.4 / 0.39 | 8 / 7 | 45 / 61 | 97 / 157 | 261 / 381 |
| Escoba | 1.4 / 0.35 | 5 / 6 | 21 / 50 | 40 / 135 | 76 / 295 |
| Oruga | 1.4 / 0.62 | 6 / 11 | 32 / 104 | 54 / 233 | 168 / 735 |

### q independiente, n=200000 binario

Solo operaciones, ms. Cada fila se midio, no se extrapolo.

| q | Mixed | Query uniforme | Toggle uniforme |
| ---: | ---: | ---: | ---: |
| 1000 | 3.96 | 2.93 | 6.50 |
| 10000 | 37.00 | 20.35 | 53.53 |
| 50000 | 154.61 | 106.03 | 248.38 |
| 100000 | 392.60 | 218.23 | 538.00 |
| 200000 | 538.34 | 340.20 | 934.03 |

No se espera proporcionalidad exacta entre filas de tandas distintas: cambian
el estado acumulado, la reutilizacion de memoria y las condiciones del equipo.

### Operaciones separadas y adversariales, n=q=200000

Solo operaciones, ms, tanda de cargas repartidas. Cadena con 64 MiB; el resto
con pila inicial. `Deep` distribuye entre todos los nodos de maxima profundidad.

| Arbol | Query uniforme | Toggle uniforme | Query deep | Toggle deep |
| --- | ---: | ---: | ---: | ---: |
| Estrella | 71 | 74 | — | — |
| Cadena | 509 | 1076 | 478 | 1238 |
| Binario | 340 | 934 | 412 | 934 |
| Binario reordenado | 307 | 1031 | 372 | 998 |
| Ternario | 339 | 688 | — | — |
| Random | 377 | 624 | 59 | 200 |
| Escoba | 248 | 608 | — | — |
| Oruga | 498 | 1079 | 506 | 1020 |

Activaciones y desactivaciones aisladas, cada nodo exactamente una vez:

| Arbol | 200000 activate | 200000 deactivate |
| --- | ---: | ---: |
| Binario | 1059 ms | 1042 ms |
| Oruga | 1224 ms | 1126 ms |

Esto demuestra que la mezcla 40/20/40 oculta casos que superan 1 segundo.
Una tanda de actualizaciones dispersas puede costar mas que una de consultas.

### Casos que vuelan y por que

En n=q=200000, repetir la raiz del CD dio aproximadamente 4-5 ms para las
200000 operaciones de root. Consultar repetidamente un unico nodo de maximo
trabajo dio 56 ms en binario y 58 ms en oruga. Repartir las consultas por todo
el arbol subio a 340 y 498 ms, respectivamente.

Las consultas repetidas siguen haciendo sus recorridos; el acceso reiterado a
los mismos datos favorece la cache. La estrella ademas visita como maximo dos
centroides. El caso random/deep puede seleccionar un conjunto muy reducido:
restringirse a maxima profundidad no implica dispersar muchos accesos.

### Trabajo estructural al limite

| Arbol | M | Max. centroides por update | Max. iteraciones ST/query | Max. iteraciones ST/update |
| --- | ---: | ---: | ---: | ---: |
| Estrella | 399999 | 2 | 34 | 38 |
| Cadena | 3337875 | 18 | 166 | 396 |
| Binario | 3151915 | 17 | 168 | 374 |
| Binario reordenado | 3151915 | 17 | 168 | 374 |
| Ternario | 2267146 | 12 | 187 | 253 |
| Random | 1941533 | 16 | 196 | 336 |
| Escoba | 1868929 | 18 | 165 | 378 |
| Oruga | 3237892 | 18 | 169 | 396 |

El random tiene el maximo contador de query de esta tabla, pero no el peor
tiempo general. El conteo de bucles no modela por si solo cache ni patrones de
acceso. En cambio, la cadena y la oruga acumulan hasta 396 niveles de ST
actualizados en una sola operacion: cerca de 79.2 millones en 200000 updates
si todos eligiesen nodos con ese costo maximo.

En los binarios de 131070/131071/131072 nodos, con q=200000, mixed dio
629/547/584 ms; query_wide 120/140/106 ms y toggle_wide 302/327/301 ms.
No aparecio una explosion de tiempo en esa frontera. Los CSV incluyen los
rangos de tres repeticiones; estos saltos no prueban que la alineacion sea su
unica causa.

### Confirmacion con pila ilimitada

Medianas, n=q=200000, ms. Todas estas filas terminaron correctamente con pila
ilimitada. `Build+mixed` es la mediana de la suma por corrida.

| Arbol | Build | Mixed | Build+mixed | Toggle uniforme | Toggle deep |
| --- | ---: | ---: | ---: | ---: | ---: |
| Estrella | 60 | 123 | 183 | — | — |
| Cadena | 200 | 948 | 1153 | 1278 | 1170 |
| Binario | 128 | 866 | 1006 | 1066 | 990 |
| Binario reordenado | 384 | 910 | 1312 | 942 | 1050 |
| Ternario | 122 | 601 | 714 | — | — |
| Random | 512 | 768 | 1280 | — | — |
| Escoba | 122 | 474 | 596 | — | — |
| Oruga | 165 | 937 | 1111 | 1095 | 1157 |

Variacion en las cargas que superan el objetivo, tres repeticiones:

| Caso | Minimo | Mediana | Maximo |
| --- | ---: | ---: | ---: |
| Cadena, toggle uniforme | 1140 | 1278 | 1278 |
| Cadena, toggle deep | 1134 | 1170 | 1184 |
| Binario, toggle uniforme | 1052 | 1066 | 1180 |
| Oruga, toggle deep | 1028 | 1157 | 1263 |

La ultima tanda fue mas lenta en varios casos que la inicial. No se aislaron
frecuencia, carga del equipo ni efectos del layout de memoria; no se atribuye
esa diferencia a cambiar el limite de pila. Los rangos y las tandas completas
quedan guardados, en vez de escoger solo el mejor tiempo. Aun en tandas previas
hubo actualizaciones por encima de 1 segundo.

Cobertura total: **172 combinaciones y 504 ejecuciones**. Hay 166 combinaciones
exitosas con tres repeticiones y seis fallos historicos con pila inicial de
8 MiB. Se resolvio la medicion de la cadena usando mas pila, sin modificar CD.
El mayor RSS observado fue 153384 KiB (149.8 MiB), incluyendo los buffers del
harness. `raw.csv` contiene cada ejecucion y `summary.csv` sus agregados.

## Lectura para la fase 2, sin implementar cambios

1. Prioridad: `activate_node`/`deactivate_node` y sus multiples `ST::modify`.
   La dispersion de nodos importa: repetir el mismo nodo oculta el costo de
   acceder a posiciones distintas. Las cargas toggle y sweep prueban cambios
   reales, por lo que saltarse updates redundantes no resolveria esos casos.
2. Despues, build si el limite de 1 segundo es de la solucion completa. Por
   ejemplo, mixed puede quedar debajo de 1 segundo y build+mixed superarlo.
3. `query` no fue el mayor costo temporal observado. Conservar las cargas
   query_uniform y query_deep como controles al optimizar las actualizaciones.

Se mantiene la logica actual, sus tipos y el ST. No se ha demostrado un peor
arbol absoluto; si se ha demostrado con casos concretos que el objetivo de
1 segundo no se cumple para todas las cargas medidas.
