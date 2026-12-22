# Centroid decomposition

Template: [centroid_decomposition.hpp](centroid_decomposition.hpp).
Extraido del CD probado en `cf.cpp`; la solucion de ese archivo se conserva.
Incluye su ST de maximos dentro de CD, sin depender de un `st` global.
Conserva `ll`, `beg`, `start`, `FER`, `pb`, `ff`, `ss`, `sz` y la misma logica.
Los macros se definen solo si el archivo que incluye el header no los define.

```cpp
#include "lib/centroid_decomposition.hpp"

CD cd; // global/static: contiene arrays grandes

int main() {
    cd.init(3);
    cd.add(0, 1);
    cd.add(1, 2);
    cd.build();
    cd.activate_node(2);
    assert(cd.query(0) == 2);
    assert(cd.lca(1, 2) == 1);
    cd.deactivate_node(2);
    assert(cd.query(0) == -1);
}
```

- Arbol conectado sin pesos, raiz original 0, vertices `[0,n)`, `1 <= n <= 200000`.
- `init(n)` permite reutilizar la instancia para otro arbol. Agregar sus n-1
  aristas y llamar a `build()` una sola vez despues de cada init.
- `build()` empieza con todos los vertices inactivos. Despues no cambiar aristas.
- Activar/desactivar es booleano, no cuenta multiplicidad. Repetir una operacion
  deja el mismo estado. Para multiset, llevar un contador externo por vertice.
- `query(u)` devuelve la distancia al activo mas lejano en TODO el arbol, o -1
  si no hay activos. No filtra por subarbol original.
- `beg` es preorder del arbol de centroides, no del arbol original.
- `start[c] + beg[v] - beg[c]` localiza la distancia guardada si c es ancestro
  de v en el arbol de centroides.

## Complejidad

El preprocesamiento **del LCA** es O(n) en tiempo y memoria; `lca` y `dist`
son O(1). Usa Euler y RMQ por bloques de tamano Theta(log n) con mascaras,
basado en el tutorial de https://codeforces.com/blog/entry/78931.

El **build completo del CD** es O(n log n), no O(n). Guarda O(n log n)
distancias y un ST sobre ellas. Activar, desactivar y consultar cuesta
O(log n * log M) = O(log^2 n), donde M es `nodes_distance.size()`.

## Verificacion de la extraccion

Reutiliza los harness de `bench_cd` con `-DCD_LIBRARY`; sin ese define mantienen
su comportamiento anterior, leyendo el extracto de `cf.cpp` en `/tmp`.

```powershell
wsl bash -c 'g++ -O2 -std=c++17 -DCD_LIBRARY bench_cd/harness/cd_verify.cpp -o /tmp/cd_verify2 && python3 bench_cd/scripts/run_verify.py'
wsl bash -c 'g++ -O2 -std=c++17 -DCD_LIBRARY bench_cd/harness/cd_iso_harness.cpp -o /tmp/cd_iso2 && python3 bench_cd/scripts/test_final.py'
wsl bash -c 'g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all bench_cd/harness/cd_library_test.cpp -o /tmp/cd_library_test && /tmp/cd_library_test'
wsl bash -c 'ulimit -s unlimited; g++ -O3 -funroll-loops -std=c++17 -DCD_LIBRARY bench_cd/harness/bench_pure.cpp -o /tmp/bench_pure && python3 bench_cd/scripts/bench_max.py'
```

Pasaron 50 arboles aleatorios de build, 11 tamanos de frontera RMQ, 50 casos
aleatorios de operaciones y casos dirigidos. El test adicional comprueba
reinicio con diferentes n, dos instancias independientes y updates repetidos;
tambien paso con UBSan.

Bench de la version de lib, 2026-09-07, WSL2 / i9-12900H / g++ 9.4.0:
una ejecucion por caso, `-O3 -funroll-loops`, pila ilimitada. Carga existente
40% activate / 20% deactivate / 40% query, semilla 7. OPS incluye parseo de
operaciones, como en `bench_max.py`. El header no fuerza flags de compilacion.

| Arbol | n / q | Build ms | Ops ms | RSS KiB | Checksum |
| --- | --- | ---: | ---: | ---: | ---: |
| Random | 200000 / 200000 | 313.874 | 490.645 | 94016 | 2855824 |
| Balanceado | 200000 / 200000 | 99.510 | 754.180 | 125440 | 2609860 |
| Estrella | 200000 / 200000 | 38.144 | 132.391 | 62652 | 159698 |
| Cadena | 100000 / 100000 | 61.782 | 297.138 | 81952 | 2989839658 |

Checksums iguales a los registrados antes de la extraccion. Esto valida la
migracion; no demuestra una aceleracion estadistica. El estudio adversarial
del mismo algoritmo esta en [EDGE_CASES.md](../Lab/bench_cd/EDGE_CASES.md): 172
combinaciones, 504 ejecuciones, hasta n=q=200000. Las actualizaciones dispersas
en cadena alcanzaron 1.28 s de mediana con pila ilimitada, por lo que no hay
garantia general de 1 segundo. Esos numeros son del CD, no del ST de diametros
que utiliza ahora la solucion del problema.

## Optimizaciones posibles, no aplicadas

La base ya elimina hashing y LCA repetidos en consultas. Mantendria esta
version legible como referencia. Si un problema exige mas velocidad:

1. Cortar `ST::modify` cuando el maximo recalculado de un padre no cambia.
   Ningun ancestro superior puede cambiar entonces. Es una modificacion corta
   que mantiene la logica, pero hay que medir su beneficio en cada carga.
2. Para acelerar build, usar un solo preorder compartido al generar bloques de
   distancias, evitando los vectores temporales por hijo de `run_bfs`. Mantiene
   O(n log n); puede reducir copias/asignaciones. Requiere validar los rangos.
3. Si abundan updates redundantes, guardar un booleano activo y omitirlos.
   No ayuda en los benchmarks toggle/sweep donde cada update cambia estado.

No se cambiaron los tipos ni el algoritmo del ST. No propondria OA: ya no hay
mapas que reemplazar. Primero medir una variante contra esta referencia antes
de incorporar mas cambios. La recursion restante se usa con la pila ampliada
acordada; no se incluyo un cambio de recorridos en esta extraccion.
