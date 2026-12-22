# Laboratorio

Ejecuta desde la raíz del repositorio en WSL, con Node.js 22 y GCC C++17.

## Flujo con Make

| Objetivo | Comando |
|---|---|
| Descubrir scripts existentes | `make benches` |
| Repetir una entrada | `make bench P=cf IN=in REPEAT=5` |
| Medir con generador | `make bench P=cf GEN=binomial_prefix ARGS='100000 100000 random'` |
| Comparar contra una solución lenta | `make bench P=cf IN=caso.in REF=brute` |
| Buscar un contraejemplo | `make stress P=cf GEN=gen.cpp REF=brute N=100 SEED=42` |
| Ejecutar un benchmark de biblioteca | `make lab CASE=number_theory ARGS=100000` |
| Verificar la biblioteca | `make check` |

Elige un generador que corresponda al problema actual. GEN admite una ruta a un programa, un .py, un .sh o un .cpp. En stress se añade la semilla como último argumento, o se sustituye `{seed}` en ARGS. El generador debe escribir el caso por stdout. REF es otra fuente C++ con la misma entrada. Se compara la salida byte por byte.

Cada invocación de bench o stress imprime su carpeta en /tmp. Conserva el caso, las salidas, el comando del generador y run.json. En el primer fallo se detiene y deja allí el contraejemplo. Para repetirlo, usa `make bench P=cf IN=/tmp/.../case.in REF=brute`. La medición excluye compilación y generación. El límite es 45 s por proceso y por script de biblioteca.

```bash
bash Lab/check.sh
bash Lab/bench/bench_number_theory.sh 100000
python3 Lab/bench/bench_binomial_prefix_gen.py 100000 100000 random > /tmp/prefix.in
```

- **check.sh** genera un programa independiente por plantilla, comprueba sintaxis C++17 y ejecuta pruebas de aritmética, FFT y flujo. Imprime la ruta de los registros en /tmp.
- **bench** contiene generadores y comparaciones reutilizables. Usa un límite de 45 segundos por ejecución. Los tests contra Library Checker necesitan una copia en `../LC/library-checker-problems` respecto a la raíz del repo.
- **scripts/stress** reúne las pruebas diferenciales. El generador de b-flow produce Work/bflow.cpp y protege los archivos existentes.
- **archive**, **legacy** y **local** son material local excluido de Git. Los scripts históricos pueden depender de rutas o versiones antiguas. No son el punto de entrada para los benchmarks actuales.
