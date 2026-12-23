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
| Comparar Winograd con bloques | `make lab CASE=matrix ARGS='512 512 512 998244353 5'` |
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

## Álgebra lineal modular

`make new P=prueba T=mat_all` crea un archivo de prueba con todas las operaciones. Para añadirlas a un archivo existente usa `make mat_all P=prueba`. Los atajos siguientes cargan solo las dependencias de su grupo.

| Comando | Funciones en `mat::` | Condiciones |
|---|---|---|
| `make mat_base` | `identity(n)`, `transpose(a)` | Matrices de enteros de 64 bits |
| `make matrix` | `mul(a,b,mod)`, `power(a,exp,mod)` | Módulo positivo, exponente no negativo |
| `make gauss` | `det(a,p)`, `rank(a,p)`, `inverse(a,p)`, `solve(a,b,p)`, `kernel(a,p)` | El llamador garantiza que p es primo |
| `make det_any` | `det_any(a,mod)`, `inverse_any(a,mod)` | Cualquier módulo positivo, incluso compuesto |
| `make mat2` | `mul_mod2(a,b)`, `rank_mod2(a)`, `det_mod2(a)`, `inverse_mod2(a)` | Cada fila es una cadena de ceros y unos |

Potencia, determinante e inversa requieren una matriz cuadrada. El determinante de la matriz vacía es 1 reducido módulo mod. Las inversas devuelven `optional` vacío si el determinante no es coprimo con el módulo. Las funciones de rango y sistemas suponen un campo.

```cpp
auto inv = mat::inverse_any(a, mod);
if (inv) cout << (*inv)[0][0] << '\n';

auto sol = mat::solve(a, b, 998244353);
if (!sol.ok) cout << -1 << '\n';
// Si sol.ok, sol.x es una solución y sol.basis es una base del núcleo.
```

`make check` contrasta los determinantes pequeños con una expansión por permutaciones y comprueba inversas, potencias, rango y sistemas. `make lab CASE=matrix_algebra ARGS="500 4096"` mide una ejecución por operación con semilla 42. Los argumentos fijan el orden de las matrices enteras y binarias. La prueba construye matrices invertibles y verifica cada inversa mediante un producto.

## Producto modular de matrices

Usa `make matrix` o `make tk mat nt`. Con `Matrix a(n, m), b(m, k)`, escribe los datos en `a[i][j]` y `b[i][j]`. La llamada `auto c = mat::mul(a, b, mod)` devuelve una matriz de n × k con residuos en [0, mod). Acepta entradas con signo y cualquier módulo entre 1 y LLONG_MAX.

Para módulo 2, `mat::mul(a, b, 2)` usa XOR sobre palabras de 64 bits. Si la entrada ya viene en filas binarias, `mat::mul_mod2(a, b)` recibe y devuelve `vector<string>` sin expandir cada bit a un entero de 64 bits. La profundidad se ignora en ambos casos.

Para los demás módulos, el cuarto argumento opcional fija los niveles de Strassen–Winograd. El nivel 0 mide solo los bloques. Por defecto se divide mientras la menor dimensión sea al menos 256. Cada eje se redondea por separado al siguiente múltiplo de 2 elevado al número de niveles. Forzar muchos niveles en matrices pequeñas puede aumentar mucho el trabajo y la memoria.

El benchmark recibe n, m, k, módulo y repeticiones. Usa semilla 42 y comprueba la igualdad con el nivel 0 antes de publicar los tiempos. Ambas variantes usan GCC -O2 con -O3 local en el producto por bloques. La automática selecciona AVX2 en GCC x86-64 si la CPU lo admite. La mediana incluye preparación, multiplicación y recorte.
