# Número cromático mediante inclusión-exclusión y SOS DP

## 1. El problema

Sea un grafo simple no dirigido $G=(V,E)$, con $\vert{}V\vert{}=n$. Queremos calcular su **número cromático**

$$\chi(G)=\min\{k:\text{existe una coloración propia de }G\text{ con }k\text{ colores}\}.$$

Una coloración es propia cuando dos vértices adyacentes reciben colores distintos.

La idea central de este capítulo es reemplazar la búsqueda directa de una coloración por un conteo: para cada entero $k$, calcularemos un número $C_k$ que cuenta ciertas familias de conjuntos independientes y que satisface

$$\boxed{C_k>0\iff \chi(G)\le k.}$$

La inclusión-exclusión permite expresar $C_k$ como una suma sobre los $2^n$ subconjuntos de vértices. Un subset zeta transform (SOS DP) calcula todos los términos necesarios en $O(n2^n)$ operaciones.

Después veremos cómo obtener una coloración óptima utilizando únicamente un algoritmo que calcula el número cromático. Esta segunda parte es una reducción recursiva mediante adición de aristas y contracción de vértices.

---

## 2. Representación mediante máscaras

Numeramos los vértices de $0$ a $n-1$. Una máscara $S$ representa un subconjunto de vértices: el vértice $v$ pertenece a $S$ si el bit $v$ está encendido.

Para cada vértice $v$, guardamos una máscara $adj[v]$ tal que

$$(adj[v]\mathbin{\&}(1\ll u))\ne 0$$

si y solo si $u$ es adyacente a $v$. En particular, $adj[v]$ contiene los vecinos de $v$, pero no a $v$ mismo.

Usaremos las siguientes operaciones:

- `S & (S - 1)` elimina el bit encendido menos significativo de `S`.
- `ctz(S)` devuelve la posición de ese bit, siempre que `S != 0`.
- `ALL ^ S` representa el complemento de `S` dentro del conjunto de todos los vértices, donde `ALL = (1 << n) - 1`.

Un conjunto $S$ es **independiente** si no contiene dos vértices adyacentes.

---

## 3. Contar conjuntos independientes con SOS DP

### 3.1. DP para reconocer conjuntos independientes

Definimos

$$ind[S]= \begin{cases} 1,&\text{si }S\text{ es independiente},\\ 0,&\text{en otro caso}. \end{cases}$$

El caso vacío es independiente:

$$ind[0]=1.$$

Para calcular $ind[S]$, suponemos $S\ne 0$ y elegimos un vértice $v$ que pertenezca a $S$. Por ejemplo, podemos elegir el bit encendido menos significativo. Sea

$$T=S\setminus\{v\}.$$

El conjunto $S$ es independiente exactamente cuando se cumplen las dos condiciones siguientes:

1. $T$ es independiente.
2. $v$ no es adyacente a ningún vértice de $T$.

La segunda condición se comprueba con una operación entre máscaras:

$$adj[v]\mathbin{\&}T=0.$$

Por tanto, la transición es

$$\boxed{ind[S]=ind[T]\land [\,(adj[v]\mathbin{\&}T)=0\,].}$$

Como $T$ se obtiene eliminando un bit de $S$, ya fue calculado si recorremos las máscaras en orden creciente. Cada estado cuesta $O(1)$, así que toda la tabla cuesta $O(2^n)$.

### 3.2. De la propiedad a una función de conteo

Queremos contar los conjuntos independientes **no vacíos** contenidos en cada subconjunto. Para ello definimos

$$f[S]= \begin{cases} 1,&S\ne 0\text{ e }ind[S]=1,\\ 0,&\text{en otro caso}. \end{cases}$$

Es importante asignar $f[0]=0$: más adelante contaremos conjuntos independientes no vacíos, no queremos incluir el conjunto vacío.

Ahora definimos

$$zeta[S]=\sum_{T\subseteq S}f[T].$$

Así, $zeta[S]$ es el número de conjuntos independientes no vacíos contenidos en $S$.

Esta suma sobre submáscaras se calcula con el **subset zeta transform**, también conocido como SOS DP:

```cpp
size_t M = size_t(1) << n;
for (int b = 0; b < n; ++b)
    for (size_t S = 0; S < M; ++S)
        if (S >> b & 1)
            zeta[S] += zeta[S ^ (size_t(1) << b)];
```

Inicialmente, `zeta[S] = f[S]`. Después de procesar el bit `b`, cada estado ya incorpora las contribuciones de los subconjuntos que pueden diferir en los bits procesados. Al terminar los $n$ bits, incorpora todos los submáscaras $T\subseteq S$. Por eso el resultado es exactamente

$$zeta[S]=\sum_{T\subseteq S}f[T].$$

Hay $n$ iteraciones exteriores y $2^n$ máscaras por iteración. El coste es $O(n2^n)$.

### 3.3. Los valores que usará inclusión-exclusión

Para un conjunto $X\subseteq V$, sea

$$a(X)=\#\{I\subseteq V:\ I\ne\emptyset,\ I\text{ es independiente y }I\cap X=\emptyset\}.$$

En palabras, $a(X)$ cuenta los conjuntos independientes no vacíos que no contienen ningún vértice de $X$.

La condición $I\cap X=\emptyset$ equivale a $I\subseteq V\setminus X$. Por tanto,

$$\begin{aligned} a(X) &=\#\{I\ne\emptyset:I\subseteq V\setminus X,\ I\text{ independiente}\}\\ &=zeta[V\setminus X]. \end{aligned}$$

Usando máscaras:

$$\boxed{a[X]=zeta[ALL\mathbin{\oplus}X].}$$

El complemento se calcula dentro de los $n$ bits del grafo. Con esto, todos los valores $a[X]$ quedan disponibles en $O(2^n)$ tiempo adicional.

**Hasta aquí:** calcular todos los valores $a[X]$ requiere $O(n2^n)$ operaciones y $O(2^n)$ memoria.

---

## 4. Inclusión-exclusión: decidir si $k$ colores son suficientes

### 4.1. El conteo que nos interesa

Fijemos un entero $k\ge 1$. Consideremos todas las tuplas ordenadas

$$(I_1,I_2,\ldots,I_k)$$

donde cada $I_j$ es un conjunto independiente no vacío.

La tupla **cubre** el grafo si

$$I_1\cup I_2\cup\cdots\cup I_k=V.$$

Los conjuntos pueden solaparse. No estamos contando coloraciones directamente; estamos contando tuplas de conjuntos independientes cuya unión contiene todos los vértices.

Sea $C_k$ el número de estas tuplas que cubren $V$. Vamos a expresar $C_k$ mediante inclusión-exclusión.

### 4.2. Aplicar inclusión-exclusión

Para cada conjunto $X\subseteq V$, contamos las tuplas cuyos conjuntos evitan todos los vértices de $X$. Cada uno de los $k$ conjuntos puede elegirse de $a(X)$ maneras, independientemente de los demás. Por tanto, el número de tuplas que evitan $X$ es

$$a(X)^k.$$

Inclusión-exclusión sobre los vértices que podrían quedar sin cubrir da

$$\boxed{ C_k=\sum_{X\subseteq V}(-1)^{\vert{}X\vert{}}a(X)^k. } \tag{1}$$

Veamos por qué esta suma cuenta exactamente las tuplas que cubren todo el grafo. Fijemos una tupla cualquiera y sea

$$U=I_1\cup I_2\cup\cdots\cup I_k$$

su unión. Esta tupla aparece en el término correspondiente a $X$ si y solo si todos sus conjuntos evitan $X$, es decir, si y solo si $X\subseteq V\setminus U$.

En consecuencia, la contribución total de esta tupla a la suma (1) es

$$\begin{aligned} \sum_{X\subseteq V\setminus U}(-1)^{\vert{}X\vert{}} &=(1-1)^{\vert{}V\setminus U\vert{}}\\ &= \begin{cases} 1,&U=V,\\ 0,&U\ne V. \end{cases} \end{aligned}$$

Toda tupla que no cubre el grafo se cancela; toda tupla que sí lo cubre contribuye exactamente una unidad. Así, la suma es precisamente $C_k$.

En particular,

$$C_k\ge 0$$

siempre: aunque la expresión tenga términos negativos, su resultado es un número entero que cuenta objetos.

### 4.3. Relación con el número cromático

La propiedad fundamental es

$$\boxed{C_k>0\iff \chi(G)\le k.} \tag{2}$$

Demostremos las dos direcciones.

**Si $\chi(G)\le k$, entonces $C_k>0$.**

Tomemos una coloración propia con $r\le k$ colores. Los vértices de cada color forman un conjunto independiente no vacío. Obtenemos así $r$ conjuntos independientes cuya unión es $V$. Si $r<k$, podemos repetir cualquiera de esos conjuntos hasta tener una tupla de exactamente $k$ conjuntos. Por tanto, existe al menos una tupla que cubre $V$, y $C_k>0$.

**Si $C_k>0$, entonces $\chi(G)\le k$.**

Como $C_k$ cuenta tuplas que cubren $V$, existe una tupla

$$(I_1,I_2,\ldots,I_k)$$

cuya unión es $V$. Para cada vértice $v$, asignamos el menor índice de un conjunto que lo contiene:

$$color(v)=\min\{j:v\in I_j\}.$$

Esta asignación es una coloración propia. En efecto, si dos vértices adyacentes recibieran el mismo color $j$, ambos pertenecerían a $I_j$, contradiciendo que $I_j$ es independiente. Se usan como máximo $k$ colores, así que $\chi(G)\le k$.

Esto demuestra (2). Como consecuencia, $C_k=0$ para $k<\chi(G)$, y $C_k>0$ para $k\ge\chi(G)$.

---

## 5. Calcular el número cromático

La equivalencia (2) proporciona un algoritmo inmediato: evaluar $C_k$ para $k=1,2,\ldots,n$ y devolver el primer $k$ para el que el resultado sea positivo. Sabemos que $\chi(G)\le n$, porque siempre podemos asignar un color distinto a cada vértice.

La fórmula es

$$C_k=\sum_{X\subseteq V}(-1)^{\vert{}X\vert{}}a(X)^k.$$

No necesitamos recalcular cada potencia desde cero. Guardamos

$$power[X]=a(X)^k.$$

Inicialmente, para $k=0$, ponemos `power[X] = 1`. Al pasar de $k-1$ a $k$, actualizamos

$$\boxed{power[X]\leftarrow power[X]\cdot a(X).}$$

Después calculamos la suma alternada de todos los valores `power[X]`. El primer $k$ cuyo resultado sea positivo es el número cromático.

El procedimiento completo es:

```text
calcular a[X] para todo X mediante SOS
power[X] = 1 para todo X

para k = 1, 2, ..., n:
    C = 0
    para cada X:
        power[X] *= a[X]
        si |X| es par: C += power[X]
        si |X| es impar: C -= power[X]
    si C > 0:
        devolver k
```

La reutilización de las potencias evita hacer una exponenciación independiente para cada par $(X,k)$.

### 5.1. Complejidad

- Calcular `ind[S]`: $O(2^n)$.
- Construir la tabla SOS: $O(n2^n)$.
- Construir `a[X]`: $O(2^n)$.
- Evaluar todos los valores $C_1,\ldots,C_n$: $O(n2^n)$ multiplicaciones y sumas de enteros.

Por tanto, en el modelo que cuenta operaciones aritméticas sobre enteros como una operación,

$$\boxed{O(n2^n)\text{ operaciones aritméticas y }O(2^n)\text{ entradas de tabla}.}$$

La tabla `power` contiene enteros grandes: aunque hay $O(2^n)$ entradas, su memoria medida en bits puede llegar a $O(n^2 2^n)$, porque cada entrada puede tener $O(n^2)$ bits.

**Precisión sobre los enteros.** No se puede calcular el signo de $C_k$ de forma determinista usando solamente un módulo: un entero positivo puede ser congruente con cero módulo un primo. La implementación exacta debe conservar los enteros completos. Como $a(X)\le 2^n-1$ y $k\le n$, las potencias tienen $O(n^2)$ bits. Por ello, el límite $O(n2^n)$ anterior cuenta operaciones aritméticas de alto nivel; al medir tiempo bit a bit hay que incluir el coste de las operaciones con enteros grandes.

---

## 6. Reconstruir una coloración óptima

El algoritmo anterior calcula $\chi(G)$, pero no guarda una coloración. Para reconstruirla usaremos el algoritmo como un **oráculo**: podremos pedir el número cromático de grafos modificados y utilizar las respuestas para reducir el problema.

La reconstrucción se basa en dos operaciones:

1. Añadir aristas incidentes a un vértice.
2. Identificar dos vértices que necesariamente pueden recibir el mismo color en alguna coloración óptima.

Durante el proceso, cada vértice del grafo actual representa un grupo de vértices originales. Cuando dos vértices se identifican, unimos sus grupos. Cuando eliminamos un vértice, asignamos el mismo color a todos los vértices originales de su grupo.

### 6.1. Añadir aristas a un vértice

Supongamos que el grafo actual es $H$ y conocemos

$$K=\chi(H).$$

Elegimos un vértice $v$ y enumeramos sus no-vecinos:

$$u_1,u_2,\ldots,u_q.$$

Construimos los grafos

$$H_0=H,$$

$$H_i=H_{i-1}+(v,u_i),\qquad 1\le i\le q.$$

Es decir, en cada paso añadimos una arista entre $v$ y el siguiente vértice que originalmente no era su vecino.

La secuencia cumple

$$K=\chi(H_0)\le\chi(H_1)\le\cdots\le\chi(H_q).$$

Agregar aristas no puede disminuir el número cromático. Además, agregar una sola arista puede aumentarlo como máximo en uno: si sus extremos tenían el mismo color, basta asignar un color nuevo a uno de ellos; si tenían colores distintos, la coloración anterior sigue siendo válida.

Por tanto,

$$\chi(H_i)-\chi(H_{i-1})\in\{0,1\}.$$

Al terminar, $v$ es adyacente a todos los demás vértices de $H_q$. Un vértice adyacente a todos los demás debe usar un color exclusivo, de modo que

$$\chi(H_q)=\chi(H_q-v)+1.$$

Como todas las aristas añadidas son incidentes a $v$, al quitarlo obtenemos exactamente el grafo $H-v$. Así,

$$\chi(H_q)=\chi(H-v)+1\le K+1.$$

Junto con la monotonía anterior, concluimos que

$$\boxed{\chi(H_q)\in\{K,K+1\}.}$$

Esto deja solamente dos casos.

### 6.2. Caso A: el número cromático no aumenta

Supongamos que

$$\chi(H_q)=K.$$

Como $v$ es universal en $H_q$,

$$K=\chi(H_q)=\chi(H_q-v)+1=\chi(H-v)+1.$$

Por tanto,

$$\boxed{\chi(H-v)=K-1.}$$

Esto proporciona una coloración óptima de $H$ en la que $v$ tiene un color exclusivo: coloreamos $H-v$ con $K-1$ colores y asignamos el color $K$ a $v$.

La acción es entonces:

1. Asignar el color $K$ a todos los vértices originales representados por $v$.
2. Eliminar $v$ del grafo actual.
3. Actualizar $K\leftarrow K-1$.

El problema restante tiene exactamente $K-1$ colores y un vértice menos.

### 6.3. Caso B: el número cromático aumenta

Supongamos ahora que

$$\chi(H_q)=K+1.$$

Como el número cromático aumenta como máximo en uno por cada arista añadida, existe un primer índice $i$ para el cual

$$\chi(H_{i-1})=K, \qquad \chi(H_i)=K+1.$$

Podemos encontrar ese índice mediante búsqueda binaria, porque $\chi(H_j)$ es monótono en $j$.

La única diferencia entre $H_{i-1}$ y $H_i$ es la arista $(v,u_i)$. Afirmamos que existe una coloración óptima de $H_{i-1}$ donde $v$ y $u_i$ tienen el mismo color.

Supongamos lo contrario. Entonces, en toda coloración óptima de $H_{i-1}$, los vértices $v$ y $u_i$ tendrían colores distintos. En ese caso, cualquiera de esas coloraciones seguiría siendo válida después de añadir la arista $(v,u_i)$. Esto daría

$$\chi(H_i)\le K,$$

contradiciendo $\chi(H_i)=K+1$. Por tanto, sí existe una coloración óptima de $H_{i-1}$ donde ambos vértices tienen el mismo color.

**Identificación de los dos vértices.** Identificamos $v$ y $u_i$ en $H_{i-1}$, formando un único supervértice cuya vecindad es la unión de las vecindades de ambos. Esta operación obliga a que los dos vértices originales reciban el mismo color.

La identificación conserva el número cromático:

$$\boxed{\chi(H_{i-1}/(v=u_i))=K.}$$

La igualdad se justifica en ambas direcciones:

- La coloración óptima de $H_{i-1}$ que acabamos de demostrar que existe asigna el mismo color a $v$ y $u_i$. Por tanto, se convierte en una coloración del grafo identificado con $K$ colores. Luego, el nuevo número cromático es como máximo $K$.
- Identificar dos vértices impone la condición adicional de que tengan el mismo color; no elimina ninguna restricción de coloración del grafo original. Por tanto, el nuevo número cromático no puede ser menor que $\chi(H)=K$.

Las dos desigualdades dan la igualdad.

**Importante sobre qué grafo se identifica.** La identificación se hace en $H_{i-1}$, es decir, después de añadir las primeras $i-1$ aristas, pero **antes** de añadir $(v,u_i)$. En ese grafo, $v$ y $u_i$ todavía no son adyacentes, por lo que pueden compartir un color. Añadir primero esa arista y luego identificar sus extremos sería incompatible con una coloración propia.

Después de identificar los vértices, el número cromático sigue siendo $K$, pero el grafo tiene un vértice menos. Continuamos con el mismo procedimiento.

### 6.4. Por qué termina y por qué reconstruye una coloración

En ambos casos el número de vértices del grafo actual disminuye exactamente en uno:

- En el caso A, eliminamos $v$ y asignamos su grupo al color $K$.
- En el caso B, identificamos $v$ y $u_i$, uniendo sus grupos, pero todavía no asignamos ningún color.

El número cromático actual siempre se conoce y se conserva correctamente:

- En el caso A disminuye de $K$ a $K-1$, tal como debe hacerlo al eliminar el vértice universal del grafo aumentado.
- En el caso B permanece igual a $K$, por la demostración de la identificación.

Cuando ya no quedan vértices, todos los grupos originales han recibido un color. Las identificaciones garantizan que los vértices de cada grupo pueden compartir color, y las eliminaciones garantizan que los colores asignados a grupos distintos no generan conflictos. Por tanto, obtenemos una coloración propia con exactamente el número cromático inicial de colores.

### 6.5. Complejidad de la reconstrucción

Sea $T(m)$ el coste de calcular el número cromático de un grafo con $m$ vértices. En cada iteración:

- calculamos una vez el número cromático después de añadir todas las aristas incidentes a $v$;
- si estamos en el caso B, hacemos una búsqueda binaria sobre los prefijos de la lista de no-vecinos, usando $O(\log m)$ consultas adicionales.

Por tanto, cada iteración necesita $O(\log m)$ consultas al algoritmo de número cromático. Como cada iteración reduce el número de vértices en uno, el coste total es

$$O\left(\log n\sum_{m=1}^{n}T(m)\right).$$

Para el algoritmo anterior,

$$T(m)=O(m2^m).$$

Además,

$$\sum_{m=1}^{n}m2^m=O(n2^n).$$

En consecuencia, la reconstrucción cuesta

$$\boxed{O(n2^n\log n)}$$

operaciones aritméticas de alto nivel, usando el algoritmo de número cromático como oráculo. El cálculo inicial del número cromático queda absorbido en esta cota.

---

## 7. Implementación C++17

La siguiente implementación contiene ambas partes:

- `chromatic(adj)` calcula el número cromático mediante DP de independencia, SOS e inclusión-exclusión.
- `coloring(g)` reconstruye una coloración óptima mediante adición de aristas, búsqueda binaria e identificación de vértices.

Se usan `boost::multiprecision::cpp_int` para evaluar exactamente la suma de inclusión-exclusión. Los identificadores de vértices son de $0$ a $n-1$, y cada vértice actual mantiene la lista `bag` de vértices originales que representa.

```cpp
#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using ull = unsigned long long;

// adj[v]: máscara de los vecinos de v.
int chromatic(const vector<ull>& adj) {
    int n = (int)adj.size();
    if (!n) return 0;

    size_t M = size_t(1) << n;
    vector<char> independent(M);
    vector<ull> zeta(M);
    independent[0] = 1;

    // independent[S]: ¿S es independiente?
    // f[S] = 1 para los conjuntos independientes no vacíos.
    for (size_t S = 1; S < M; ++S) {
        int v = __builtin_ctzll((ull)S);
        size_t T = S & (S - 1);
        independent[S] = independent[T] && !(adj[v] & (ull)T);
        zeta[S] = independent[S];
    }

    // zeta[S] = cantidad de conjuntos independientes no vacíos
    // contenidos en S.
    for (int b = 0; b < n; ++b)
        for (size_t S = 0; S < M; ++S)
            if (S >> b & 1)
                zeta[S] += zeta[S ^ (size_t(1) << b)];

    size_t ALL = M - 1;
    vector<ull> a(M);
    for (size_t X = 0; X < M; ++X)
        a[X] = zeta[ALL ^ X];

    // power[X] = a[X]^k. Se reutiliza al incrementar k.
    vector<cpp_int> power(M, 1);
    for (int k = 1; k <= n; ++k) {
        cpp_int count = 0;
        for (size_t X = 0; X < M; ++X) {
            power[X] *= a[X];
            if (__builtin_parityll((ull)X)) count -= power[X];
            else                            count += power[X];
        }
        if (count > 0) return k;
    }
    return n;
}

struct Graph {
    int n;
    vector<ull> adj;
    vector<vector<int>> bag; // vértices originales representados
};

Graph remove_vertex(const Graph& g, int v) {
    Graph h;
    h.n = g.n - 1;
    h.adj.assign(h.n, 0);
    h.bag.resize(h.n);

    vector<int> id(g.n, -1);
    for (int x = 0, z = 0; x < g.n; ++x)
        if (x != v) id[x] = z++;

    for (int x = 0; x < g.n; ++x) if (x != v)
        h.bag[id[x]] = g.bag[x];

    for (int x = 0; x < g.n; ++x) if (x != v)
        for (int y = x + 1; y < g.n; ++y)
            if (y != v && (g.adj[x] >> y & 1)) {
                int a = id[x], b = id[y];
                h.adj[a] |= 1ULL << b;
                h.adj[b] |= 1ULL << a;
            }
    return h;
}

// Añade las primeras 'prefix' aristas (v,cand[j]) y luego
// identifica v con u. Aquí u = cand[prefix], que aún no es adyacente a v.
Graph identify(const Graph& g, int v, int u,
               const vector<int>& cand, int prefix) {
    vector<ull> a = g.adj;
    for (int j = 0; j < prefix; ++j) {
        int x = cand[j];
        a[v] |= 1ULL << x;
        a[x] |= 1ULL << v;
    }

    vector<int> id(g.n, -1);
    int nn = 0;
    for (int x = 0; x < g.n; ++x)
        if (x != u) id[x] = nn++;
    id[u] = id[v];

    Graph h;
    h.n = nn;
    h.adj.assign(nn, 0);
    h.bag.resize(nn);

    for (int x = 0; x < g.n; ++x) if (x != u)
        h.bag[id[x]] = g.bag[x];
    h.bag[id[v]].insert(h.bag[id[v]].end(),
                        g.bag[u].begin(), g.bag[u].end());

    // Cada arista del grafo anterior se conserva entre los grupos
    // correspondientes; las aristas internas al grupo se descartan.
    for (int x = 0; x < g.n; ++x)
        for (int y = x + 1; y < g.n; ++y)
            if (a[x] >> y & 1) {
                int p = id[x], q = id[y];
                if (p != q) {
                    h.adj[p] |= 1ULL << q;
                    h.adj[q] |= 1ULL << p;
                }
            }
    return h;
}

// Precondición: cada vértice inicial i tiene bag[i] = {i}.
vector<int> coloring(Graph g) {
    int original_n = 0;
    for (const auto& b : g.bag)
        for (int x : b) original_n = max(original_n, x + 1);

    vector<int> answer(original_n, -1);
    int K = chromatic(g.adj);

    while (g.n) {
        int v = 0;
        vector<int> cand;
        for (int u = 0; u < g.n; ++u)
            if (u != v && !(g.adj[v] >> u & 1))
                cand.push_back(u);

        // H_q: v se vuelve adyacente a todos los demás vértices.
        vector<ull> all = g.adj;
        for (int u : cand) {
            all[v] |= 1ULL << u;
            all[u] |= 1ULL << v;
        }

        if (chromatic(all) == K) {
            // Caso A: v recibe un color exclusivo.
            for (int x : g.bag[v]) answer[x] = K;
            g = remove_vertex(g, v);
            --K;
        } else {
            // Caso B: buscar el primer prefijo que aumenta chi.
            int lo = 0, hi = (int)cand.size(); // chi(H_lo)=K, chi(H_hi)=K+1
            while (hi - lo > 1) {
                int mid = (lo + hi) / 2;
                vector<ull> cur = g.adj;
                for (int j = 0; j < mid; ++j) {
                    int u = cand[j];
                    cur[v] |= 1ULL << u;
                    cur[u] |= 1ULL << v;
                }
                if (chromatic(cur) == K) lo = mid;
                else                    hi = mid;
            }

            // Identificar en H_{hi-1}, antes de añadir (v,cand[hi-1]).
            g = identify(g, v, cand[hi - 1], cand, hi - 1);
        }
    }
    return answer;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int n, m;
    cin >> n >> m;
    Graph g;
    g.n = n;
    g.adj.assign(n, 0);
    g.bag.resize(n);
    for (int v = 0; v < n; ++v) g.bag[v] = {v};

    while (m--) {
        int u, v;
        cin >> u >> v;
        --u; --v; // entrada con vértices 1-based
        g.adj[u] |= 1ULL << v;
        g.adj[v] |= 1ULL << u;
    }

    vector<int> color = coloring(g);
    int chi = n ? *max_element(color.begin(), color.end()) : 0;
    cout << chi << '\n';
    for (int v = 0; v < n; ++v)
        cout << color[v] << (v + 1 == n ? '\n' : ' ');
}
```

### 7.1. Consideraciones de la implementación

- Se usa `cpp_int` porque la suma de inclusión-exclusión debe evaluarse exactamente, incluido su signo.
- `adj` y las máscaras usan `unsigned long long`; por tanto, esta versión requiere menos de 64 vértices. En la práctica, el límite real será mucho menor por el arreglo de $2^n$ estados.
- `bag[v]` guarda los vértices originales representados por el vértice actual `v`. Al identificar dos vértices, se concatenan sus grupos.
- La función `identify` incorpora las primeras `hi-1` aristas añadidas y después identifica los extremos de la primera arista que habría aumentado el número cromático. Es esencial no incorporar esa última arista.
- Los colores se asignan desde $K$ hacia $1$. Por eso la salida usa etiquetas de color entre $1$ y $\chi(G)$.

La implementación se compiló con C++17 y se contrastó en grafos aleatorios de hasta 8 vértices: el número cromático se comparó con una búsqueda exhaustiva de coloraciones, y la reconstrucción se verificó comprobando todas las aristas y el número de colores utilizado.

---

## 8. Resumen

El cálculo del número cromático se apoya en tres pasos:

1. **DP de independencia:** reconocer en $O(2^n)$ si cada subconjunto es independiente.
2. **SOS DP:** contar, para cada máscara, cuántos conjuntos independientes no vacíos contiene. De aquí obtenemos todos los valores $a(X)$.
3. **Inclusión-exclusión:** evaluar

   $$
   C_k=\sum_{X\subseteq V}(-1)^{|X|}a(X)^k
   $$

   y encontrar el primer $k$ para el que $C_k>0$.

Esto da $O(n2^n)$ operaciones aritméticas de alto nivel y $O(2^n)$ entradas de tabla, cuyos enteros ocupan memoria adicional proporcional a su longitud en bits.

La reconstrucción transforma el problema en una secuencia de grafos con el mismo número cromático. Si añadir todas las aristas desde un vértice no aumenta $\chi$, ese vértice obtiene un color exclusivo. Si sí aumenta, la primera arista responsable identifica dos vértices que pueden compartir color en una solución óptima. El proceso reduce el número de vértices en cada iteración y reconstruye una coloración óptima en $O(n2^n\log n)$ consultas aritméticas de alto nivel.

---

## Referencias

1. Andreas Björklund y Thore Husfeldt, **“Inclusion–Exclusion Based Algorithms for Graph Colouring”**, ECCC Report TR06-044, 2006. En particular, la fórmula de inclusión-exclusión de la introducción y la reconstrucción de la Sección 2.5. [Página del artículo y PDF](https://eccc.weizmann.ac.il/eccc-reports/2006/TR06-044/index.html).
2. Andreas Björklund, Thore Husfeldt y Mikko Koivisto, **“Set Partitioning via Inclusion–Exclusion”**, *SIAM Journal on Computing*, 39(2), 546–563, 2009. En particular, el uso del zeta transform para contar coberturas y la aplicación al número cromático de la Sección 4.1. [DOI: 10.1137/070683933](https://doi.org/10.1137/070683933).