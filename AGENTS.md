# Competiciones en WSL

- Usa GNU Make desde la raíz o Work. Consulta `make help` y `make benches` antes de crear scripts. El programa activo se elige con `P=nombre`. No presupongas que la entrada in o el brute de la ronda anterior sirven para el problema actual.
- Ejecuta `make build P=ac` para compilar. `make ac IN=caso.in FMT=0` compila y corre sin reformatear. También se admiten cf, main y otros nombres de Work.
- Para insertar fragmentos usa `make tk lazy dsu P=cf`. Comprueba `make deps ntt` y reutiliza las cabeceras de Templates. Si editas la biblioteca ejecuta `make sync` y `make check`.
- Para medir usa `make bench P=cf IN=caso.in REPEAT=3` o `make bench P=cf GEN=generador.py ARGS='100 42'`. Usa `make stress P=cf GEN=gen.cpp REF=brute N=100 SEED=1` cuando ambas soluciones y el generador correspondan al mismo problema. No superes 45 segundos por ejecución. Guarda y comunica la ruta del resultado en /tmp, los parámetros y el primer caso que falle.
- Si falta un generador reutilizable, usa el nombre bench_<problema>_gen.py y documenta los argumentos. Los de biblioteca viven en Lab/bench. Los de una ronda pueden ejecutarse directamente por ruta.
- Mantén las soluciones aceptadas y los archivos de trabajo en local. Publica solo índices con enlaces al problema y al envío. No inventes veredictos. El objetivo `make sync` regenera índices locales, sin commit ni push.
