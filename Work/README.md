# Mesa de concurso

Guarda antes de reiniciar. `make reset` restaura la cabecera en main.cpp y respalda el contenido en `.backups/`. Para empezar cf.cpp con lazy usa `make reset P=cf T=lazy`. Para añadir lazy al archivo actual usa `make lazy P=cf`.

Usa main.cpp o cf.cpp para problemas sueltos y a.cpp a f.cpp para rondas. En una copia nueva del repositorio puedes generarlos con `./tk new main.cpp` desde la raíz. Los archivos de trabajo y las entradas son locales y están excluidos de Git.

Guarda el archivo antes de insertar fragmentos. Si está vacío, tk coloca primero la cabecera de tools/base.cpp. Si ya tiene código, inserta después de handler, o antes de main si no hay handler. El comando conserva los bloques ya insertados, incluso si los personalizaste. Para quitar un bloque, retira también sus dos marcas y comprueba sus dependencias con `./tk deps`.

En WSL puedes usar `make main` desde esta carpeta con la entrada en `in`. Después del veredicto guarda el envío aceptado con `./tk ac` desde la raíz del repo.
