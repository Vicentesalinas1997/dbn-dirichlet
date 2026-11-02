# Guía de reproducción numérica

Esta carpeta es la puerta de entrada para revisar los cálculos numéricos de
las secciones 6 y 7 del artículo. Resume qué hace cada pieza, qué significa
cada nivel de evidencia y cómo avanzar desde los dos ejemplos integrados
hasta la tabla de conductores `m <= 400`.

## Alcance actual

El [plan concreto de cierre hasta 400](guide/closure-m400.md), actualizado
el 2 de noviembre, distingue 242 bases D=1 y 14 variantes de parámetros:
256 grupos en total, con 26 ya reevaluados en el piloto y 230 pendientes.
Las 13 mejoras adicionales sobre la franja no equivalen a 13 variantes:
`d=-111` añade una decimocuarta que mejora una cota ya inferior a `9/32`.
El [inventario actual](manifests/m400_inventory_20261102/summary.json)
es aritmética exacta y presencia de archivos, no una nueva corrida Arb.

El artículo reporta resultados para 242 caracteres reales primitivos, con
484 filas de comparación entre `D = 3/4` y `D = 1`, y 222 conductores. El
índice de casos que respalda esta guía es
[`audit/cases.csv`](../audit/cases.csv). El manifiesto
[`manifests/pilot_m040.csv`](manifests/pilot_m040.csv) extrae sus 52 filas con
`m <= 40`: 26 caracteres, cada uno con las dos filas de `D`. Ocho filas
para `D = 3/4` registran que la búsqueda acotada no retuvo un par. Eso no
significa que el resultado sea imposible ni que una cota numérica haya sido
verificada para esas filas.

Las 52 filas son comparaciones de resultados, no 52 corridas: en el piloto,
18 filas de `D = 3/4` reutilizan la ruta del certificado de `D = 1`; las ocho
restantes quedan cubiertas por la cota de franja bajo su hipótesis global.
El detalle está en [`validation/cap_reuse_m040.md`](validation/cap_reuse_m040.md).

La reproducción de referencia acepta el caso directo `m = 4, d = -4` y la
composición del caso `m = 7, d = -7`. Para ampliar el piloto se añadió
[`scripts/run_m040_numeric_pilot.py`](../scripts/run_m040_numeric_pilot.py):
crea una carpeta nueva por carácter, congela entradas y código, y recalcula
las cotas intervalares con los verificadores mantenidos. Reutiliza las mallas
PARI/GP como datos de subdivisión; no vuelve a generar esas mallas ni afirma
reproducir el programa histórico que las produjo. El piloto `m <= 40` ya
terminó: las 24 filas aparte de `m = 4,7` pasaron; los detalles y límites
están en [`validation/pilot_m040_progress_20261028.md`](validation/pilot_m040_progress_20261028.md).
La procedencia de los productores históricos sigue sin estar enlazada para 44
filas del índice. Esta tarea de trazabilidad es distinta de la reevaluación
intervalar fresca y no indica que los resultados históricos sean incorrectos.

## Lectura recomendada

1. [`guide/validation-levels.md`](guide/validation-levels.md): distingue
   búsqueda, mallas, verificación intervalar y resultados guardados.
2. [`guide/code-map.md`](guide/code-map.md): ubica los programas y módulos,
   sus lenguajes y sus responsabilidades.
3. [`guide/reproduction-plan.md`](guide/reproduction-plan.md): define las
   etapas del piloto y de la reproducción de la tabla completa.
4. [`manifests/README.md`](manifests/README.md): explica de dónde vienen los
   CSV y cómo deben interpretarse.
5. [`manifests/pilot_m040_provenance.csv`](manifests/pilot_m040_provenance.csv):
   lista las rutas locales preservadas y la procedencia histórica aún no
   enlazada para algunos productores.
6. [`manifests/cap_plan_m040.csv`](manifests/cap_plan_m040.csv): concentra una
   fila base por carácter y la ruta prevista para el cap `D = 3/4`.
7. [`validation/baseline_replays_20261028.md`](validation/baseline_replays_20261028.md):
   registra las dos reejecuciones de referencia que ya se hicieron.
8. [`validation/cap_reuse_m040.md`](validation/cap_reuse_m040.md): muestra
   por qué las filas de los dos caps no equivalen a dos corridas por carácter.
9. [`validation/pilot_m040_progress_20261028.md`](validation/pilot_m040_progress_20261028.md):
   resume la reevaluación intervalar fresca y sus límites.

Para comprobar los artefactos guardados sin repetir los cálculos, ejecuta desde
la raíz del repositorio:

```sh
.venv/bin/python scripts/check_m040_numeric_pilot.py
```

El control coteja estados, parámetros exactos, huellas y los 78 pares de
intervalos Arb. Es una auditoría de los registros; no vuelve a evaluar las
funciones ni sustituye la verificación intervalar de cada corrida.

## Principio de organización

Los scripts, módulos, ejecuciones y auditorías conservan sus ubicaciones
actuales. Esta guía los enlaza sin duplicar ni borrar el archivo histórico.
Las nuevas ejecuciones deben guardarse en una carpeta nueva de `runs/`, con
entradas y fuentes congeladas. La publicación de un paquete curado en GitHub
será una etapa posterior, después de resolver la trazabilidad y revisar qué
archivos son necesarios para que otra persona reproduzca los resultados.

Por ahora, esta carpeta es un índice de revisión, no un paquete autónomo: el
código y la evidencia que enlaza todavía viven en las carpetas actuales del
repositorio. La etapa 4 del plan define cómo preparar la versión autocontenida.
