# Guía de reproducción numérica

Esta carpeta es la puerta de entrada para revisar los cálculos numéricos de
las secciones 6 y 7 del artículo. Resume qué hace cada pieza, qué significa
cada nivel de evidencia y cómo avanzar desde los dos ejemplos integrados
hasta la tabla de conductores `m <= 400`.

## Alcance actual

El [plan concreto de cierre hasta 400](guide/closure-m400.md) distingue 242
bases D=1 y 14 variantes de parámetros: 256 grupos en total. Tras completar
el rango 41--100, hay 68 reevaluaciones intervalares frescas (65 bases y 3
variantes) y 188 grupos pendientes. El [informe del lote 41--100](validation/m400_batch_41_100_20261102.md)
y el [estado de campaña](validation/m400_campaign_status_20261102_after_41_100.json)
registran qué se ejecutó y sus límites. El piloto de ocho casos se resume en
[`validation/pilot_m400_closure_20261102.md`](validation/pilot_m400_closure_20261102.md).
Los resultados por caso, con intervalos, tiempos y hashes de certificados,
están en [`validation/pilot_m400_results_20261102.json`](validation/pilot_m400_results_20261102.json).
El paquete completo de entradas y salidas se conserva localmente y se
preparará para distribución al cerrar la campaña.
Las 13 mejoras adicionales sobre la franja no equivalen a 13 variantes:
`d=-111` añade una decimocuarta que mejora una cota ya inferior a `9/32`.
El [inventario actual](manifests/m400_inventory_20261102/summary.json)
es aritmética exacta y presencia de archivos, no una nueva corrida Arb.
El [worklist inicial](manifests/m400_reproduction_worklist_20261102.csv) y
las cuatro listas originales de pendientes se conservan como la instantánea
anterior al lote. El [worklist actualizado](manifests/m400_reproduction_worklist_20261102_after_41_100.csv)
marca el estado actual por grupo. Las tres listas en
[`manifests/m400_pending_batches_after_41_100_20261102/`](manifests/m400_pending_batches_after_41_100_20261102/)
contienen los 188 grupos restantes. El preflight original de 222 grupos solo
comprobó que las entradas estuvieran presentes; no ejecutó Arb. Se vuelve a
ejecutar el preflight sobre cada lote antes de procesarlo.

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
10. [`validation/pilot_m400_closure_20261102.md`](validation/pilot_m400_closure_20261102.md):
    contiene los ocho casos representativos, tiempos, bloques y alcance.

Para comprobar los artefactos guardados sin repetir los cálculos, ejecuta desde
la raíz del repositorio:

```sh
.venv/bin/python scripts/check_m040_numeric_pilot.py
```

El control coteja estados, parámetros exactos, huellas y los 78 pares de
intervalos Arb. Es una auditoría de los registros; no vuelve a evaluar las
funciones ni sustituye la verificación intervalar de cada corrida.

Para repetir el piloto de ocho grupos desde sus entradas:

```sh
.venv/bin/python scripts/run_m400_reproduction.py \
  --worklist numerical/manifests/m400_pilot_8_20261102.csv \
  --run-tag reviewer_pilot8 --all-selected
.venv/bin/python scripts/check_m400_reproduction.py \
  runs/m400_closure_reviewer_pilot8
```

Para revisar primero una lista pendiente sin crear resultados ni ejecutar
Arb, añade `--preflight-only` al ejecutor general. Una corrida requiere un
`--run-tag` nuevo; los lotes de más de ocho filas requieren `--all-selected`:

```sh
.venv/bin/python scripts/run_m400_reproduction.py \
  --worklist numerical/manifests/m400_pending_batches_20261102/pending_41_100.csv \
  --preflight-only
.venv/bin/python scripts/run_m400_reproduction.py \
  --worklist numerical/manifests/m400_pending_batches_20261102/pending_41_100.csv \
  --run-tag review_41_100_01 --all-selected
```

El ejecutor registra estados y tiempos por etapa y muestrea la memoria RSS del
proceso cada medio segundo. El primer piloto de ocho grupos precede a ese
muestreo; sus salidas no incluyen datos de memoria.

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
