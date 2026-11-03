# Guía de reproducción numérica

Esta carpeta es la puerta de entrada para revisar los cálculos numéricos de
las secciones 6 y 7 del artículo. Resume qué hace cada pieza, qué significa
cada nivel de evidencia y cómo avanzar desde los dos ejemplos integrados
hasta la tabla de conductores `m <= 400`.

## Alcance actual

La reevaluación intervalar fresca de los 256 grupos hasta `m <= 400` está
completa: 242 pares de referencia `D=1` y 14 variantes con parámetros propios
para `D=3/4`; no quedan grupos pendientes. El [informe del lote final](validation/m400_batch_301_400_20261103.md),
el [estado completo](validation/m400_campaign_status_20261103_complete.json)
y el [worklist final](manifests/m400_reproduction_worklist_20261103_complete.csv)
registran el resultado. Los lotes históricos y sus manifiestos se conservan
como instantáneas.

El checker de los registros finales se ejecuta desde la raíz con:

```sh
.venv/bin/python scripts/check_m400_reproduction.py \
  runs/m400_closure_pilot_20261103_batch_301_400
```

Ese control pasó 58/58 en el lote final. Lee certificados guardados y valida
parámetros, caps, márgenes, cobertura de bloques, hashes y precisión; no vuelve
a correr Arb. La comprobación exacta de la tabla confirmó las 484 filas y los
conteos 136, 149, 135, 14 y 93. Los certificados frescos y las entradas
congeladas están en el [paquete de revisión](guide/reviewer-bundle-m400.md),
distribuido aparte del historial Git. El archivo comprimido pesa unos 342 MiB;
el repositorio contiene los checkers, las instrucciones y los datos de
comparación necesarios para revisar los registros guardados.

El artículo reporta resultados para 242 caracteres reales primitivos, con
484 filas de comparación entre D=3/4 y D=1, y 222 conductores. El índice de
casos que respalda esta guía es
[audit/cases.csv](../audit/cases.csv). El manifiesto
[manifests/pilot_m040.csv](manifests/pilot_m040.csv) extrae sus 52 filas con
m <= 40: 26 caracteres, cada uno con las dos filas de D. Ocho filas para
D=3/4 registran que la búsqueda acotada no retuvo un par. Eso no significa
que el resultado sea imposible ni que una cota numérica haya sido verificada
para esas filas.

Las 52 filas son comparaciones de resultados, no 52 corridas: en el piloto,
18 filas de D=3/4 reutilizan la ruta del certificado de D=1; las ocho
restantes quedan cubiertas por la cota de franja bajo su hipótesis global.
El detalle está en [validation/cap_reuse_m040.md](validation/cap_reuse_m040.md).

La reproducción de referencia acepta el caso directo m=4, d=-4 y la
composición del caso m=7, d=-7. Para ampliar el piloto se añadió
[scripts/run_m040_numeric_pilot.py](../scripts/run_m040_numeric_pilot.py):
crea una carpeta nueva por carácter, congela entradas y código, y recalcula
las cotas intervalares con los verificadores mantenidos. Reutiliza las mallas
PARI/GP como datos de subdivisión; no vuelve a generarlas ni afirma
reproducir el programa histórico que las produjo. El piloto m <= 40 ya
terminó. La procedencia de los productores históricos sigue sin enlazarse
para parte de las filas del índice; esto es distinto de la reevaluación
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
11. [`guide/reviewer-bundle-m400.md`](guide/reviewer-bundle-m400.md): cómo
    obtener, extraer y comprobar los registros de los 256 grupos.
12. [`validation/m400_reviewer_bundle_20261103.md`](validation/m400_reviewer_bundle_20261103.md):
    hash del archivo distribuido, comprobaciones ejecutadas y límites de su
    alcance.

Para comprobar los artefactos guardados sin repetir los cálculos, ejecuta desde
la raíz del repositorio:

```sh
.venv/bin/python scripts/check_m040_numeric_pilot.py
```

El control coteja estados, parámetros exactos, huellas y los 78 pares de
intervalos Arb. Es una auditoría de los registros; no vuelve a evaluar las
funciones ni sustituye la verificación intervalar de cada corrida. Para el
control de registros de los 256 grupos, sigue la guía del paquete de revisión.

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
entradas y fuentes congeladas. El paquete curado se genera fuera del árbol Git
para no añadir un binario de unos 342 MiB al historial del repositorio.

Esta carpeta es un índice de revisión. La guía del paquete de revisión explica
cómo obtener la selección autocontenida de certificados y entradas congeladas,
y cómo comprobar sus registros sin ejecutar Arb nuevamente.
