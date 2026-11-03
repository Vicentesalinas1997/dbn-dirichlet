# Mapa del código numérico

La organización actual separa los programas que coordinan una ejecución,
los núcleos de aritmética intervalar, los programas conservados de búsqueda
y mallas, y los registros. Los nombres históricos se dejan en su sitio para
no romper las rutas de procedencia.

## Entradas mantenidas

| Ruta | Lenguaje | Función y alcance |
| --- | --- | --- |
| [`scripts/run_integrated_case.py`](../../scripts/run_integrated_case.py) | Python | Congela entradas y código, ejecuta la verificación integrada y comprueba la composición. Acepta actualmente `m4` y `m7`; no procesa toda la tabla. |
| [`scripts/run_m040_numeric_pilot.py`](../../scripts/run_m040_numeric_pilot.py) | Python | Reevaluación intervalar fresca para los casos `m <= 40`: congela los insumos exactos, reutiliza las mallas como subdivisiones y ejecuta en serie las regiones (a), (b) y (c). No reproduce el productor PARI/GP histórico. |
| [`scripts/check_m040_numeric_pilot.py`](../../scripts/check_m040_numeric_pilot.py) | Python | Auditoría de solo lectura de las salidas `m <= 40`: estados, huellas, parámetros exactos, rutas de los caps y solapamiento de los intervalos guardados. No recalcula las funciones. |
| [`scripts/inventory_m400_reproduction.py`](../../scripts/inventory_m400_reproduction.py) | Python, biblioteca estándar | Inventario de los 242 casos base y 14 variantes: aritmética racional, enumeración de discriminantes y presencia de entradas. Escribe en un directorio nuevo y no ejecuta verificadores. |
| [`scripts/run_m400_reproduction.py`](../../scripts/run_m400_reproduction.py) | Python | Ejecuta grupos de un manifiesto general en carpetas nuevas, congela entradas y código, comprueba la composición exacta y muestrea el RSS de cada proceso. Por seguridad, las listas de más de ocho filas requieren `--all-selected`. |
| [`scripts/check_m400_reproduction.py`](../../scripts/check_m400_reproduction.py) | Python + Arb | Control de solo lectura de los certificados de una corrida general: parámetros, dominios, márgenes, bloques consecutivos, precisión y huellas. No vuelve a calcular las regiones. |
| [`scripts/package_m400_review_bundle.py`](../../scripts/package_m400_review_bundle.py) | Python, biblioteca estándar | Construye fuera de Git un archivo curado con los registros aprobados de 256 grupos, entradas congeladas y manifiesto SHA-256. No ejecuta Arb ni modifica las corridas originales. |
| [`scripts/certify_region_a.py`](../../scripts/certify_region_a.py) | Python | Ejecuta el verificador mantenido para la región (a), incluido el lado izquierdo cuando se solicita. |
| [`scripts/prepare_gp_run.py`](../../scripts/prepare_gp_run.py) | Python | Prepara en una carpeta nueva una copia de trabajo de la malla PARI/GP para una configuración. No certifica las regiones. |
| [`scripts/reproduce_case.py`](../../scripts/reproduce_case.py) | Python | Punto de entrada para reejecuciones individuales históricas documentadas. Revisa su ayuda y el informe del caso antes de usarlo. |
| [`scripts/audit_case.py`](../../scripts/audit_case.py) | Python | Revisa coherencia de cobertura e inclusiones para un caso guardado. No recalcula todos los valores de la función. |
| [`scripts/check_archive.py`](../../scripts/check_archive.py) | Python | Controla integridad de archivos y aritmética guardada. El estado conocido incluye un fallo de hash en el TeX suplementario; no se debe actualizar el hash para ocultarlo. |

## Núcleos mantenidos de `src/verification/`

Todos son módulos Python. La aritmética de bolas complejas se apoya en
Arb/Acb, accesible mediante `python-flint`.

| Módulo | Responsabilidad principal |
| --- | --- |
| [`geometry.py`](../../src/verification/geometry.py) | Franjas, extremos matemáticos y cobertura de los dominios móviles. |
| [`taylor.py`](../../src/verification/taylor.py) | Suma finita evaluada con Acb y control del resto de Taylor usado en la región (a). |
| [`region_a.py`](../../src/verification/region_a.py) | Márgenes de contorno, interpolación espacial y temporal, y números de vueltas de la región (a). |
| [`composition.py`](../../src/verification/composition.py) | Compatibilidad de parámetros, cobertura de bloques y composición o restricción de dominios. |
| [`ab_errors.py`](../../src/verification/ab_errors.py) | Cotas de error de los términos tipo A y B. |
| [`c_errors.py`](../../src/verification/c_errors.py) | Cotas de error del término tipo C. |
| [`derivatives.py`](../../src/verification/derivatives.py) | Cotas derivativas empleadas para controlar la interpolación. |
| [`characters.py`](../../src/verification/characters.py) | Validación y utilidades para los caracteres cuadráticos del conjunto de casos. |

## Programas conservados y etapas históricas

| Ruta | Lenguaje | Uso que se les atribuye en el flujo histórico |
| --- | --- | --- |
| [`src/reference_snapshot/01_select_all_X.py`](../../src/reference_snapshot/01_select_all_X.py) y [`02_screen_parameters_all.py`](../../src/reference_snapshot/02_screen_parameters_all.py) | Python | Búsqueda y cribado de candidatos. No son certificados. |
| [`src/reference_snapshot/03_region_a.gp`](../../src/reference_snapshot/03_region_a.gp) | PARI/GP | Generación de mallas y diagnósticos para la región (a). |
| [`src/reference_snapshot/04_certify_region_a.py`](../../src/reference_snapshot/04_certify_region_a.py) | Python | Verificación histórica de la región (a). La ruta activa para los ejemplos integrados es el núcleo mantenido. |
| [`src/reference_snapshot/05_certify_regions_bc.py`](../../src/reference_snapshot/05_certify_regions_bc.py) | Python | Verificación histórica de regiones (b) y (c), usada por el flujo integrado conservado. |
| [`src/reference_snapshot/30_extend_checkpointed_batch.py`](../../src/reference_snapshot/30_extend_checkpointed_batch.py) | Python | Procesamiento por lotes con checkpoints, conservado para entender el origen de algunas salidas. Su portabilidad no está establecida. |

Las demás herramientas del snapshot se catalogan en
[`docs/program-map.md`](../../docs/program-map.md). No se debe asumir que
todas sus rutas antiguas funcionan desde una instalación nueva.

## Entradas, resultados y auditorías

- `cases/`: configuraciones exactas para las dos reejecuciones integradas.
- `runs/<nombre-nuevo>/`: entradas congeladas, copias de fuentes, registros,
  estados y resultados de cada reejecución. No reutilizar el nombre de una
  corrida existente.
- `audit/cases.csv`: índice de casos y rutas de resultados conocidas.
- `audit/code_inventory.json` y `audit/source_sets.json`: inventarios
  históricos. Las huellas identifican copias guardadas; no prueban qué fuente
  se ejecutó ni que la salida sea correcta.
- `audit/`, `docs/` y `historical/`: informes de revisión, procedimientos y
  fuentes o resultados conservados. Consultar sus alcances antes de citarlos.

## Ejecución de los dos casos integrados

Los manifiestos de las reejecuciones registran Python 3.12.14,
`python-flint` 0.9.0, NumPy 2.2.6 y 256 bits de precisión. Para preparar un
entorno desde cero en una copia que contenga todos los archivos referidos:

```sh
python3.12 -m venv .venv
.venv/bin/pip install -r environment/requirements.txt
```

Las reejecuciones integradas reutilizan mallas guardadas, por lo que no
requieren ejecutar PARI/GP. PARI/GP es necesario para preparar mallas nuevas;
la prueba de carga documentada usó PARI/GP 2.17.4.

Desde la raíz del repositorio, usa nombres nuevos y corre un caso a la vez:

```sh
.venv/bin/python scripts/run_integrated_case.py --case m4 --run-name m004_numeric_review1
.venv/bin/python scripts/run_integrated_case.py --case m7 --run-name m007_numeric_review1
```

Estos comandos reutilizan las mallas PARI/GP guardadas, pero vuelven a
calcular las cantidades intervalares. Mira el resultado y el informe en la
carpeta nueva bajo `runs/`. El flujo y sus limitaciones se explican con más
detalle en [`docs/integrated-verifier-es.md`](../../docs/integrated-verifier-es.md).

## Repetir el piloto `m <= 40`

El piloto ya ejecutado se resume en
[`pilot_m040_progress_20261028.md`](../validation/pilot_m040_progress_20261028.md).
Para correr los casos que estén pendientes en un checkout nuevo:

```sh
.venv/bin/python scripts/run_m040_numeric_pilot.py
```

En el checkout de este informe, el manifiesto ya marca esos casos completos.
Para recalcularlos en carpetas nuevas, usa un sufijo distinto cada vez:

```sh
.venv/bin/python scripts/run_m040_numeric_pilot.py --rerun-completed --run-tag reviewer1
```

La opción vuelve a correr los 24 casos del piloto que usa este ejecutor;
`m = 4,7` son reejecuciones integradas separadas y se repiten con los dos
comandos de la sección anterior. Todas las entradas y mallas necesarias deben
estar presentes en el repositorio; el ejecutor no regenera las mallas PARI/GP.

Para revisar los certificados y registros guardados sin volver a correr las
verificaciones, usa:

```sh
.venv/bin/python scripts/check_m040_numeric_pilot.py
```

Este control lee también los certificados históricos usados en la comparación.
Comprueba su identidad y los intervalos de margen; no resuelve la procedencia
de los programas que generaron originalmente todas las mallas.

## Revisar la reevaluación hasta `m <= 400`

La campaña está completa. El estado por grupo y las rutas de certificado están
en [`m400_reproduction_worklist_20261103_complete.csv`](../manifests/m400_reproduction_worklist_20261103_complete.csv);
el resumen de 301--400 está en
[`m400_batch_301_400_20261103.md`](../validation/m400_batch_301_400_20261103.md).
Los manifiestos `pending_*` que aparecen en reportes fechados son instantáneas
históricas, no una cola activa.

Para comprobar los registros guardados del último lote sin repetir Arb:

```sh
.venv/bin/python scripts/check_m400_reproduction.py \
  runs/m400_closure_pilot_20261103_batch_301_400
```

El control lee certificados y hashes, valida los parámetros y el cap objetivo,
los márgenes intervalares y la cobertura de los bloques finitos. No vuelve a
calcular los intervalos. Para una reevaluación nueva de un caso, el ejecutor
`run_m400_reproduction.py` acepta el worklist completo y un `--case-id`; debe
usarse un `--run-tag` nuevo para conservar la corrida existente.

Para repetir los ocho grupos representativos con las entradas conservadas:

```sh
.venv/bin/python scripts/run_m400_reproduction.py \
  --worklist numerical/manifests/m400_pilot_8_20261102.csv \
  --run-tag reviewer_pilot8 --all-selected
.venv/bin/python scripts/check_m400_reproduction.py \
  runs/m400_closure_reviewer_pilot8
```

Cada corrida preserva las mallas como subdivisiones, no como valores
certificados. El muestreo RSS es aproximado (un sondeo cada 0.5 segundos) y no
forma parte del argumento de validez intervalar.
