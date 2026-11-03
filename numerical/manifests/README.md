# Manifiestos de casos

El inventario completo [m400_inventory_20261102/](m400_inventory_20261102/)
añade una fila por cada uno de los 242 casos D=1 y una tabla de las 14
variantes con parámetros diferentes. Se genera mediante
`scripts/inventory_m400_reproduction.py --output <directorio-nuevo>` y solo
comprueba aritmética exacta y presencia local de archivos. No ejecuta Arb.
El caso `d=-111` explica por qué hay 14 variantes aunque el manuscrito hable
correctamente de 13 mejoras adicionales sobre la franja. El plan de cierre
está en [closure-m400.md](../guide/closure-m400.md).

El [worklist actualizado tras 101--200](m400_reproduction_worklist_20261102_after_101_200.csv)
registra el estado actual, con 131 grupos reevaluados y 125 pendientes. Los
dos CSV pendientes están en
[m400_pending_batches_after_101_200_20261102/](m400_pending_batches_after_101_200_20261102/).
El estado anterior al lote se conserva en el [worklist tras 41--100](m400_reproduction_worklist_20261102_after_41_100.csv)
y sus tres listas de trabajo. El [worklist inicial de 256 grupos](m400_reproduction_worklist_20261102.csv)
y las cuatro listas originales también se conservan como instantáneas.
El preflight inicial en `numerical/validation/m400_preflight_20261102/summary.json`
solo comprobó presencia de entradas y no ejecutó verificadores intervalares.
El informe de lote y el resumen actual son
[`../validation/m400_batch_101_200_20261102.md`](../validation/m400_batch_101_200_20261102.md)
y [`../validation/m400_campaign_status_20261102_after_101_200.json`](../validation/m400_campaign_status_20261102_after_101_200.json).
El resumen de resultados del piloto
de ocho grupos está en
[`../validation/pilot_m400_results_20261102.json`](../validation/pilot_m400_results_20261102.json)
y la descripción de alcance en
[`../validation/pilot_m400_closure_20261102.md`](../validation/pilot_m400_closure_20261102.md).

`pilot_m040.csv` es una extracción por conductor del índice
[`audit/cases.csv`](../../audit/cases.csv). Conserva sus columnas, valores,
orden y estados, y selecciona las filas con `m <= 40`. No es una fuente
independiente de resultados ni una verificación nueva.
Las 52 filas del piloto son registros para comparar los dos caps, no una
instrucción de correr dos verificaciones por carácter.

`pilot_m040_provenance.csv` añade rutas locales resueltas y un estado de
seguimiento. Las 44 filas que el índice marca como pasadas tienen ruta de
certificado existente, pero ninguna enlaza `producer_manifest_origin`; por
eso quedan como `pending_producer_manifest`. Se encontraron 42 rutas de
configuración entre esas filas. Las otras 8 filas quedan como
`not_applicable_no_candidate`: no son certificados fallidos, sino filas para
las que el cribado registrado no retuvo un par.

Las rutas originales del índice no incluyen siempre el prefijo
`historical/workspace/`; las columnas `resolved_certificate_path` y
`resolved_config_path` indican las rutas locales que sí existen. La
resolución de una ruta no establece qué versión de código produjo el archivo.

`cap_plan_m040.csv` organiza el mismo piloto en 26 filas base, una por
carácter. La columna `D34_route` marca 18 restricciones por inclusión desde
`D = 1` y ocho casos en que el cribado no retuvo un par que mejorara la cota
de franja. Sus valores racionales se calculan desde la configuración de
`D = 1`. La columna `current_replay_status` marca 24 casos como reevaluados
con el flujo intervalar fresco el 28 de octubre y `m = 4,7` como reejecutados
por separado con el flujo integrado de referencia. El resumen y el cotejo de
los 78 márgenes están en
[`../validation/pilot_m040_progress_20261028.md`](../validation/pilot_m040_progress_20261028.md)
y [`../validation/comparison_m040_20261028.csv`](../validation/comparison_m040_20261028.csv).
El control reproducible de estados, huellas, parámetros y solapamientos está
en [`scripts/check_m040_numeric_pilot.py`](../../scripts/check_m040_numeric_pilot.py);
se ejecuta desde la raíz del repositorio y solo lee los registros guardados.

La reevaluación actual no resuelve la falta de `producer_manifest_origin` en
el índice histórico: el código productor original de algunas mallas y
certificados continúa sin enlazarse. Por eso se informa como reevaluación
intervalar fresca, no como reproducción del productor histórico.

En particular:

- `passed_all_regions` y `passed_by_exact_subdomain_reuse` son estados
  declarados por el índice de auditoría; para reproducirlos hay que abrir el
  certificado y comprobar su procedencia y dominio.
- `no_screened_pair` significa que el cribado registrado no retuvo un par.
  No afirma que no exista una elección mejor.
- `certificate_origin` y `config_origin` apuntan a la ubicación conocida de
  los artefactos; la falta de `producer_manifest_origin` indica que el índice
  no enlaza el manifiesto de productor. No demuestra que tal archivo no exista
  en el archivo histórico.

La fuente completa sigue siendo `audit/cases.csv`. Si cambia, regenerar el
piloto con el mismo filtro y revisar el diff antes de actualizarlo. No editar
manualmente las filas del manifiesto para hacer coincidir una reejecución.
