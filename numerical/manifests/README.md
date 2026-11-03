# Manifiestos de casos

El inventario [m400_inventory_20261102/](m400_inventory_20261102/) registra
los 242 casos base D=1 y las 14 variantes con parámetros diferentes. Fue
generado por `scripts/inventory_m400_reproduction.py` con aritmética exacta y
presencia de archivos; no ejecuta Arb. El caso `d=-111` explica por qué hay
14 variantes aunque el manuscrito hable de 13 mejoras adicionales sobre la
franja.

El [worklist completo](m400_reproduction_worklist_20261103_complete.csv)
contiene los 256 grupos, todos con una reevaluación fresca y una ruta/hash de
certificado. La campaña no tiene casos pendientes. El [informe final](../validation/m400_batch_301_400_20261103.md)
y el [estado de campaña](../validation/m400_campaign_status_20261103_complete.json)
resumen las 58 últimas corridas. El manifiesto
[m400_pending_batches_after_201_300_20261103/](m400_pending_batches_after_201_300_20261103/)
se conserva como instantánea anterior a ese lote; ya no representa pendientes
actuales.

Las reevaluaciones usaron las mallas PARI/GP existentes solo como datos de
subdivisión. No repitieron la búsqueda de parámetros ni regeneraron mallas.
Los registros seleccionados se distribuyen en el paquete curado descrito en
la guía para revisores; los árboles completos de ejecución permanecen en el
checkout del autor.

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

Para distribuir los registros de las 256 reevaluaciones frescas se usa
[`scripts/package_m400_review_bundle.py`](../../scripts/package_m400_review_bundle.py).
El archivo se mantiene fuera de Git por su tamaño; su contenido, checksum y
comandos de revisión están descritos en
[`numerical/guide/reviewer-bundle-m400.md`](../guide/reviewer-bundle-m400.md).
