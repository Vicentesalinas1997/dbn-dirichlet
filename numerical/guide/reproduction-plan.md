# Plan de reproducción numérica

## Objetivo

Preparar un recorrido reproducible para las verificaciones numéricas de las
secciones 6 y 7 del manuscrito: primero un piloto acotado y luego la tabla
completa hasta `m = 400`. El orden protege los registros existentes y hace
visible qué falta antes de anunciar una repetición.

## Etapa 0. Congelar la referencia y el inventario — completada para el piloto

1. Usar como referencia del artículo la versión enviada conservada en
   `audit/submitted_version_20261022/source.txt`; no actualizarla desde un
   archivo llamado “final” sin comparar hashes.
2. Tomar `audit/cases.csv` como índice de 484 filas y revisar para el piloto
   el par exacto, la configuración, las mallas y las rutas de certificado.
   Los índices acotados están en `../manifests/`.
3. La procedencia histórica del productor sigue incompleta en parte de la
   tabla. Eso no impide una nueva evaluación intervalar si se conservan la
   configuración y la malla, pero sí impide llamarla reproducción exacta del
   productor histórico.
4. Registrar versiones de Python, `python-flint`, PARI/GP, precisión efectiva,
   hashes y rutas en cada ejecución nueva.

## Etapa 1. Casos de referencia integrados — completada

Las reejecuciones con nombres nuevos de `m = 4, d = -4` y
`m = 7, d = -7` terminaron con `passed_numerical_regions`. La primera cubre
la ruta directa; la segunda incluye la composición desde la caja padre. Los
campos numéricos comparados coinciden con las salidas guardadas del 17 de
octubre. El detalle está en
[`../validation/baseline_replays_20261028.md`](../validation/baseline_replays_20261028.md).

La guía de comandos está en [`code-map.md`](code-map.md). El verificador
integrado solo admite estos dos casos hoy.

## Etapa 2. Piloto `3 <= m <= 40` — completada

El índice [`../manifests/pilot_m040.csv`](../manifests/pilot_m040.csv)
contiene 52 filas de comparación. El plan de trabajo
[`../manifests/cap_plan_m040.csv`](../manifests/cap_plan_m040.csv) las reduce a
26 filas base, una por carácter; no requiere 52 ejecuciones. El cotejo inicial
muestra que:

1. Hay 26 filas base de `D = 1`, una por carácter. Resolver para cada una su
   productor, entradas exactas y método (directo o composición).
2. Para la fila correspondiente de `D = 3/4`, comprobar exactamente si
   `q = y0^2 + 2 t0 < 9/16`. Cuando se cumple, reutilizar por inclusión el
   certificado de `D = 1`; no recalcular las tres regiones. Dieciocho filas
   del piloto ya comparten la ruta del certificado con su fila `D = 1`.
3. Las otras ocho filas, con conductores primos 11, 13, 17, 19, 23, 29, 31 y
   37, tienen pares `D = 1` con `lambda_pair > 9/32`. Para ellas basta
   registrar la cota de franja `9/32` bajo la hipótesis global indicada en el
   manuscrito; el cribado no retuvo un par mejor. No presentarlas como
   verificaciones numéricas fallidas.
4. El ejecutor del piloto es `scripts/run_m040_numeric_pilot.py`. Las 24
   entradas que no eran los dos casos de referencia se procesaron en carpetas
   nuevas y pasaron. El programa congeló el código, la configuración y la
   malla, y volvió a calcular las verificaciones con Arb. La malla PARI/GP se
   reutilizó como subdivisión; no se ejecutó de nuevo PARI/GP ni se afirma que
   esto reproduzca el programa histórico que la generó.
5. Las 26 verificaciones base de `D = 1` quedaron cubiertas: las de `m = 4`
   y `m = 7` pasaron por el flujo integrado de referencia, y las otras 24 por
   el ejecutor del piloto. Se aplicó la inclusión a los 18 casos admisibles
   de `D = 3/4`. Las ocho filas sin par retenido conservan la cota de franja.
6. Los 78 márgenes nuevos e históricos se intersectan como intervalos Arb, y
   coinciden los conteos de bloques finitos. El informe de detalle está en
   [`../validation/pilot_m040_progress_20261028.md`](../validation/pilot_m040_progress_20261028.md).
   El estado se denomina “reevaluación intervalar fresca”, no “reproducción
   del productor histórico”.

El cotejo exacto de los ocho pares y el criterio de inclusión están en
[`../validation/cap_reuse_m040.md`](../validation/cap_reuse_m040.md). Una
búsqueda posterior que proponga un par distinto para `D = 3/4` sí requiere
verificar ese nuevo par.

Para revisar los certificados, estados, hashes y solapamientos guardados sin
repetir las evaluaciones, desde la raíz del repositorio ejecuta
`.venv/bin/python scripts/check_m040_numeric_pilot.py`. El alcance de este
control de solo lectura está descrito en [`code-map.md`](code-map.md).

## Etapa 3. Tabla completa `3 <= m <= 400`

El detalle actualizado está en [closure-m400.md](closure-m400.md) y en el
[inventario de 2 de noviembre](../manifests/m400_inventory_20261102/summary.json).
Hay 242 bases y 14 variantes, no solo 13: `d=-111` mejora un par que ya estaba
bajo la cota de franja. De los 256 grupos, 26 están reevaluados y 230 quedan
pendientes; el ejecutor general todavía debe prepararse.

El índice tiene 484 filas de comparación para 242 caracteres, no 484
ejecuciones necesarias. Verificar la fila base de `D = 1` por carácter;
después obtener los casos de `D = 3/4` por inclusión cuando
`q < 9/16`, y registrar la cota de franja cuando esta sea más fuerte. El
resumen del manuscrito contiene 13 mejoras adicionales de `D = 3/4` que no se
obtienen restringiendo el par de referencia de `D = 1`. A ellas se suma la
variante `d=-111`, cuya referencia ya mejora la franja: los 14 grupos
distintos requieren su propia revisión de procedencia y verificación.

No confundir esta tabla con Platt: el artículo reporta cotas para `m <= 400`,
mientras la verificación de Platt se usa como dato externo en un rango de
conductores mucho mayor. Mantener diferenciadas las filas de referencia
`D = 1`, las inclusiones válidas y los pares específicos de `D = 3/4`.

El informe de cierre debe incluir una fila de estado por caso, su fuente de
entrada, código y resultado, más una lista explícita de filas excluidas o no
reproducidas y el motivo. No borrar intentos fallidos: guardarlos fuera del
paquete curado de revisión, junto con el historial local.

## Etapa 4. Paquete de revisión para GitHub

Preparar un paquete de reproducción nuevo y acotado que contenga solo el código
necesario, el entorno fijado, los manifiestos, instrucciones y resultados
finales elegidos para respaldar el artículo. Mantener el archivo histórico
local aparte. Antes de publicar, comparar con el remoto actual, preparar una
lista explícita de altas y bajas y pedir autorización para el cambio remoto.
No reemplazar ni limpiar el remoto desde este checkout, que no tiene un `HEAD`
usable y conserva un índice con muchos cambios preexistentes.

## Extensión posterior

Una corrida hasta `m = 100,000` no forma parte de la reproducción del
artículo actual. Si “100 mil” se refiere al conductor (m), sería una campaña
de investigación nueva: antes hay que definir la afirmación, el conjunto de
caracteres, el rango de verificación externa, el coste de búsqueda y la
capacidad de certificar cada candidato. No inferir resultados de esa escala a
partir del piloto ni del rango `m <= 400`.
