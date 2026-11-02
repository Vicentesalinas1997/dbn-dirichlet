# Cierre del piloto numérico `3 <= m <= 40` — 28 de octubre de 2026

## Alcance

El piloto cubre 26 caracteres reales primitivos (52 filas de comparación entre `D = 1` y `D = 3/4`). Se reevaluaron con el flujo integrado 24 casos con configuraciones exactas preservadas; los casos de referencia `m = 4` y `m = 7` se habían ejecutado por separado el mismo día. No se repitieron la búsqueda de parámetros ni PARI/GP: las mallas conservadas se usaron como subdivisiones de la región (a), y el número guardado de tramos se usó para la frontera izquierda. Las cantidades certificadas se calcularon de nuevo con Arb.

Para los 24 casos del piloto se congelaron en una carpeta nueva la configuración, las mallas, las fuentes Python y los parámetros del entorno. El verificador mantenido de la región (a) y el verificador conservado de las regiones (b),(c) se ejecutaron en serie, con 256 bits. Las dos referencias `m = 4,7` también terminaron con `passed_numerical_regions` a 256 bits.

## Resultado

Todos los 26 certificados combinados tienen estado `passed_numerical_regions`. Las fracciones `t0`, `y0`, `lambda_pair` y `q` coinciden exactamente con el plan y con las configuraciones congeladas. Al comparar con los certificados históricos, los 78 márgenes (tres por carácter: región (a), margen inferior de (b), región (c)) tienen intervalos que se intersectan; los 26 conteos de bloques finitos también coinciden. El detalle por carácter está en la tabla; los márgenes se muestran como cotas inferiores redondeadas hacia abajo a seis decimales.

| `m,d` | `lambda_pair` | `D=3/4` | margen (a) | margen inf. (b) | margen (c) | bloques | certificado nuevo |
|---:|---:|:---|---:|---:|---:|---:|:---|
| `3,-3` | `21573/80000` | inclusión | 0.102334 | 0.000465 | 0.038477 | 61 | [m003_dm003_numeric_pilot_20261028](../../runs/m003_dm003_numeric_pilot_20261028/combined_certificate.json) |
| `4,-4` | `13/50` | inclusión | 0.077221 | 0.001247 | 0.062964 | 66 | [m004_numeric_pilot_20261028](../../runs/m004_numeric_pilot_20261028/combined_certificate.json) |
| `5,5` | `2232889/8000000` | inclusión | 0.090862 | 0.000027 | 0.049290 | 60 | [m005_dp005_numeric_pilot_20261028](../../runs/m005_dp005_numeric_pilot_20261028/combined_certificate.json) |
| `7,-7` | `28097/100000` | inclusión | 0.123669 | 0.000024 | 0.049888 | 53 | [m007_numeric_pilot_20261028](../../runs/m007_numeric_pilot_20261028/combined_certificate.json) |
| `8,-8` | `4161/16000` | inclusión | 0.063848 | 0.000468 | 0.073023 | 77 | [m008_dm008_numeric_pilot_20261028](../../runs/m008_dm008_numeric_pilot_20261028/combined_certificate.json) |
| `8,8` | `2107401/8000000` | inclusión | 0.076415 | 0.000035 | 0.012572 | 66 | [m008_dp008_numeric_pilot_20261028](../../runs/m008_dp008_numeric_pilot_20261028/combined_certificate.json) |
| `11,-11` | `5721/20000` | franja¹ | 0.094660 | 0.000050 | 0.067783 | 62 | [m011_dm011_numeric_pilot_20261028](../../runs/m011_dm011_numeric_pilot_20261028/combined_certificate.json) |
| `12,12` | `4781/20000` | inclusión | 0.050267 | 0.000021 | 0.028771 | 88 | [m012_dp012_numeric_pilot_20261028](../../runs/m012_dp012_numeric_pilot_20261028/combined_certificate.json) |
| `13,13` | `1439/5000` | franja¹ | 0.144014 | 0.002447 | 0.066183 | 49 | [m013_dp013_numeric_pilot_20261028](../../runs/m013_dp013_numeric_pilot_20261028/combined_certificate.json) |
| `15,-15` | `41/160` | inclusión | 0.128985 | 0.000006 | 0.089057 | 71 | [m015_dm015_numeric_pilot_20261028](../../runs/m015_dm015_numeric_pilot_20261028/combined_certificate.json) |
| `17,17` | `23129/80000` | franja¹ | 0.111405 | 0.000790 | 0.069887 | 53 | [m017_dp017_numeric_pilot_20261028](../../runs/m017_dp017_numeric_pilot_20261028/combined_certificate.json) |
| `19,-19` | `1449/5000` | franja¹ | 0.104697 | 0.000939 | 0.092366 | 52 | [m019_dm019_numeric_pilot_20261028](../../runs/m019_dm019_numeric_pilot_20261028/combined_certificate.json) |
| `20,-20` | `19761/80000` | inclusión | 0.096422 | 0.000341 | 0.071647 | 71 | [m020_dm020_numeric_pilot_20261028](../../runs/m020_dm020_numeric_pilot_20261028/combined_certificate.json) |
| `21,21` | `20841/80000` | inclusión | 0.070382 | 0.000062 | 0.077207 | 73 | [m021_dp021_numeric_pilot_20261028](../../runs/m021_dp021_numeric_pilot_20261028/combined_certificate.json) |
| `23,-23` | `23241/80000` | franja¹ | 0.069535 | 0.000155 | 0.073734 | 61 | [m023_dm023_numeric_pilot_20261028](../../runs/m023_dm023_numeric_pilot_20261028/combined_certificate.json) |
| `24,-24` | `19129/80000` | inclusión | 0.068927 | 0.000236 | 0.061233 | 78 | [m024_dm024_numeric_pilot_20261028](../../runs/m024_dm024_numeric_pilot_20261028/combined_certificate.json) |
| `24,24` | `19129/80000` | inclusión | 0.079182 | 0.000236 | 0.061233 | 78 | [m024_dp024_numeric_pilot_20261028](../../runs/m024_dp024_numeric_pilot_20261028/combined_certificate.json) |
| `28,28` | `5021/20000` | inclusión | 0.080949 | 0.001147 | 0.078305 | 76 | [m028_dp028_numeric_pilot_20261028](../../runs/m028_dp028_numeric_pilot_20261028/combined_certificate.json) |
| `29,29` | `233/800` | franja¹ | 0.108225 | 0.001073 | 0.067853 | 50 | [m029_dp029_numeric_pilot_20261028](../../runs/m029_dp029_numeric_pilot_20261028/combined_certificate.json) |
| `31,-31` | `233/800` | franja¹ | 0.133992 | 0.000148 | 0.067848 | 52 | [m031_dm031_numeric_pilot_20261028](../../runs/m031_dm031_numeric_pilot_20261028/combined_certificate.json) |
| `33,33` | `657/2500` | inclusión | 0.136107 | 0.000037 | 0.043451 | 59 | [m033_dp033_numeric_pilot_20261028](../../runs/m033_dp033_numeric_pilot_20261028/combined_certificate.json) |
| `35,-35` | `1349/5000` | inclusión | 0.108107 | 0.000088 | 0.056299 | 61 | [m035_dm035_numeric_pilot_20261028](../../runs/m035_dm035_numeric_pilot_20261028/combined_certificate.json) |
| `37,37` | `23361/80000` | franja¹ | 0.125539 | 0.000919 | 0.088388 | 49 | [m037_dp037_numeric_pilot_20261028](../../runs/m037_dp037_numeric_pilot_20261028/combined_certificate.json) |
| `39,-39` | `21129/80000` | inclusión | 0.093740 | 0.001227 | 0.053819 | 64 | [m039_dm039_numeric_pilot_20261028](../../runs/m039_dm039_numeric_pilot_20261028/combined_certificate.json) |
| `40,-40` | `309/1250` | inclusión | 0.068689 | 0.000341 | 0.027955 | 74 | [m040_dm040_numeric_pilot_20261028](../../runs/m040_dm040_numeric_pilot_20261028/combined_certificate.json) |
| `40,40` | `309/1250` | inclusión | 0.085063 | 0.000341 | 0.027955 | 74 | [m040_dp040_numeric_pilot_20261028](../../runs/m040_dp040_numeric_pilot_20261028/combined_certificate.json) |

¹ Para ocho filas no se retuvo un par específico de `D = 3/4`; se conserva la cota de franja `9/32` bajo la hipótesis global correspondiente. No se interpreta la ausencia de candidato en el cribado como fallo de una verificación. Las 18 filas restantes de `D = 3/4` se cubren por inclusión del certificado de `D = 1`, pues `q = y0^2 + 2t0 < 9/16` se cumple exactamente. Los ocho discriminantes son `-11, 13, 17, -19, -23, 29, -31, 37`.

## Comprobaciones realizadas

- Se ejecutó el caso de prueba inicial `m = 3, d = -3` y luego las 23 verificaciones pendientes, todas en carpetas nuevas. Los dos casos integrados de referencia `m = 4,7` ya estaban completos. La columna `current_replay_status` de [`cap_plan_m040.csv`](../manifests/cap_plan_m040.csv) distingue las reevaluaciones frescas de esas dos referencias.
- Se cotejaron las 26 configuraciones y todos los valores racionales exactos de la matriz. Se comprobaron por separado `q < 9/16` y las capacidades de inclusión para cada fila aplicable.
- Los 78 pares de márgenes nuevos e históricos se compararon como intervalos Arb; todos se intersectan. Coinciden además los 26 conteos de bloques finitos.
- En la auditoría final se encontró que la primera versión del ejecutor no guardaba en `run_state.json` el estado global al terminar, aunque ambos pasos y el certificado combinado sí habían pasado. Se corrigió el ejecutor para las próximas corridas. Los 24 estados ya existentes se reconciliaron después de comprobar los dos códigos de salida, los parámetros exactos, el estado del certificado y las huellas de sus componentes. No se repitieron los cálculos; cada carpeta conserva la copia exacta del ejecutor que se usó originalmente y registra la reconciliación.
- El cotejo reproducible valor por valor está en [`comparison_m040_20261028.csv`](comparison_m040_20261028.csv): incluye los dos intervalos de cada margen, el indicador de intersección, los conteos de bloques y la precisión registrada.
- Las ejecuciones se hicieron con `.venv/bin/python scripts/run_m040_numeric_pilot.py`; la guía está en [`reproduction-plan.md`](../guide/reproduction-plan.md) y el ejecutor en [`run_m040_numeric_pilot.py`](../../scripts/run_m040_numeric_pilot.py). Los logs, manifiestos congelados, estados y certificados individuales están en las carpetas enlazadas de `runs/`.

## Límites de lo verificado

Este resultado es una reevaluación intervalar de los dominios y parámetros guardados; no es una reproducción del programa histórico que generó cada malla. No se regeneraron las mallas con PARI/GP ni se volvieron a hacer los cribados o búsquedas. El piloto tampoco revisa las demostraciones analíticas de los errores de aproximación, la verificación externa de Platt ni la hipótesis global de franja necesaria para las conclusiones con `D = 3/4`. La procedencia histórica del productor sigue siendo una tarea de trazabilidad distinta.

No se modificó el manuscrito TeX: las comparaciones de parámetros, márgenes y bloques no encontraron discrepancias que sugieran una corrección numérica en el texto o las tablas. El piloto no valida por sí solo los argumentos analíticos del artículo.

## Archivos relacionados

- [`cap_plan_m040.csv`](../manifests/cap_plan_m040.csv): parámetros exactos, rutas de origen y estado por carácter.
- [`baseline_replays_20261028.md`](baseline_replays_20261028.md): alcance y comparación de las referencias `m = 4,7`.
- [`cap_reuse_m040.md`](cap_reuse_m040.md): cálculo racional de las ocho filas cubiertas por la cota de franja.
- [`reproduction-plan.md`](../guide/reproduction-plan.md): estado del piloto y siguientes etapas hacia `m <= 400`.
