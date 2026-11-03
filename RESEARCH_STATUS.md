# Estado de investigación — actualizado el 3 de noviembre de 2026

## Cierre de la reevaluación numérica hasta m = 400 — 3 de noviembre

Se completaron los 58 grupos finales de 301--400: 55 pares de referencia
D=1 y tres variantes D=3/4. Cada caso pasó las regiones numéricas con 256 bits
efectivos. El checker de solo lectura pasó 58/58 y validó parámetros, caps,
márgenes, bloques finitos, SHA-256 de certificados y 20 hashes de entradas
congeladas por grupo. El informe con tiempos, márgenes y limitaciones está en
[numerical/validation/m400_batch_301_400_20261103.md](numerical/validation/m400_batch_301_400_20261103.md).

El worklist completo registra 256/256 grupos reevaluados frescos: los 242
pares D=1 y las 14 variantes de parámetros D=3/4. No quedan grupos pendientes.
La suma de tiempos de 301--400 fue 7362.045 s; la mediana por caso, 123.444 s;
el máximo RSS muestreado, 153.266 MiB; y se cubrieron 3482 bloques finitos M.
El [worklist completo](numerical/manifests/m400_reproduction_worklist_20261103_complete.csv)
y el [estado de campaña](numerical/validation/m400_campaign_status_20261103_complete.json)
conservan rutas y huellas.

También se comprobó con fracciones exactas la aritmética de las 484 filas de
la tabla: 136 mejoras de referencia, 149 selecciones para D=3/4 (135 usos de
los mismos parámetros y 14 variantes), 93 cotas de franja y máximo
$953/3200$. Los certificados frescos cubren el cap D=3/4 en esos 135 casos de
reutilización y directamente en las 14 variantes.

Esto cierra la reevaluación intervalar fresca de los grupos numéricos tabulados.
Se conservaron las mallas PARI/GP como subdivisiones; no se regeneraron ni se
repitió la búsqueda de parámetros. No se vuelven a verificar Platt, las
estimaciones analíticas ni la hipótesis global de franja inicial para D=3/4.

Se preparó el archivo curado
`m400_reviewer_bundle_20261103.tar.zst` fuera de Git: 256 grupos, 10 715
archivos de caso y 341.70 MiB comprimidos. SHA-256:
`b9366aa8de76df96acf5ec112378f336fa4a986ef6e300d21d3326732b88ded3`.
Tras extraerlo en una carpeta temporal, pasaron los siete checkers de solo
lectura para los 256 grupos. Las fuentes y dependencias usadas en esa prueba
se cotejaron con los blobs de GitHub (40/40 coincidencias) en el commit privado
[`5677c9e`](https://github.com/Vicentesalinas1997/dbn-dirichlet-private/commit/5677c9e3867ff0a8ae3d8b6a8035be83e1349e91).
Ese commit añade el checker `m <= 40`, el constructor del bundle y los 24
certificados históricos que faltaban para completar sus comparaciones. El
binario grande no está en el historial Git; se comparte aparte con su
checksum. Los árboles completos de corrida siguen en el checkout del autor.
El detalle de la validación está en
[numerical/validation/m400_reviewer_bundle_20261103.md](numerical/validation/m400_reviewer_bundle_20261103.md).
No se modificó el manuscrito.

## Continuación: cierre numérico del lote 101–200 — 2 de noviembre

Se completaron los 63 grupos del rango `101 <= m <= 200`: 60 pares de
referencia D=1 y tres variantes D=3/4. Todos pasaron las regiones numéricas
con Arb a 256 bits efectivos. El control de solo lectura pasó 63/63 grupos y
comprobó parámetros exactos, caps, márgenes, cobertura de bloques finitos,
hashes de certificados y 20 hashes de entradas por grupo. El tiempo total de
las etapas fue 7711.6 segundos; la mediana fue
116.8 segundos por grupo. El máximo RSS
muestreado fue 154.6 MiB, con muestreo cada 0.5 segundos.

El acumulado es de 131 grupos reevaluados frescos de 256: 125 bases D=1 y seis
variantes. Quedan 125 grupos, 117 bases y ocho variantes: 67 en `201--300` y
58 en `301--400`. El worklist y sus manifiestos actuales están en
[`numerical/manifests/m400_reproduction_worklist_20261102_after_101_200.csv`](numerical/manifests/m400_reproduction_worklist_20261102_after_101_200.csv)
y [`numerical/manifests/m400_pending_batches_after_101_200_20261102/`](numerical/manifests/m400_pending_batches_after_101_200_20261102/).
El informe del lote y el estado JSON están en
[`numerical/validation/m400_batch_101_200_20261102.md`](numerical/validation/m400_batch_101_200_20261102.md)
y [`numerical/validation/m400_campaign_status_20261102_after_101_200.json`](numerical/validation/m400_campaign_status_20261102_after_101_200.json).
El preflight del lote `201--300` encontró 67/67 grupos listos; solo comprobó
la disponibilidad de entradas.

Los certificados completos siguen en el checkout local, no en GitHub. La
reevaluación reutilizó las mallas PARI/GP como subdivisiones y no repitió su
generación ni la búsqueda de parámetros. No verifica de nuevo el resultado de
Platt, las estimaciones analíticas ni la hipótesis global de franja para
`D=3/4`.

## Continuación: cierre numérico del lote 41–100 — 2 de noviembre

Se completaron los 34 grupos de parámetros del rango `41 <= m <= 100` con
reevaluaciones Arb frescas a 256 bits efectivos. El primer proceso terminó 12
grupos y se interrumpió durante `D1_m61_d61`; el directorio de ese intento se
conservó. La ejecución de reanudación cubrió los otros 22, incluido un nuevo
cálculo para m61, y el control de solo lectura pasó para los 22. En el primer
directorio el control imprimió PASS para sus 12 resultados terminados, pero
salió con error al detectar el estado incompleto de m61. No se cuenta ese
intento como aprobado; la ejecución nueva de m61 sí pasó.

El acumulado para los 256 grupos de la tabla es 68 reevaluaciones frescas
(65 bases D=1 y 3 variantes) y 188 pendientes (177 bases y 11 variantes).
Los pendientes se distribuyen en 63 grupos para `101--200`, 67 para
`201--300` y 58 para `301--400`. El worklist anterior se preservó; el estado
actual por grupo está en
[`numerical/manifests/m400_reproduction_worklist_20261102_after_41_100.csv`](numerical/manifests/m400_reproduction_worklist_20261102_after_41_100.csv),
y las listas pendientes están en
[`numerical/manifests/m400_pending_batches_after_41_100_20261102/`](numerical/manifests/m400_pending_batches_after_41_100_20261102/).
El informe de lote y el resumen de campaña están en
[`numerical/validation/m400_batch_41_100_20261102.md`](numerical/validation/m400_batch_41_100_20261102.md)
y [`numerical/validation/m400_campaign_status_20261102_after_41_100.json`](numerical/validation/m400_campaign_status_20261102_after_41_100.json).

Esta etapa reevaluó las regiones numéricas usando las mallas preservadas solo
como subdivisiones. No regeneró las mallas ni repitió la búsqueda de
parámetros, no volvió a verificar el resultado de Platt ni las estimaciones
analíticas, y no elimina la hipótesis global de franja requerida para `D=3/4`.
No se modificaron el manuscrito, sus tablas ni los resultados históricos.

## Publicación de las guías y plan numérico hasta 400 — 2 de noviembre

Se publicaron las guías de C0 y sus registros en el GitHub privado, commit
`9ab2d29a66c362eae807a4f2f88fd6908f936aad`, conservando los 39 archivos de
prueba/configuración y sin tocar el índice Git local. La recepción remota se
comprobó por las huellas Git de los 12 archivos; el registro local está en
`formalization/lean/auditoria_c_0/guide_refresh_20261102/publication.json`.

Se volvió a ejecutar el control de solo lectura del piloto: pasaron las 26
ejecuciones guardadas y los 78 solapamientos. El nuevo
[inventario hasta 400](numerical/manifests/m400_inventory_20261102/summary.json)
comprueba aritmética racional, enumeración de discriminantes y presencia de
archivos, sin reevaluación Arb. Hay 242 casos base D=1 y 14 grupos con
parámetros distintos para D=3/4: 256 grupos, 26 ya reevaluados y 230 pendientes.
La diferencia con las 13 mejoras adicionales sobre la franja se debe a
`d=-111`, que mejora de 0.2728 a 0.2726 una referencia ya inferior a 9/32;
su cap padre es 5/6. El resumen de 149 mejoras no cambia: 135 reutilizaciones
de referencia más 14 variantes, con 93 cotas de franja.

El [plan de cierre](numerical/guide/closure-m400.md) propone generalizar el
ejecutor, comenzar con ocho grupos representativos, completar los lotes,
comprobar las inclusiones y probar un paquete independiente. No se ejecutó
esa campaña, no se modificaron tablas o manuscrito y el material numérico
sigue siendo un índice de revisión, no un paquete autónomo completo.

El plan, los índices numéricos y el inventario se publicaron después en el
GitHub privado, commit `6da1c83e6c4595b50f6e759e6f0208629b0bbdcc`.
Se comprobaron las huellas remotas de los 17 archivos enviados, la rama final
y la privacidad del repositorio. El recibo local está en
`audit/numeric_closure_plan_20261102/publication.json`. Esta publicación es
de documentación e inventarios, no de una campaña numérica nueva.

### Seguimiento: piloto numérico hasta 400 — 2 de noviembre

Se implementó `scripts/run_m400_reproduction.py` y se reevaluaron con Arb,
en carpetas nuevas y a 256 bits, ocho grupos representativos: cinco pares de
referencia D=1 y tres variantes D=3/4. Todos pasaron las regiones numéricas;
el tiempo total de los verificadores fue 1035.3 segundos. El control de solo
lectura [`scripts/check_m400_reproduction.py`](scripts/check_m400_reproduction.py)
comprobó parámetros exactos, cap, márgenes, cobertura en bloques y 161 huellas
de entradas. También se extrajo el paquete local de resultados y el control
pasó desde la copia extraída. El informe y los resultados condensados están en
[`numerical/validation/pilot_m400_closure_20261102.md`](numerical/validation/pilot_m400_closure_20261102.md)
y [`numerical/validation/pilot_m400_results_20261102.json`](numerical/validation/pilot_m400_results_20261102.json).
El paquete íntegro de 11 MB se conserva localmente; no se incluyó en GitHub en
esta actualización por su tamaño y se preparará como parte del paquete final.

El worklist de 256 grupos registra 34 reevaluaciones frescas (31 D=1 y
3 variantes) y 222 pendientes. El preflight encontró las entradas necesarias
para los 222; no ejecutó Arb. El lote pendiente 41--100 contiene 34 grupos y
está listo para comenzar. La versión actual del ejecutor muestrea el RSS cada
0.5 segundos; las primeras ocho ejecuciones ocurrieron antes de incorporar
ese muestreo. Nada de esto vuelve a verificar Platt, las estimaciones
analíticas ni la hipótesis global de franja para D=3/4. No se modificaron el
manuscrito, las tablas ni los resultados históricos.

## Guía de estudio de C0 — 2 de noviembre

Se cotejó la guía española adjunta, fechada el 28 de octubre, con el paquete revisado del día 30. Sus 34 módulos siguen en un orden compatible con todos los imports locales. La [guía de estudio actualizada](formalization/lean/c_0/guide/study-es/main.tex) conserva ese recorrido y precisa las simplificaciones internas, los dominios y los límites del alcance. También se corrigió la guía inglesa: el teorema `manuscriptC0_normalization_from_Lemma47` solo devuelve la expansión con P0=1; el puente integral se localiza en `manuscriptC0FromV_eq_leadingC0`, junto con las declaraciones que insertan P0 y ensamblan la fórmula.

No se modificaron fuentes Lean ni el manifiesto: las 39 huellas de prueba y configuración coinciden. `lake build` volvió a pasar (3648 trabajos, con avisos de estilo preexistentes), al igual que `C0/Audit.lean` y el examen de las 244 declaraciones públicas, con solo `propext`, `Classical.choice` y `Quot.sound`. Ambas guías compilaron con el compilador integrado y se exportaron y revisaron visualmente. El [registro nuevo](formalization/lean/auditoria_c_0/guide_refresh_20261102/report.md) conserva el alcance y los logs. No hubo cálculo intervalar, integración de código externo, cambio del manuscrito ni publicación remota.

## Revisión del suplemento C0 — 30 de octubre

Se cotejaron las fuentes Lean del paquete `formalization/lean/c_0/` con GitHub y se compiló la versión publicada antes de modificarla. Se simplificaron dos módulos sin cambiar enunciados públicos ni hipótesis, se corrigió el objetivo predeterminado de Lake y se prepararon una guía inglesa de tres páginas y un texto de apéndice de una página. La versión revisada compiló con `lake build` (3648 trabajos); las 244 declaraciones públicas auditadas dependen solo de `propext`, `Classical.choice` y `Quot.sound`. Las dependencias están fijadas y sus checkouts limpios.

El [informe](formalization/lean/auditoria_c_0/review_20261030/report.md) conserva logs, hashes, alcance y comandos. La formalización usa la integral definitoria de g_m y la mayorante concreta Omega_m; no se afirma formalizada la evaluación alternativa erf/E1 ni la generalidad arbitraria del lema de mayorantes. El manuscrito principal no se editó.

## Actualización 28 de octubre: piloto numérico `m <= 40` completo

Se completó el piloto de las 26 verificaciones base de `D = 1`: 24 casos se
reevaluaron en carpetas nuevas con el ejecutor
[`scripts/run_m040_numeric_pilot.py`](scripts/run_m040_numeric_pilot.py), y
`m = 4,7` se habían repetido con el flujo integrado de referencia. Los 26
certificados combinados terminaron con `passed_numerical_regions`; ambos
verificadores registraron 256 bits. Las configuraciones exactas coinciden con
el manifiesto, los 78 intervalos de márgenes nuevos e históricos se intersectan
y los conteos de bloques coinciden en los 26 casos.

La revisión final detectó que el ejecutor inicial no persistió el estado
terminal agregado en las 24 carpetas nuevas, pese a que los dos pasos y sus
certificados habían pasado. Se corrigió el ejecutor y se reconciliaron esos
24 archivos de estado a partir de los registros de etapas, los certificados y
las huellas de sus componentes, sin repetir los cálculos. El control de solo
lectura [`scripts/check_m040_numeric_pilot.py`](scripts/check_m040_numeric_pilot.py)
ahora valida esos datos junto con los 78 solapamientos.

El informe con la tabla de márgenes, los enlaces a las salidas y el alcance de
la reevaluación está en
[`numerical/validation/pilot_m040_progress_20261028.md`](numerical/validation/pilot_m040_progress_20261028.md).
El cotejo de las 78 parejas de intervalos queda en
[`numerical/validation/comparison_m040_20261028.csv`](numerical/validation/comparison_m040_20261028.csv).
Dieciocho filas `D = 3/4` quedan cubiertas por inclusión exacta; para las otras
ocho, el par no retenido deja como cota más fuerte `9/32` bajo la hipótesis
global de franja. Esto no completa la auditoría analítica del manuscrito ni
resuelve la trazabilidad del productor histórico. No se regeneraron mallas con
PARI/GP, no se repitió la búsqueda y no se editó el TeX.

El plan de las etapas siguientes está actualizado en
[`numerical/guide/reproduction-plan.md`](numerical/guide/reproduction-plan.md).
El siguiente alcance es la tabla completa `m <= 400`, primero enlazando los
casos de `D = 1` con sus parámetros y entradas exactas y aislando los 13 pares
específicos de `D = 3/4` que no se obtienen por inclusión.

## Organización y reejecución numérica de referencia (28 de octubre)

Se creó [`numerical/README.md`](numerical/README.md) como entrada para la
revisión numérica de las secciones 6 y 7, junto con un mapa de código, una
guía de niveles de evidencia y un plan de reproducción por etapas. El índice
[`numerical/manifests/pilot_m040.csv`](numerical/manifests/pilot_m040.csv)
contiene las 52 filas con `m <= 40` extraídas de `audit/cases.csv`; el archivo
de procedencia añade rutas locales resueltas. En 44 filas marcadas como
pasadas, el certificado y 42 configuraciones tienen rutas locales existentes,
pero el índice no enlaza un manifiesto de productor. Las otras ocho filas
registran `no_screened_pair`. La tabla no se considera reproducida por este
inventario.

El cotejo de caps precisó que estas 52 filas no requieren 52 ejecuciones:
las 18 filas `D = 3/4` que tienen candidato comparten la ruta del certificado
de `D = 1`; las otras ocho son conductores primos y sus pares de `D = 1`
satisfacen `lambda_pair > 9/32`, así que la cota de franja bajo la hipótesis
global es más fuerte. El cálculo racional y sus límites están en
[`numerical/validation/cap_reuse_m040.md`](numerical/validation/cap_reuse_m040.md).

Se ejecutaron en serie las reejecuciones integradas
`runs/m004_numeric_pilot_20261028/` y
`runs/m007_numeric_pilot_20261028/`. Ambas terminaron con
`passed_numerical_regions`, a 256 bits. Los parámetros, márgenes, bloques,
caps y demás campos numéricos comparados coinciden exactamente con las
ejecuciones integradas guardadas del 17 de octubre. El informe es
[`numerical/validation/baseline_replays_20261028.md`](numerical/validation/baseline_replays_20261028.md).
Esto respalda solo esos dos casos y no recertifica la tabla de 242 caracteres.
En el plan `m <= 40`, son dos de las 26 verificaciones base de `D = 1`; quedan
24 por resolver en cuanto a procedencia y reproducir.

No se modificaron fuentes de cálculo, resultados históricos, tablas ni el
manuscrito. No se publicó ni se alteró el remoto. En ese corte, el piloto
general aún estaba pendiente de un ejecutor para configuraciones más allá de
`m4` y `m7`; la actualización al inicio de este archivo registra su cierre y
separa la reevaluación intervalar de la procedencia histórica aún incompleta.

## Diagnóstico ligero de cierre ejecutado

El [informe nuevo](audit/closure_diagnostic_20261023/report.md) recoge controles
exactos, una lectura selectiva y consultas remotas de solo lectura. Las
[observaciones](audit/closure_diagnostic_20261023/observations.json) confirman
484 filas, 242 caracteres, 222 conductores y redondeos coherentes en el adjunto
vigente. Pasaron los 30 controles de geometría; el control general de archivo
terminó con código 1 por la huella complementaria del TeX anterior, después
de aprobar el inventario principal de 2513 archivos. No se cambió esa huella.

Al superponer los cuatro enlaces de reejecución m4/m7 con parámetros y hashes
de resultados coincidentes, quedan **196 filas, 120 caracteres y 124 rutas**
del índice histórico sin productor enlazado. La [lista](audit/closure_diagnostic_20261023/provenance_pending.csv)
no demuestra que los productores no existan en otras carpetas ni que los
resultados sean incorrectos. Los seis informes integrados guardados y sus
inputs/componentes mantienen sus huellas; no se repitieron sus cálculos.

Se comprobó por el conector que el remoto existe y es privado. Su árbol
consultado contiene 314 archivos; solo 47 de las 2513 rutas del inventario
principal están allí. La fuente vigente y el suplemento Lean no están, y el
TeX remoto difiere del adjunto. El [cotejo](audit/closure_diagnostic_20261023/remote_comparison.json)
no es un clon limpio ni determina que todo el archivo histórico deba subirse.
El checkout local sigue sin HEAD; su índice se conservó. Esto actualiza la
incertidumbre anterior sobre existencia/privacidad del remoto, sin dar por
completo el respaldo.

La búsqueda web limitada identificó [arXiv:2610.27343v1](https://arxiv.org/abs/2610.27343v1),
una mención en MathWorld y dos listados de difusión; las URLs, alcance y
clasificación están en [external_followup.json](audit/closure_diagnostic_20261023/external_followup.json).
No se estableció revisión por pares ni una reproducción independiente.
La [matriz por afirmación](audit/closure_diagnostic_20261023/claim_evidence.csv),
las [acciones](audit/closure_diagnostic_20261023/actions.csv) y los
[tres encargos analíticos](audit/closure_diagnostic_20261023/astra_tasks.md)
separan tareas comprobadas de revisión pendiente. No se modificaron TeX,
tablas, fuentes Lean, resultados históricos ni acceso remoto; no hubo nuevas
regiones de funciones L, compilación del adjunto o auditoría matemática completa.

## Confirmación de versión y propuesta de cierre para revista

El nuevo adjunto señalado por el autor el 23-10 es idéntico byte a byte a
la referencia conservada el 22-10. El cotejo y su alcance están en
[latest_version_confirmation_20261023.json](audit/latest_version_confirmation_20261023.json).
No se cambiaron las fuentes históricas ni los manifiestos de resultados.

Se prepararon un [plan inicial de cierre](docs/plan_cierre_publicacion_20261023.md)
y un [prompt de auditoría](docs/prompt_cierre_publicacion_20261023.md), con
prioridades analíticas, numéricas, de código, escritura y acceso a evidencia.
Lean se mantiene como complemento con alcance explícito, sin convertir la
formalización completa en condición automática del envío. No se ejecutaron
nuevos experimentos ni se comprobaron en esta entrega las menciones en internet
o el estado remoto del repositorio. El plan no es una nueva auditoría aprobada.

## Guía de lectura de todo el avance Lean

A petición del autor se preparó
[una guía en PDF](output/pdf/progreso_lean_20261023.pdf), con los seis módulos
completos, explicación de los 68 teoremas, diccionario de Lean, hipótesis
pendientes y herramientas de reproducción. Las fuentes del documento están
en [docs/lean_progress_20261023/](docs/lean_progress_20261023/README.md).
No se añadieron teoremas durante esta entrega; la construcción integral del
flujo anunciada como siguiente etapa todavía no está implementada.

Se repitió la auditoría en
`formalization/lean/verification/progress_document_20261023/`: `passed`,
68 teoremas, compilación sin advertencias y sin axiomas fuera del conjunto
estándar ya registrado. Las fuentes actuales coinciden con las huellas del
informe. Esta comprobación no ejecutó cálculos numéricos ni cerró `lemmabox`.

## Actualización 23 de octubre: conexión de series y partición exterior en Lean

Se añadieron [SeriesBridge.lean](formalization/lean/DirichletHeat/SeriesBridge.lean)
y [ExteriorPartition.lean](formalization/lean/DirichletHeat/ExteriorPartition.lean).
El primero obtiene convergencia real absoluta desde una suma inversa de
normas cuadradas y finitos índices nulos; identifica la parte imaginaria de
un límite de sumas complejas finitas sin suponer sumabilidad compleja
incondicional; extrae dos índices distinguidos y transmite la derivada de
una rama a su altura. El segundo construye la partición desde una involución
de los índices exteriores y la conecta con la geometría del criterio.

La guía es [PART_03B.md](formalization/lean/PART_03B.md), cuya tabla final
identifica los pendientes. La inspección de dependencias está en
[MATHLIB_GAPS.md](formalization/lean/MATHLIB_GAPS.md): el archivo local
`Analysis/Complex/Hadamard.lean` trata tres líneas, no la factorización
necesaria; se encontró la fórmula de Jensen, pero falta desarrollar los
pasos requeridos desde ella. No se afirma una búsqueda exhaustiva.

La auditoría de esta etapa se guarda en
`formalization/lean/verification/part03b_bridge_partition_20261023/`.
La ejecución terminó en `passed`: 68 teoremas auditados, compilación sin
advertencias, fuentes verificadas y sin dependencias axiomáticas fuera de
`propext`, `Classical.choice` y `Quot.sound`.
Los nuevos resultados mantienen como entradas la suma de normas, el límite
complejo, la ecuación dinámica y la conjugación de índices; esos hechos
todavía no se han demostrado para H_t^L. No hay todavía una definición Lean
del flujo del manuscrito. El criterio completo y sus fundamentos analíticos
siguen pendientes; el número de auxiliares no mide su porcentaje de avance.

## Actualización 23 de octubre: contribuciones y velocidad, parte 3a de Lean

Se añadió [ZeroContributions.lean](formalization/lean/DirichletHeat/ZeroContributions.lean),
con dieciocho teoremas auxiliares: identidad de parte imaginaria, signos,
contribuciones distinguidas, comparación de convergencia absoluta con un
mayorante inverso cuadrático, reagrupación sumable por una biyección y
velocidad estricta bajo la descomposición de la dinámica. Se enlazó esta
velocidad con los resultados de contacto simple. La guía es
[PART_03.md](formalization/lean/PART_03.md).

La biblioteca nueva compiló sin advertencias. La auditoría acumulada se
registra en `formalization/lean/verification/part03a_contributions_20261023/`.
La ejecución terminó en `passed`: 47 teoremas auditados, sin pruebas
pendientes ni axiomas locales o dependencias fuera del conjunto estándar.
Las huellas de las fuentes coinciden con el informe de esta ejecución.
El bloque 3 permanece abierto: falta demostrar la convergencia para los ceros
de H_t^L, construir la partición con multiplicidades e identificar la suma
real reagrupada con la ecuación de movimiento del manuscrito. No se ha
supuesto libremente reordenable la serie compleja agrupada de Hadamard.
La eliminación del término del origen también requiere la positividad del
eje imaginario usada por el manuscrito; esa dependencia sigue pendiente.
El criterio completo sigue pendiente.

## Actualización 23 de octubre: contacto simple en Lean

Se añadió [SimpleContact.lean](formalization/lean/DirichletHeat/SimpleContact.lean),
con ocho teoremas auxiliares y aplicaciones. Demuestra que igualdad en el
contacto y menor derivada fuerzan estar por encima en tiempos anteriores;
lo aplica a Y y R_D y contradice una cota local previa. La parte anterior
aporta las derivadas de ambas fronteras. La explicación está en
[PART_02.md](formalization/lean/PART_02.md).

La biblioteca nueva compiló sin advertencias. La auditoría de 29 teoremas,
con versiones fijadas y examen individual de axiomas, se registra en
`formalization/lean/verification/part02_contact_20261023/report.json`.
La auditoría terminó en `passed`: sin pruebas pendientes, axiomas locales ni
dependencias fuera de `propext`, `Classical.choice` y `Quot.sound`.
Esta etapa no construye las ramas de ceros, la desigualdad de velocidad ni
el primer tiempo de contacto; son dependencias explícitas de los bloques
pendientes. El criterio completo sigue sin estar formalizado.

## Actualización: versión identificada por el autor

Después de la auditoría inicial, el autor proporcionó el adjunto que identifica
como la versión actual enviada a arXiv esta semana, con posibles ajustes
posteriores de formato bibliográfico. Se conservó sin cambios en
[audit/submitted_version_20261022/source.txt](audit/submitted_version_20261022/source.txt),
con SHA-256 `6e7f3d80e8629e5a12f33ca3df3bb49691e14683f8e3f272ada97b65f84228ed`.
[manuscript/submission.json](manuscript/submission.json) es su nuevo índice de
referencia. No se ha comprobado la identidad byte a byte con el archivo remoto.

La [comparación registrada](audit/submitted_version_20261022/comparison.json)
con el adjunto revisado el 19-10 confirma igualdad de los 92 bloques de
enunciados/demostraciones, las nueve tablas y el apéndice, ignorando comentarios
y espacios. El cuerpo activo restante solo cambia la afiliación de Cristian,
la desactivación de refcheck y cuatro posiciones de rótulos TikZ. La bibliografía
usa el formato elegido por el autor e incorpora la corrección de Siegel.
Por tanto, no se reabren las pruebas por esos cambios editoriales; se conserva
el alcance y los pendientes de la revisión anterior. Comparar fuentes no
equivale a comprobar de nuevo sus demostraciones.

La identificación de la versión de referencia queda resuelta según la
declaración del autor. El TeX local anterior y sus manifiestos siguen intactos:
sus discrepancias históricas se describen abajo y no se atribuyen al adjunto
nuevo. La siguiente prioridad es enlazar esta versión con la matriz de evidencia
y continuar la revisión matemática y la reproducción pendientes.

## Actualización: primer lema comprobado en Lean

Actualización posterior del mismo día: el autor eligió avanzar hacia la
formalización de `lemmabox` por bloques. Se añadió la geometría de las
fronteras en [BarrierGeometry.lean](formalization/lean/DirichletHeat/BarrierGeometry.lean),
con veinte resultados auxiliares y la conexión con el par conjugado.
La guía de revisión es [PART_01.md](formalization/lean/PART_01.md) y el plan
completo está en [LEMMABOX_PLAN.md](formalization/lean/LEMMABOX_PLAN.md).
El informe nuevo se guarda en
`formalization/lean/verification/part01_geometry_20261022/report.json`.
La ejecución terminó en `passed`: 21 teoremas auditados, compilación sin
advertencias y únicamente los axiomas estándar `propext`, `Classical.choice`
y `Quot.sound`. Se conservó el informe anterior del primer lema.
El criterio completo y sus dependencias analíticas siguen pendientes.
Los párrafos siguientes conservan el registro de la primera etapa.

## Actualización 27 de octubre: subsección de $C_0^{(m)}$ en Lean

Por indicación del autor, el trabajo Lean se enfoca ahora en la Proposición
4.8 y el Remark 4.2 de la subsección del coeficiente principal. En
[Prop48Remark42.lean](formalization/lean/C0/Prop48Remark42.lean) se
parameteriza la integral de contorno con la orientación del manuscrito y,
bajo la ley de traslación del núcleo, se prueba
$\mathcal J_m(\delta+m)=(-1)^m\mathcal J_m(\delta)$. Con la representación
de Lemma 4.7 usada como definición de $C_0^{(m)}$, se obtiene la consecuencia
para $N=mk$, $k\ge0$. También se verifica la división algebraica que da el
cociente de Proposition 4.8 y su combinación con esa normalización.

La compilación directa `lake env lean C0/Prop48Remark42.lean` terminó sin
errores ni advertencias. `#print axioms` reporta solo
`propext`, `Classical.choice` y `Quot.sound`. La explicación con código,
correspondencia y límites está en
[C0_paso02_prop48_remark42.tex](formalization/lean/docs/C0_paso02_prop48_remark42.tex),
compilada con el editor integrado. El plan general actualizado está en
[C0_subsection_plan.tex](formalization/lean/docs/C0_subsection_plan.tex).
El comando, salida, versión y huella de la fuente están en el
[informe de compilación](formalization/lean/verification/c0_prop48_remark42_20261027/report.md).

Esto todavía no es una formalización completa de Proposition 4.8: la
identidad $(1-\rho)\mathcal J=\mathcal R-\rho\mathcal K$ entra como hipótesis.
En ese momento faltaban la deformación de contorno y sus residuos, la
identidad finita de Fourier para $W^L$, y la integral gaussiana orientada;
las últimas etapas se formalizaron después, como se registra abajo. La
deformación de contorno, sus residuos y la continuación analítica en los
puntos resonantes siguen pendientes. La combinación del kernel con la suma
finita se probó luego bajo una hipótesis de no polo explícita. La
integrabilidad del núcleo cotangente en `contourJ` tampoco se ha demostrado:
allí el núcleo sigue siendo una función abstracta.
No se modificó el manuscrito ni se ejecutó el verificador general, que no
incluye este módulo separado.

## Continuación 27 de octubre: identidad polinómica para la expansión de Fourier

En [FiniteFourier.lean](formalization/lean/C0/FiniteFourier.lean) se probó
para todo $n>0$ la identidad
$(z^n-1)(z+1)=2(z-1)\sum_{r=0}^n\beta_{n,r}z^r$, con pesos $1/2$ en los
extremos y $1$ en el interior. El caso $n=4m$ es el paso polinómico usado
antes de obtener la expansión finita de $W^L$. La compilación directa
`lake env lean C0/FiniteFourier.lean` terminó sin errores ni advertencias;
los tres informes `#print axioms` reportan solo axiomas estándar. No hay
`sorry`, `admit` ni declaraciones de axiomas locales. La explicación fue
compilada en
[C0_paso03_identidad_polinomica.tex](formalization/lean/docs/C0_paso03_identidad_polinomica.tex).
El comando, las versiones y la huella están en el
[informe de compilación](formalization/lean/verification/c0_finite_fourier_20261027/report.md).

Esta etapa aún no define $\mathcal G_m,\mathcal T_m,\mathcal K_m$ ni prueba
la identidad de Fourier para el núcleo cotangente: faltan la fórmula de
$\cot$ en términos exponenciales, el manejo de sus polos y la reordenación
de las sumas finitas. Por tanto, el avance añade un lema algebraico auxiliar,
no cierra la Proposición 4.8.

Se creó [formalization/lean/](formalization/lean/README.md) con Lean 4.34.1 y
mathlib fijado a `d13f23b723b8a846827a245b89c10fc7d3f11612`; las nueve
dependencias quedaron registradas en `lake-manifest.json`. El inventario
inicial sin archivos Lean que aparece en `observations.json` describe el
estado anterior a esta tarea adicional del mismo día.

Se documentaron [ocho candidatos](formalization/lean/CANDIDATES.md) y se
terminó únicamente el primero: la contribución no negativa de un par
conjugado en la prueba de `lemmabox`, líneas 985–1003 de la nueva referencia.
El teorema es `DirichletHeat.conjugatePairContribution_nonneg`, con Y>0,
x distinto de xk y yk²<(x-xk)²+Y² como hipótesis explícitas.

El [informe final](formalization/lean/verification/final/report.json) registra
compilación aprobada, fuentes de dependencias sin modificaciones, ausencia
de pruebas pendientes o axiomas locales y la salida de `#print axioms`:
`propext`, `Classical.choice`, `Quot.sound`. La biblioteca final compila sin
advertencias. No se formalizaron el criterio entero, la dinámica, la suma
infinita ni las verificaciones numéricas. No se avanzó al segundo candidato.

## Objetivo y alcance de esta auditoría

El objetivo principal es obtener cotas superiores explícitas para la constante
generalizada de de Bruijn–Newman de funciones L asociadas a caracteres reales
primitivos. El trabajo existente combina una aproximación efectiva del flujo
de calor, un criterio de regiones libres de ceros y verificaciones finitas con
aritmética de intervalos. La prioridad es cerrar la correspondencia entre esa
demostración, la versión del artículo y los cálculos que respaldan sus tablas.

Fuente de referencia: [versión identificada por el autor](audit/submitted_version_20261022/source.txt).
La auditoría inicial usó el [manuscrito local](manuscript/Main_derivatives_interpolation.tex),
etiquetas `MT`, `lemmabox`, `EffectiveRSa`, `Distributionzero`;
[tabla retenida](tables/retained_pairs_D1_D34.csv);
[mapa de programas](docs/program-map.md).

Esta es una auditoría del estado del proyecto, con lectura de pruebas y de
informes anteriores, controles exactos y comprobaciones ligeras nuevas. No es
una nueva validación completa de todas las demostraciones ni una repetición
intervalar de los 242 caracteres. Las auditorías anteriores conservan su fecha,
fuente y alcance; sus conclusiones no se transfieren automáticamente a otra
versión del manuscrito.

## Versiones y mapa de archivos

| Archivo o directorio | Papel y limitación |
| --- | --- |
| `manuscript/submission.json` | Índice nuevo del adjunto identificado por el autor como la versión enviada, con posibles cambios de formato bibliográfico. |
| `audit/submitted_version_20261022/source.txt` | Copia exacta del nuevo adjunto; referencia para las tareas posteriores. No sustituye un manuscrito anterior. |
| `manuscript/Main_derivatives_interpolation.tex` | TeX señalado por `current.json`, 7790 líneas. No se ha identificado aquí como la copia exacta enviada a arXiv. |
| `manuscript/Main.tex` | Instantánea original del inventario. Conservarla. |
| `manuscript/setup.tex`, `manuscript/img/` | Dependencias del manuscrito. Las diez figuras referenciadas existen. |
| `src/verification/` | Implementación mantenida de errores AB/C, derivadas, geometría, Taylor, región (a) y composición. |
| `src/reference_snapshot/` | Programas conservados. Las regiones (b),(c) del flujo integrado todavía ejecutan una copia preservada. |
| `historical/workspace/`, `manifests/`, `audit/cases.json` | Evidencia histórica, huellas e índice por caso; no modificar sus registros para resolver discrepancias. |
| `runs/` | Reejecuciones independientes, con sus entradas y fuentes congeladas. |
| `tables/retained_pairs_D1_D34.csv` | Selección de resultados por carácter y cap, incluidos pares específicos de D. |
| `tables/certified_pairs_m400_historical.csv` | Tabla histórica de 726 filas y tres caps; no es la tabla actual de dos caps. |
| `docs/audit-status.md` | Historial de once etapas. Los pendientes de una etapa pueden haber sido resueltos después. |
| `audit/research_status_20261022/` | Comandos, registros y observaciones de esta auditoría. |
| `formalization/lean/` | Suplemento con un lema auxiliar verificado, versiones fijadas y registro de axiomas. |

El espacio de trabajo superior conserva otras versiones y experimentos. En
particular, `../codigosfinales2/` contiene búsquedas y productores históricos;
`../revision_*/` contiene revisiones fechadas, y
`../experimentos_C0_crecimiento/` contiene una línea exploratoria separada.
La palabra «final» en un nombre no determina cuál es la fuente aprobada.

### Discrepancia de versión que sigue abierta

- SHA-256 actual del TeX señalado:
  `b562a8c9987727880d3b5c956ec8aa8277239fd76897e3d551f6c48903e38ee9`.
- SHA-256 guardado en `manuscript/current.json`:
  `38e5d91d731875bc182cbee97c9e70a9df73691ec3b64642d2e2a3bce52549d0`.
- La revisión pre-arXiv del 19 de octubre examinó un adjunto distinto, de hash
  `a51bb4a549024f5f317110539b4e3ba7550cc846863b0633c73e23180cbd3274`;
  véase su [informe](audit/prearxiv_d7a033e6_20261019/report.md).

Dos manifiestos complementarios también esperan otra huella del TeX.
Cambiar una huella sin comparar las versiones no resuelve la correspondencia
matemática. No se actualizaron estos registros en esta auditoría.

## Qué resultados existen y con qué respaldo

### Resultados analíticos con demostración en el manuscrito

| Resultado | Fuente exacta | Estado de revisión |
| --- | --- | --- |
| Identidad entre H_0 y la función completada, simetrías y ecuación del calor | `H_tz`, `Phi_L`, `eq:theta_transform_L`, `eq:Phi_decay_L`, sección 2 | Hay demostración escrita. La revisión del 19-10 describe su lectura en el adjunto indicado; no es una formalización. |
| Dinámica de ceros simples y expansión local mediante Hermite | Proposición `Dynz`, ecuación `bifurcacion` | Hay demostración escrita con crecimiento y producto de Hadamard. Es una dependencia del criterio central. |
| Criterio de regiones libres de ceros e implicación Lambda <= t0+y0²/2 | Lema `lemmabox`, corolario `cor:upperbound` | Prueba analítica escrita; requiere franja inicial y positividad del eje imaginario en el rango declarado. Conviene una revisión final independiente de esta cadena. |
| Fórmula por ramas de C0, continuación en resonancias y cota uniforme | `eq:C0_J_direct`, `eq:C0_uniform_best`, `eq:C0_uniform_log`, `eq:C0_400k_universal` | La cota 3.33 sqrt(m) para 3<=m<=400000 procede de una prueba analítica, no de maximizar muestras. Revisión local: `docs/formula-audit-integral-remainder.md`. |
| Aproximación efectiva de Riemann–Siegel y control de errores | `EffectiveRSa`, `thm:Cjk_bound`, `thm:RSJk_bound`, `prop:RtN_rigorous`; notas AB/C, Stirling y resto integral | Hay pruebas y auditorías locales documentadas. Las cotas auxiliares publicadas de Arias de Reyna son entradas bibliográficas; los puntos de control no prueban por sí solos las desigualdades uniformes. |
| Localización, simplicidad a gran altura y fórmula de conteo para t>0 | `Distributionzero`, `PreAsymp`, `lem:Mtbehavior`, sección 8 | La versión local contiene una prueba completa en el sentido de que no deja una subsección vacía. C y c son cualitativos, no umbrales numéricos calculados. Requiere revisión de la uniformidad y del argumento de conteo. |

No se encontró en esta auditoría una nueva contradicción matemática que refute
estos enunciados. Eso no equivale a afirmar que toda la cadena haya quedado
comprobada independientemente. Las antiguas observaciones de «sección 8
inacabada» pertenecen a versiones anteriores: por ejemplo,
`../revision_m400_20261014/README.md`. Las correcciones posteriores están
explicadas en `../revision_distribucion_20261015/Notas_cierre_Distributionzero.md`
y en la prueba local actual.

La prueba de `finitezeros` ya distingue 0<t<=1/2 de t>1/2 y restringe el
conductor a 3<=m<=400000. No debe reabrirse el diagnóstico antiguo de una
transferencia informal desde zeta sin leer esa versión.

### Resultados asistidos por verificación numérica

El manuscrito afirma la cota incondicional uniforme

> Lambda_L <= 953/3200 = 0.2978125 para los 242 caracteres reales primitivos
> de conductor entre 3 y 400, con cotas individuales más fuertes.

Es un resultado presentado con demostración asistida por intervalos. Su
validación requiere tanto las entradas analíticas como la corrección y
cobertura de los verificadores; no basta con leer los valores de una tabla.

La comprobación exacta nueva de [observations.json](audit/research_status_20261022/observations.json)
confirma:

- 484 filas, 242 caracteres y 222 conductores; la enumeración independiente
  de discriminantes fundamentales coincide.
- 242 filas D=1 con verificaciones declaradas y 149 filas mejorantes D=3/4;
  las otras 93 conservan la cota de franja.
- Los pares D=1 tienen mínimo 1139/5000 y máximo 953/3200.
- Las 484 filas del apéndice usan los pares de referencia D=1 y tienen los
  redondeos indicados. Estos pares dan 136 mejoras sobre 9/32.
  Las 149 mejoras usan también elecciones específicas de D; son comparaciones
  diferentes, no un desacuerdo entre tablas.

La evidencia intervalar reejecutada que está mejor documentada corresponde
a dos caracteres:

| Carácter | Cota del par | Evidencia de la reejecución del 19-10 |
| --- | --- | --- |
| (m,d)=(4,-4) | 13/50 = 0.26 | `runs/m004_prearxiv_d7a033e6_20261019/combined_certificate.json`, 66 bloques finitos, 256 bits efectivos. |
| (m,d)=(7,-7) | 28097/100000 = 0.28097 | `runs/m007_prearxiv_d7a033e6_20261019/combined_certificate.json`, 53 bloques finitos, 256 bits efectivos; región (a) heredada por inclusión de una caja padre. |

En ambos casos se recalcularon valores, errores, contornos, celdas temporales,
lado izquierdo completo, bloques y cola; se reutilizaron las mallas GP, no sus
valores de función. Estas son ejecuciones anteriores: no se repitieron hoy.
En esta auditoría se comprobaron las huellas de componentes y entradas de
los seis resultados integrados guardados, sin desacuerdos. Esos seis registros
siguen correspondiendo solamente a m=4 y m=7.

### Hipótesis y entradas externas

- D=1 usa la franja crítica clásica. Todo resultado con D<1 asume la franja
  global correspondiente de H_0; los cálculos no la demuestran. Las referencias
  recientes citadas para D=3/4 no se validaron independientemente aquí.
- Platt es una entrada externa de verificación hasta altura finita para H_0,
  no una prueba global de GRH ni una verificación directa de H_t para t>0.
- La altura del Platt publicado distingue paridad del **módulo**. La paridad
  del carácter sigue entrando por separado en Gamma. Fuente local del cotejo:
  `../revision_paso08b_Platt_publicado/LEEME.txt` y su `audit.json`.
- Las afirmaciones bibliográficas conservan sus fuentes en
  `audit/formulas/integral_remainder/review.json` y en el informe pre-arXiv.
  Falta localizar la página/ecuación exacta en el texto original de Siegel de
  1943; la normalización fue contrastada antes con otra fuente primaria.

### Heurísticas, conjeturas y experimentos

| Línea | Evidencia existente | Qué no se ha demostrado |
| --- | --- | --- |
| Escala t0 ~ C/log X y ejemplo de aumentar la altura | Remark posterior a `Distributionzero` | No da una altura necesaria o suficiente ni un valor efectivo universal de C. |
| Crecimiento del máximo de abs(C0) con m | `../experimentos_C0_crecimiento/LEEME.md`, `casos_dirigidos/LEEME.md`, scripts WL y JSON | La escala m^(1/4) y la posible cota O_epsilon(m^(1/4+epsilon)) son exploratorias. No se puede sustituir con ellas la mayorante demostrada. |
| Búsqueda amplia de parámetros hasta conductor 400000 | `../codigosfinales2/README.md`, `02_screen_parameters_all.py`, salidas de cribado | Un cribado flotante no da una cota de Lambda. El propio README registra que el candidato m=399768 falla una desigualdad posterior del lado izquierdo. |
| Ceros no reales y retroceso hacia colisiones | Copias recuperadas de `/tmp` en `audit/research_status_20261022/exploratory_snapshot/` | No hay un registro persistente del resultado del barrido anterior. Sus fuentes se conservaron, sin reejecutarlas; no hay cota inferior positiva de Lambda ni una búsqueda exhaustiva. |

Para un par muy aislado, d²≈8(t-t_c) puede servir como estimador de colisión;
los demás ceros aportan términos que no se pueden omitir en un teorema global.
Un candidato exigiría comprobar H=0 y derivada_x H=0 con error controlado.
Esta línea queda después de terminar la reproducción del artículo actual.

## Bloqueos y trabajo pendiente

1. **Correspondencia de versiones.** El autor ya identificó una referencia y
   quedó congelada en el nuevo índice. Falta enlazarla con el conjunto de
   evidencia y decidir explícitamente cómo mantener el TeX de trabajo anterior.
   Sus controles de huella históricos no se actualizaron silenciosamente.
2. **Procedencia histórica parcial.** El índice original conserva filas
   aprobadas sin manifiesto productor enlazado. Las reevaluaciones frescas de
   los 256 grupos aportan entradas y fuentes congeladas para la evidencia nueva,
   pero no reconstruyen qué productor histórico generó cada malla original.
   Esa distinción sigue limitando cualquier afirmación de reproducción exacta
   del productor histórico; véanse `audit/cases.json` y `docs/audit-status.md`.
3. **Paquete portable pendiente.** El ejecutor general reevaluó los 256 grupos
   hasta `m <= 400`, pero los certificados y entradas completas siguen en el
   checkout del autor. Falta preparar una distribución autocontenida y probarla
   desde un entorno limpio. El verificador integrado de referencia continúa
   cubriendo m4 y m7; las corridas generales usan
   `scripts/run_m400_reproduction.py`.
4. **Código de búsqueda general.** La selección antigua de alturas en
   `src/reference_snapshot/01_select_all_X.py` y `05_plot_diagnostics.py`
   usa paridad del carácter. Es inocua para las alturas tabuladas con m<=400,
   pero debe corregirse en una implementación mantenida y comprobarse antes
   de ampliar el rango. Conservar las fuentes históricas.
5. **Revisión analítica final.** Cerrar el cotejo de la fuente elegida con los
   informes de fórmulas, revisar el criterio de primer cruce y su lista de
   dependencias, y revisar la uniformidad del conteo de sección 8. Esto es una
   tarea de validación matemática, no una laguna demostrada por los hashes.
6. **Bibliografía del TeX local anterior.** La entrada `Siegel` de ese TeX
   conserva fascículo 1 y DOI `10.2307/1969077`. El informe del 19-10 registra
   la corrección a fascículo 2 y DOI `10.2307/1968761`. Revisar esa corrección
   al sincronizar una futura copia de trabajo. El adjunto nuevo ya contiene
   esa corrección; no se modificaron los manuscritos anteriores.
7. **Git y almacenamiento.** El Git local conserva muchos archivos
   preparados y sin seguimiento, y carece de un commit HEAD; el índice local no
   se modificó durante la campaña. Se comprobó que el repositorio remoto privado
   mantiene la rama `main`; allí se publicaron guías, manifiestos e informes,
   pero no los directorios completos de corrida ni los certificados. Las notas
   de `docs/storage-status.md` no sustituyen una prueba de clon limpio que
   recupere toda la evidencia necesaria.

La verificación real de una función L con M variable sigue pendiente de prueba
completa. Los controles geométricos ya existen y todos los 255 conjuntos de
parámetros enlazados por el inventario tienen M constante en sus cajas
(253 con 3989 y dos con 3988). Por ello, el caso variable es necesario para
validar esa capacidad general del programa, no una condición adicional que
deba imponerse retroactivamente a cada fila fija del artículo.

## Comprobaciones ejecutadas el 22-10-2026

Los comandos y códigos de salida están en
[commands.json](audit/research_status_20261022/commands.json).

| Comprobación | Resultado y alcance |
| --- | --- |
| `scripts/check_archive.py` | El inventario principal comprobó 2513 archivos y 484 filas sin errores. El comando completo terminó con código 1 por la huella complementaria del TeX. |
| `scripts/audit_region_a_integration.py --output <ruta-nueva>` | Pasaron 30 controles de geometría, cobertura y rechazo de un contorno con un cero interior. No ejecuta nuevas regiones de funciones L. |
| `scripts/audit_stirling_rtn.py --output <ruta-nueva>` | Código 1 en `current_manuscript_unchanged`. No se presenta como auditoría aprobada. |
| `scripts/audit_integral_remainder.py --output <ruta-nueva>` | Código 1 en `current_manuscript_matches_pointer`. No se presenta como auditoría aprobada. |
| `audit/research_status_20261022/collect_observations.py` | Aritmética exacta, discriminantes, tabla TeX, manifiestos complementarios y huellas de resultados guardados; informe en `observations.json`. |

La inspección estática del TeX local no encontró referencias sin etiqueta,
etiquetas duplicadas ni claves bibliográficas ausentes. No se compiló hoy.
No se reejecutaron AB/C/derivadas con sus salidas predeterminadas porque esos
scripts sobrescriben informes anteriores. No se repitieron todas las regiones,
las búsquedas, las figuras ni los experimentos WL. No se hicieron envíos remotos.

## Plan de 14 días: 23 de octubre a 5 de noviembre de 2026

### Objetivo 1 — Congelar una versión matemática y su índice de evidencia

**23–26 de octubre.** Comparar el TeX local, la fuente aprobada del envío y la
fuente de la última auditoría; registrar qué cambios afectan fórmulas,
hipótesis, bibliografía o solo prosa. Después de ese cotejo, crear un manifiesto
de versión nuevo y actualizar explícitamente el puntero vigente. Mantener los
manifiestos históricos y sus fuentes.

La identificación, congelación y comparación con la revisión del 19-10 ya se
hicieron el 22-10; quedan la matriz de evidencia y la decisión sobre la copia
de trabajo local. No se necesita repetir la comparación por el cambio de estilo
de la bibliografía.

**Terminado cuando:** cada afirmación principal de la versión elegida enlaza
su prueba y cada fila numérica enlaza configuración, fuentes, dominios y salida;
hay una lista explícita de los enlaces que aún faltan. No se exige falsear un
control histórico de «sin cambios» para aceptar una versión nueva.

### Objetivo 2 — Cerrar la revisión del criterio central

**27–30 de octubre.** Revisar `lemmabox` con sus hipótesis exactas, el primer
tiempo de contacto, ceros múltiples, contribuciones conjugadas y uso de Platt
en la positividad. Dibujar una dependencia explícita con `Dynz`, `dBru` y
`lem:positive_imaginary_axis`; comprobar que no se usa un resultado posterior
cuya prueba dependa del mismo criterio. Registrar por separado las cuestiones
de uniformidad de `Distributionzero` que aún necesiten una lectura adicional.

**Terminado cuando:** hay una nota corta por paso delicado, con referencia a
la versión congelada y decisión «justificado», «requiere modificación» o
«requiere fuente externa». La formalización auxiliar descrita abajo puede
acompañar esta revisión; no sustituye el criterio entero.

### Objetivo 3 — Ampliar la reproducción con una selección representativa

**31 de octubre–5 de noviembre.** Preparar un flujo por configuración explícita,
sin salidas globales mutables. Reejecutar una selección inicial: los dos signos
de conductor 8, un par específico de D para d=365 y el caso d=-395 con M=3988.
Si el presupuesto de tiempo obliga a reducirla, conservar los intentos y sus
estados y priorizar d=365 y d=-395. Usar m4/m7 como regresiones solo después
de un cambio de código que lo justifique. Planificar el resto de caracteres
con tiempos medidos y un índice de cobertura; no declarar la tabla completa
reproducida al acabar la selección.

**Terminado cuando:** la selección elegida tiene fuentes e inputs congelados,
precisión efectiva, todas las regiones o fallo explícito, y un informe portable.
El flujo se ensaya desde un directorio limpio sin depender de rutas originales.

## Una prueba para revisar y un primer resultado Lean

La prueba prioritaria es **el lema `lemmabox`**: convierte las estimaciones
numéricas en una cota para Lambda. La fuente es el bloque de ese lema en el
TeX vigente; los informes de región (a) solo comprueban sus hipótesis numéricas.

En la auditoría inicial no existía un proyecto Lean. Tras la petición posterior
del autor se creó en `formalization/lean/` y se compiló el primer resultado:
la identidad e inequación
algebraica que controla un par de ceros conjugados en esa prueba. Para reales
a,Y,v, con a distinto de cero e Y>0:

```text
(Y-v)/(a²+(Y-v)²) + (Y+v)/(a²+(Y+v)²)
  = 2Y(a²+Y²-v²) / ((a²+(Y-v)²)(a²+(Y+v)²)).
```

Si además v²<=a²+Y², la expresión es no negativa. La versión Lean conserva
la hipótesis estricta de cuadrados usada en el manuscrito y escribe a=x-xk,
v=yk. Las hipótesis garantizan denominadores positivos. La prueba usa
`field_simp`, `ring` y reglas de orden; no presupone el criterio completo.
La correspondencia exacta y los límites de lo verificado están en
`formalization/lean/README.md`. La variante con desigualdad débil de cuadrados
no se añadió como un segundo resultado.

## Automatizaciones útiles

- Añadir rutas de salida nuevas y rechazo de sobrescritura a los auditores
  AB/C/derivadas; preservar sus informes existentes.
- Generar una matriz por `(m,d,D)` con versión de prueba, configuración,
  productor, dependencias de inclusión y resultados (a)/(b)/(c).
- Separar estados `screened`, `interval_passed`, `coverage_checked`,
  `inconclusive` y `failed`; no usar un solo booleano para todo.
- Mantener un planificador secuencial con límites, tiempos y reanudación
  explícita por etapas para la reproducción restante.
- Regenerar tablas y figuras desde una selección congelada y comprobar sus
  parámetros. Guardar las gráficas diagnósticas como tales.
- Detectar referencias a rutas absolutas y archivos externos antes de probar
  el paquete limpio. Registrar versiones reales de Python, Flint y PARI/GP.

## Primera tarea recomendada

**Enlazar la versión de referencia ya congelada con la matriz de evidencia y
revisar las dependencias del lema `lemmabox`.** La identificación del texto y la
comparación de sus bloques matemáticos ya se completaron con el nuevo adjunto.
Los fallos de huella de la copia local anterior se conservan como historia de
esa copia. Las búsquedas de parámetros y de colisiones siguen después del cierre
de la investigación existente.

## Continuación 27 de octubre: identidad de Fourier finita de $W^L$ en Lean

Se amplió `formalization/lean/C0/FiniteFourier.lean` para formalizar el paso
finito de la demostración de la Proposición 4.8. El teorema
`exponentialKernel_fourier_identity` demuestra, para $m>0$ y cada punto $x$
que evita los polos de los términos cotangentes,
\[
 \frac{(e^{4\pi i x}-1)W^L(x)}{2\pi i}
 =\frac1{2m}\sum_{r=0}^{4m}\beta_r e^{\pi i r x/m}\mathcal G_m(r).
\]
La prueba usa la periodicidad de $z_k^{4m}$, la identidad exponencial de la
cotangente, el polinomio con medios pesos en los extremos, y el intercambio
de dos sumas finitas. No requiere propiedades aritméticas del carácter para
esta identidad.

La hipótesis de no polo está explícita como
`saddleExponential m x k ≠ 1` para todo $1\le k\le2m$. No se afirma la
identidad en los polos ni se demuestra que un contorno particular los evite.
La prueba no cubre la deformación de contorno, los residuos ni la integral
gaussiana que producen $\mathcal K_m$; por tanto, no formaliza la Proposición
4.8 completa. Tampoco se implementaron aún las identidades de periodicidad y
paridad de $\mathcal G_m$ que aparecen después en esa subsección.

La compilación directa `lake env lean C0/FiniteFourier.lean` terminó sin
errores ni advertencias. Los informes `#print axioms` de los resultados nuevos
incluyen únicamente `propext`, `Classical.choice` y `Quot.sound`; no hay
`sorry`, `admit` ni axiomas locales. La explicación está en
`formalization/lean/docs/C0_paso04_fourier_kernel.tex` y la salida, versiones
y huellas en `formalization/lean/verification/c0_fourier_kernel_20261027/report.md`.

## Continuación 27 de octubre: integral gaussiana orientada en Lean

En `formalization/lean/C0/Prop48Remark42.lean` se añadió la definición de
`orientedGaussianIntegral` y se probaron `lineDirection_sq`,
`lineGaussian_eq_real_gaussian`, `lineGaussian_integral` y
`orientedGaussianIntegral_value`. Para $m>0$, la parametrización
$x=\delta+e^{i\pi/4}u$, con orientación de $u=+\infty$ a $u=-\infty$,
reduce la integral a la gaussiana real con parámetro $2\pi/m$ y da
\[
 \int_{\swarrow\delta} E_\delta(x)\,dx
 =-e^{i\pi/4}\sqrt{m/2}.
\]
El signo menos proviene de la orientación invertida; el valor positivo
$\sqrt{m/2}$ es la integral con parámetro creciente.

`lake env lean C0/Prop48Remark42.lean` terminó sin errores ni advertencias.
Los cuatro informes `#print axioms` nuevos reportan solo
`propext`, `Classical.choice` y `Quot.sound`. El resultado está explicado en
`formalization/lean/docs/C0_paso05_gaussian_integral.tex` y su reporte con la
huella de fuente está en
`formalization/lean/verification/c0_gaussian_integral_20261027/report.md`.
Esta prueba cubre el modo gaussiano sin fase lineal.

## Continuación 27 de octubre: modos gaussianos con fase en Lean

En el mismo módulo se añadió `lineGaussianMode_integral`, que evalúa para
$m>0$, todo entero $r\ge0$ y todo $\delta\in\mathbb C$ la integral real
parametrizada del modo:
\[
\int_{\mathbb R}e^{-2\pi u^2/m}
 e^{\pi i r(\delta+e^{i\pi/4}u)/m}\,du
=\sqrt{m/2}\,e^{\pi i r\delta/m-\pi i r^2/(8m)}.
\]
`orientedGaussianModeIntegral_value` añade la jacobiana y la orientación del
contorno, produciendo el factor $-e^{i\pi/4}\sqrt{m/2}$. La prueba usa
`integral_cexp_quadratic` de mathlib, con parte real negativa explícita para
el coeficiente cuadrático, y reduce el término constante mediante completar
el cuadrado.

La compilación directa `lake env lean C0/Prop48Remark42.lean` terminó sin
errores ni advertencias. Los dos nuevos `#print axioms` muestran solo
`propext`, `Classical.choice` y `Quot.sound`; no hay `sorry`, `admit` ni
axiomas locales en el módulo. La nota con las fórmulas y la interpretación
está en `formalization/lean/docs/C0_paso06_gaussian_modes.tex`, y el comando,
las versiones y la huella de fuente están en
`formalization/lean/verification/c0_gaussian_modes_20261027/report.md`.

Esta etapa calcula cada modo por separado. Todavía falta integrar la identidad
finita del núcleo bajo el signo integral con sus hipótesis de integrabilidad y
ausencia de polos, así como la traslación del contorno, los residuos y la
continuación en resonancias. Por ello aún no prueba la identidad de contorno
de Proposition 4.8 ni esa proposición completa.

## Continuación 27 de octubre: puente de la identidad de Fourier a la integral

Se agregó `formalization/lean/C0/GaussianFourierSum.lean` al objetivo Lean
separado `C0`. Primero se integró la suma finita de los modos gaussianos y se
comprobó su normalización: con la orientación del manuscrito da exactamente
$-\mathcal K_m$. Después se definió el integrando real parametrizado
\[
 e^{-2\pi u^2/m}\,
 \frac{(e^{4\pi i x(u)}-1)W^L(x(u))}{2\pi i},
 \qquad x(u)=\delta+e^{i\pi/4}u.
\]
Usando `exponentialKernel_fourier_identity`, se prueba su igualdad puntual
con $1/(2m)$ veces la suma finita. Bajo la hipótesis explícita de que
`saddleExponential ... ≠ 1` para todos los índices y todos los $u$, esa misma
igualdad transfiere la integrabilidad de los modos al integrando cotangente.
Se concluye que su integral orientada es $-\mathcal K_m$.

La compilación conjunta `lake build C0` terminó con código 0 y construyó
el objetivo independiente completo (3587 trabajos). `#print axioms` de los
dos teoremas nuevos reportó únicamente `propext`, `Classical.choice` y
`Quot.sound`. No aparecen `sorry`, `admit` ni axiomas locales en el módulo.
El informe, la huella de la fuente y el comando están en
[`formalization/lean/verification/c0_kernel_integral_bridge_20261027/report.md`](formalization/lean/verification/c0_kernel_integral_bridge_20261027/report.md).
La nota explicativa compiló correctamente con el editor integrado:
[`C0_paso08_puente_kernel_integral.tex`](formalization/lean/docs/C0_paso08_puente_kernel_integral.tex).

La primera versión de este paso dejaba la condición de no polo como hipótesis.
La continuación de la formalización, registrada abajo, ya la deriva de
$M<\delta<M+1$ y prueba el resultado para cada rama no resonante. Aún no
traslada el contorno ni calcula los residuos, por lo que la fórmula cerrada de
Proposition 4.8 y la continuación en resonancias siguen pendientes. El archivo
del manuscrito no se modificó. `lake build C0` compila el suplemento, pero no
es el verificador general `verify.py` del proyecto.

### Continuación 27 de octubre: no hay polos en una rama fija

En `formalization/lean/C0/GaussianFourierSum.lean` se añadió el argumento que
cierra la hipótesis de no polo. Si el exponencial de un denominador
cotangente vale $1$, su retícula de períodos fuerza que el punto de la recta
sea real. Como la dirección de la recta tiene parte imaginaria no nula, esto
solo puede suceder en el cruce $u=0$, y entonces el cruce real sería entero.
El lema de que un número entre enteros consecutivos no es entero excluye ese
caso cuando $M<\delta<M+1$.

Por tanto, `orientedCotangentKernelIntegral_eq_negK_of_branch` prueba que el
integrando cotangente ponderado es integrable y que su integral orientada es
$-\mathcal K_m$ en cada rama fija no resonante. `lake build C0` terminó con
código 0 (3587 trabajos); `#print axioms` reporta solo
`propext`, `Classical.choice` y `Quot.sound`, y el módulo no contiene
`sorry`, `admit` ni axiomas locales. El informe con la huella de fuente está
en `formalization/lean/verification/c0_kernel_integral_bridge_20261027/report.md`.
La traslación del contorno y el cálculo de residuos son ahora el siguiente
paso; todavía no se ha formalizado la fórmula cerrada ni la continuación en
resonancias.

### Continuación 27 de octubre: cotas del cociente exponencial de cotangente

En `formalization/lean/C0/ContourShiftAlgebra.lean` se añadieron dos lemas
auxiliares para avanzar en la cota del núcleo sin peso. El primero,
`exp_cotangent_ratio_norm_le`, demuestra
`‖(q+1)/(1-q)‖ ≤ (1+r)/(1-r)` bajo `‖q‖≤r<1`. El segundo,
`exp_cotangent_ratio_boundedOn_compact`, da una cota finita en cualquier
compacto para un parámetro continuo que no tome el valor 1. Estos resultados
separan las estimaciones de cola y de la parte compacta de cada sumando.

La aplicación al núcleo concreto sigue pendiente: falta probar en Lean la
fórmula del módulo de `q_k(u)` sobre la recta de silla, aplicar las dos cotas
en las colas opuestas y sumar los términos finitos para obtener una cota
uniforme de `W^L`. Solo entonces se descarga la hipótesis de integrabilidad
del contorno original usando la gaussiana del paso 10. Además, la deformación
del contorno por un conductor y la suma de residuos exacta siguen sin prueba;
la identidad algebraica de Proposition 4.8 aún recibe ese paso como hipótesis.
La nota de lectura está en
`formalization/lean/docs/C0_paso11_cotas_cociente_exponencial.tex`. Compiló con
el editor LaTeX integrado; el objetivo Lean `C0` se volvió a compilar después
de los cambios. Los informes y huellas de fuente se conservan en el nuevo
directorio de verificación de este paso.

### Continuación 27 de octubre: fase de traslación y ensamblaje algebraico

En `formalization/lean/C0/ContourShiftAlgebra.lean` se añadió el paso 9.
La identidad `fixedGaussianShiftContour_at_m` compara las dos rectas
parametrizadas manteniendo fijo el centro de la gaussiana y usa la ley de
traslación del núcleo. `contourBranchPhase_eq_p_phase` demuestra que, si
$\delta=N+(m-p)/2$, la fase escrita con $\delta$ coincide con
$(-1)^m e^{2\pi i p}$ del artículo.

`phaseLineContour_sub_contourJ_eq_weightedIntegral` relaciona la diferencia
entre la integral con fase y la integral original con la integral ponderada
del paso 8. Declara de forma explícita la integrabilidad de la integral
original sin peso; todavía falta demostrar esa hipótesis para el núcleo
cotangente. `closedFormula_identity_of_contour_inputs` combina estas
identidades con la traslación por residuos, pero recibe
$J_{\mathrm{shift}}=J-\mathcal R_{m,M}$ como hipótesis. Por eso aún no prueba
la deformación analítica del contorno, su suma de residuos ni Proposition 4.8
completa.

`lake build C0` terminó con código 0 y construyó 3588 trabajos. Los siete
teoremas auditados reportan solo `propext`, `Classical.choice` y `Quot.sound`;
`C0/ContourShiftAlgebra.lean` no contiene `sorry`, `admit` ni axiomas locales.
Las notas [paso 9](formalization/lean/docs/C0_paso09_traslado_fase.tex),
[paso 10](formalization/lean/docs/C0_paso10_gaussian_weighted_integrability.tex) y
[plan de la subsección](formalization/lean/docs/C0_subsection_plan.tex)
compilaron con el editor integrado. El informe, con versiones, comando y
huella de fuente, está en
[c0_translation_phase_20261027/report.md](formalization/lean/verification/c0_translation_phase_20261027/report.md).

El paso 10 añade `lineGaussian_mul_bounded_kernel_integrable`: para un factor
medible uniformemente acotado, el producto con la gaussiana de descenso es
integrable. Esto no da todavía la cota para el núcleo cotangente concreto, así
que la hipótesis `hbase` del paso 9 sigue pendiente. Los pasos matemáticos
abiertos son ahora (i) acotar e integrar la cotangente original sobre toda la
recta; y (ii) demostrar la deformación del contorno y la suma exacta de
residuos. El segundo es el obstáculo principal para derivar la fórmula cerrada
de Proposition 4.8.

# Actualización Lean — cierre de Proposition 4.8 y Remark 4.2 (27 de octubre de 2026)

Se completó la formalización del resultado solicitado para $C_0^{(m)}$. El
contorno se desplaza a través del siguiente conductor con la suma exacta de
residuos; la identidad de Fourier finita da la corrección $-\mathcal K_m$; la
fórmula de cociente vale dentro de cada rama; y en los puntos resonantes el
valor es el límite del cociente, igual a la integral de contorno. También se
demostraron los dos límites laterales en un cruce de rama y el salto explícito
por el residuo. El Remark 4.2 está probado para un carácter de Dirichlet real
estructurado en Lean como `DirichletCharacter`.

Los resultados unificados están en
[`formalization/lean/C0/Proposition48Complete.lean`](formalization/lean/C0/Proposition48Complete.lean).
La secuencia técnica se conserva en `FiniteContourIdentity.lean`,
`ContourShiftAlgebra.lean`, `ResonantContinuation.lean`,
`BranchContinuity.lean` y `UnitBranchJump.lean`; la lista de auditoría es
[`formalization/lean/C0/Audit.lean`](formalization/lean/C0/Audit.lean), y la
explicación en castellano es
[`formalization/lean/docs/C0_paso13_formula_completa.tex`](formalization/lean/docs/C0_paso13_formula_completa.tex).

No se dejan como hipótesis entradas analíticas del argumento: ni la identidad
de contorno, ni el cálculo de residuos, ni la integrabilidad de las dos
integrales de línea, ni la continuidad o la continuación en resonancias. Se
mantienen solo las condiciones matemáticas de la rama ($m>0$ y
$M<\delta<M+1$), la relación de parámetros al hablar de $p$, y $M\geq1$ para
describir un cruce interior entre las ramas $M-1$ y $M$. La fase resonante o no
resonante no se impone como hipótesis en el teorema empaquetado: se prueban
ambos casos.

La verificación se ejecutó en este equipo con Lean `v4.34.1` y la revisión
bloqueada de mathlib: `lake build C0` terminó con éxito,
`lake env lean C0/Audit.lean` imprimió para los teoremas auditados únicamente
`propext`, `Classical.choice` y `Quot.sound`, y
`python3 verify.py --output verification/c0_prop48_complete_20261027`
terminó en estado `passed`. Este último informe verifica el suplemento parcial
de `lemmabox` y las fuentes/versiones fijadas; no debe interpretarse como una
formalización del criterio completo. La auditoría específica de $C_0$ es
`C0/Audit.lean`. El manuscrito y los cálculos numéricos no se modificaron ni
se reejecutaron.

Esto cierra Proposition 4.8 y Remark 4.2, pero no toda la subsección del
manuscrito: el teorema de la cota uniforme $|C_0^{(m)}(p)|<3.33\sqrt m$ aún
requiere formalizar la majorante del núcleo cotangente y el argumento de la
convolución gaussiana. Esa es la siguiente tarea si se quiere formalizar también
el resultado cuantitativo posterior.

### Precisión sobre la normalización de Lemma 4.7 (28 de octubre)

La afirmación anterior de que Proposition 4.8 y Remark 4.2 estaban cerrados se
entiende para la definición Lean `leadingC0`, que toma como definición la
representación de $C_0^{(m)}$ mediante la integral de contorno de Lemma 4.7.
Las identidades de contorno, fórmula por ramas, continuación resonante y
traslación no reciben hipótesis analíticas adicionales. Sin embargo, para que
la formalización conecte esa definición directamente con el coeficiente de la
expansión en el manuscrito, falta demostrar en Lean la extensión analítica de
$g(\tau,z)$ en $\tau=0$ y que su término constante $P_0$ es uno.

Como avance, `formalization/lean/C0/Lemma47Normalization.lean` define el
exponente original y la expresión regularizada, prueba que coinciden para
$\tau\ne0$ y demuestra $g(\tau,z)\to1$ usando la cota del resto de Taylor del
logaritmo. Este límite verifica el valor esperado, pero no sustituye la prueba
de analiticidad necesaria para identificarlo con el coeficiente $P_0$. La
auditoría específica y el log de esta ejecución están en
`formalization/lean/verification/c0_lemma47_audit_final_20261028/`.

### Actualización del 28 de octubre: extensión analítica de Lemma 4.7

Se cerró el paso pendiente anterior en
`formalization/lean/C0/Lemma47AnalyticExtension.lean`. Desde los coeficientes
de la serie de Taylor de $\log(1+w)$ se construye una cola convergente
$Q(w)$ y se prueba
\[
\log(1+w)-w+\frac{w^2}{2}=w^3Q(w),\qquad |w|<1.
\]
Esto regulariza el exponente de $g(\tau,z)$ y demuestra su analiticidad en
$\tau=0$ para $m>0$, condición propia del conductor del manuscrito. Luego se
obtiene una serie local y se prueba que su coeficiente constante es
$P_0=1$. No se postuló la existencia de una extensión ni de la serie como
hipótesis. La guía del paso está en
`formalization/lean/docs/C0_paso14_extension_analitica.tex`.

Tras integrar el módulo, `lake build C0` terminó correctamente (3609 trabajos)
y `lake env lean C0/Audit.lean` auditó las fórmulas de contorno y los nuevos
resultados analíticos. En los teoremas auditados aparecen solo
`propext`, `Classical.choice` y `Quot.sound`; el barrido de `C0/*.lean` no
encontró `sorry`, `admit` ni axiomas locales. Se usó Lean 4.34.1 y mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

Esto conecta la normalización de `leadingC0` con el coeficiente constante de
Lemma 4.7. No formaliza aún toda la subsección: la cota uniforme
$|C_0^{(m)}(p)|<3.33\sqrt m$, la majorante $\Omega_m$ y su argumento de
convolución gaussiana siguen pendientes.

### Cierre de hipótesis para Proposition 4.8 y Remark 4.2 (28 de octubre)

Se añadió a `formalization/lean/C0/Proposition48Complete.lean` el teorema
`leadingC0_closedFormula_or_resonant_at_saddle`. Sustituye directamente
$\delta=N+(m-p)/2$, eliminando la igualdad auxiliar entre ambos parámetros
que pedía la versión empaquetada anterior. El usuario solo necesita declarar
$m>0$ y que el punto está en la rama fija $M<\delta<M+1$; la distinción entre
fase resonante y no resonante se prueba dentro del teorema. La periodicidad
del carácter se deriva de su estructura `DirichletCharacter`.

La comprobación del 28-10 está registrada en
[`formalization/lean/verification/c0_prop48_finalize_20261028/report.md`](formalization/lean/verification/c0_prop48_finalize_20261028/report.md):
`lake build C0` completó 3609 trabajos, `lake env lean C0/Audit.lean` terminó
sin error y la búsqueda en `C0/*.lean` no halló `sorry`, `admit` ni axiomas
locales. Persisten únicamente `propext`, `Classical.choice` y `Quot.sound` en
la auditoría. Se observaron avisos de estilo no fatales en módulos auxiliares
anteriores. La cota uniforme posterior $|C_0^{(m)}(p)|<3.33\sqrt m$ sigue
pendiente y no forma parte del cierre de Proposition 4.8 y Remark 4.2.

### Continuación del 28 de octubre: cota puntual del núcleo para $C_0$

En `formalization/lean/C0/UniformC0Elementary.lean` se probó
`midpoint_cotangent_kernel_norm_le_omega`: para todo $m>0$, todo carácter
`DirichletCharacter ℂ m`, toda rama $M$ y todo parámetro real $u$, el módulo
del núcleo cotangente en la línea media de la rama es a lo sumo
$\Omega_m(|\operatorname{Im}x|)$. No se impusieron como hipótesis cotas para
los valores del carácter ni para las fases: la norma del carácter se deduce
de la estructura de DirichletCharacter; la norma de cada fase cuadrática es
uno; la suma de las normas del carácter da $2\varphi(m)$; y la reindexación
de residuos módulo $2m$ prueba la cuenta de la retícula media.

La explicación de esta cota, integrada en el cierre de toda la estimación,
está en `formalization/lean/docs/C0_paso17_cota_333.tex`. `lake build C0` y
`lake env lean C0/Audit.lean` terminaron con código 0; el segundo imprimió
para el nuevo teorema solo `propext`, `Classical.choice` y `Quot.sound`.
Los registros están en
`formalization/lean/verification/c0_kernel_majorant_20261028/`. El barrido
de `C0/` no encontró `sorry`, `admit` ni declaraciones locales `axiom`.
También se ejecutó `python3 verify.py --output
verification/c0_kernel_majorant_20261028`; su estado `passed` solo cubre la
formalización parcial de `lemmabox`, no esta cota de $C_0$. Aún no están
probados el paso de la cota puntual a la cota de la integral desplazada, el
argumento de convolución gaussiana, la evaluación de $\mathcal B_m^\star$ ni
la desigualdad $3.33\sqrt m$.

### Continuación 28 de octubre: integral original y (P_0)

Se añadió
[`LeadingCoefficientBridge.lean`](formalization/lean/C0/LeadingCoefficientBridge.lean).
El teorema `manuscriptC0VIntegrand_eq_line` prueba que la parametrización
original en $v$ coincide punto por punto con la recta del coeficiente de
contorno tras poner $u=-mt/2$. `manuscriptC0FromV_eq_leadingC0` ejecuta el
cambio de variable en la integral real y conserva su jacobiano y orientación.
El puente inserta el coeficiente $P_0$ obtenido de la serie local de Lemma
4.7, demuestra $P_0=1$, y concluye la fórmula de Proposition 4.8 tanto en
resonancia como fuera de ella. No se supone como hipótesis la igualdad entre
las integrales ni el valor de $P_0$. Quedan como condiciones matemáticas
$m>0$ y la rama fija $M<\delta<M+1$.

Se inició el resultado cuantitativo en
[`UniformC0Elementary.lean`](formalization/lean/C0/UniformC0Elementary.lean):
define la suma finita $\Omega_m(y)$ usada en el manuscrito y prueba su
monotonía sin hipótesis adicionales. No se ha probado aún la majorante del
núcleo cotangente, la cota integral de $C_0^{(m)}$, la evaluación de
$\mathcal B_m^\star$, ni la desigualdad $3.33\sqrt m$.

La explicación paso a paso está en
[`C0_paso15_puente_v_p0.tex`](formalization/lean/docs/C0_paso15_puente_v_p0.tex);
el estado, comandos y huellas están en
[`c0_vparam_p0_bridge_20261028/report.md`](formalization/lean/verification/c0_vparam_p0_bridge_20261028/report.md).
`lake build C0` terminó con éxito (3611 trabajos); `lake env lean C0/Audit.lean`
reportó solo `propext`, `Classical.choice` y `Quot.sound`. No se encontraron
`sorry`, `admit` ni axiomas locales en `C0/*.lean`. El estado `passed` de
`python3 verify.py` sigue teniendo su alcance declarado de `lemmabox` parcial
y no es evidencia de la cota de $C_0$.

### Cierre de la cota uniforme de $C_0$ en Lean (28 de octubre)

Se completó la cadena que faltaba para deducir
$|C_0^{(m)}(p)|<3.33\sqrt m$ a partir de la mayorante del manuscrito. El
argumento integral del núcleo cotangente y la cota para la integral están en
`formalization/lean/C0/UniformC0Contour.lean`; las estimaciones numéricas
elementales y la aplicación final están en
`formalization/lean/C0/UniformC0Numerical.lean`. Se probaron dentro del
archivo, sin ingresarlas como hipótesis, las cotas para $\log 2$, $\log 10$,
$\log\pi$, la constante de Euler, la cola exponencial, $\varphi(m)$ y el
factor $\exp(\pi/(4m))$. La verificación final divide el rango de conductores
en seis intervalos enteros y comprueba las cotas racionales estrictas de cada
intervalo.

Los teoremas públicos son `uniformC0Bound_normalized_lt_333`, que prueba
$\mathcal B_m^\star/\sqrt m<3.33$ para $3\le m\le400000$;
`leadingC0_norm_lt_333_sqrt`, que aplica la cota a cualquier rama fija en su
interior; y `leadingC0_left_lateral_norm_lt_333_sqrt` y
`leadingC0_right_lateral_norm_lt_333_sqrt`, que acotan los dos límites
laterales. El lateral derecho en $M=0$ se reduce a un contorno de la rama
$2m-1$ mediante el período $2m$ del núcleo. Por tanto, los enunciados finales
no piden ninguna estimación auxiliar como hipótesis. Solo conservan las
condiciones de dominio: el rango de $m$, el carácter que define el núcleo y,
para el caso interior, las desigualdades que ubican $\delta$ en la rama
indicada. La nota de explicación es
`formalization/lean/docs/C0_paso17_cota_333.tex`.

Se añadió `import C0.UniformC0Numerical` al objetivo independiente
`formalization/lean/C0.lean` y se incorporaron los dos teoremas laterales a
`formalization/lean/C0/Audit.lean`. `lake build C0` terminó con éxito
(3648 trabajos), y `lake env lean C0/Audit.lean` terminó sin errores. Para
los resultados auditados, `#print axioms` mostró solo
`propext`, `Classical.choice` y `Quot.sound`; no se encontraron `sorry`,
`admit` ni axiomas locales en `C0/*.lean`. La compilación dio avisos de
estilo no fatales en algunos módulos; no se afirma que todas las advertencias
antiguas de lint hayan sido eliminadas.

Este cierre formaliza la derivación de la constante $3.33$ desde la cota
analítica explícita. No reejecuta ni valida las certificaciones intervalares
de las tablas del manuscrito, y el resultado `passed` del verificador general
de `lemmabox` no se usa como evidencia para esta parte.

La comprobación final se repitió después del cierre y quedó registrada en
[`c0_no_estimate_hypotheses_20261028/report.md`](formalization/lean/verification/c0_no_estimate_hypotheses_20261028/report.md),
con el log de compilación, la salida de `#print axioms`, la búsqueda de
pruebas pendientes y las huellas de las fuentes auditadas.

### Auditoría acumulada de toda la subsección de $C_0$ (28 de octubre)

Se repitió la compilación del objetivo completo `C0` y la auditoría de
[`C0/Audit.lean`](formalization/lean/C0/Audit.lean). `lake build C0` terminó
con éxito (3648 trabajos), `lake env lean C0/Audit.lean` auditó 53 resultados
y el barrido de los 52 archivos de `C0/` no encontró `sorry`, `admit` ni
declaraciones locales `axiom`. Para los teoremas auditados solo aparecen los
axiomas estándar `propext`, `Classical.choice` y `Quot.sound`. Se volvió a
ejecutar `python3 verify.py`; su resultado `passed` corresponde únicamente a
la formalización parcial de `lemmabox`, no a esta subsección.

La fórmula de Proposition 4.8, su caso resonante, la traslación de Remark 4.2,
los límites laterales, el salto de rama y la cota $3.33\sqrt m$ están probados
en los módulos de [`formalization/lean/C0/`](formalization/lean/C0/). Ninguna
estimación requerida por la cota se introduce como hipótesis. Las condiciones
que permanecen son de dominio: $m>0$, pertenencia a la rama indicada, el rango
$3\le m\le400000$ para la cota numérica y $M\ge1$ cuando se toma el límite
lateral derecho desde la rama anterior. En la aplicación de Riemann--Siegel,
$T>0$ hace que $\delta>0$ y que los índices $N,M$ sean no negativos; por eso
la formalización usa índices naturales. El detalle reproducible y las huellas
de fuentes están en
[`verification/c0_full_subsection_20261028/report.md`](formalization/lean/verification/c0_full_subsection_20261028/report.md).
Esta auditoría no modifica el manuscrito, no reejecuta los certificados Arb de
las tablas y no convierte `lemmabox` en un resultado formalizado.
