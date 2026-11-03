Warning: truncated output (original token count: 20191)
Total output lines: 1256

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
[PART_03.md](formalization/lean/PART_03.…8191 tokens truncated…$, la parametrización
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
