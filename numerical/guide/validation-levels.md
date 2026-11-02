# Qué significa cada tipo de evidencia

La tabla del artículo reúne afirmaciones que dependen de pruebas analíticas,
hipótesis sobre la franja inicial y verificaciones numéricas. Los programas
no reemplazan la demostración matemática del manuscrito.

| Nivel | Qué contiene | Qué permite concluir |
| --- | --- | --- |
| Prueba analítica | Lemas y estimaciones de las secciones 2–6 del manuscrito. | Justifica las implicaciones matemáticas, bajo las hipótesis declaradas. |
| Búsqueda o cribado | Selección de `(X, t0, y0)`, típicamente con punto flotante y producto de Euler. | Propone candidatos. Por sí solo no verifica una cota para `Lambda_L`. |
| Malla PARI/GP | Nodos temporales y espaciales y diagnósticos para los contornos. | Sugiere dónde subdividir el dominio. Sus valores muestreados no son cotas intervalares. |
| Verificación Arb/Acb | Recalcula intervalos, errores, incrementos de argumento y márgenes. | Verifica las desigualdades numéricas incluidas en el alcance y dominio que registra la ejecución. |
| Composición de dominios | Comprueba parámetros exactos, cobertura, certificados padres e inclusiones entre dominios. | Permite unir regiones o restringir una verificación cuando todas las inclusiones requeridas pasan. |
| Auditoría de archivos | Comprueba hashes, rutas, metadatos y aritmética de tablas guardadas. | Detecta cambios y algunas inconsistencias de registro; no vuelve a calcular los intervalos. |

Un resultado `passed` solo tiene el alcance documentado en su informe. No
certifica automáticamente otros caracteres, valores de `D`, franjas,
parámetros ni versiones del código. Un estado `no_screened_pair` indica que
el cribado acotado no retuvo un candidato; no es un resultado negativo sobre
la existencia de una cota mejor.

Para resultados con `D = 3/4`, la conclusión del artículo mantiene la
hipótesis global de franja inicial indicada en el manuscrito. Una repetición
numérica no demuestra esa hipótesis.
