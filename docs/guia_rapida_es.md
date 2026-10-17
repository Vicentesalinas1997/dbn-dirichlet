# Cómo usar el proyecto

La carpeta de trabajo se llama `dbn-dirichlet-private`. Los programas nuevos
tienen nombres que describen su tarea. Los nombres anteriores se conservan
dentro del archivo histórico para saber de dónde salió cada resultado.

## Qué contiene cada carpeta

| Carpeta | Para qué sirve |
| --- | --- |
| `cases/` | Parámetros exactos de los casos que estamos auditando individualmente. |
| `scripts/` | Comandos de uso habitual; este es el punto de entrada. |
| `runs/` | Una carpeta por ejecución: entradas, copia del código, resultados y registros. |
| `tables/` | Tablas guardadas y su selección actual con (D=1) y (D=3/4). |
| `audit/` | Comprobaciones del archivo, de las mallas y de la cobertura de las regiones. |
| `docs/` | Guías y explicaciones de cada caso. |
| `manuscript/` | Copia del manuscrito. |
| `historical/` | Evidencia original conservada sin cambios. |
| `src/reference_snapshot/` | Copia de los programas de referencia con sus nombres originales. |
| `tools/` | Implementación interna de la auditoría; no necesitas memorizar sus nombres. |

## Preparación

En este ordenador ya está preparado el entorno `.venv` dentro del proyecto.
Para una instalación nueva con Python 3.12:

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r environment/requirements.txt
```

Ejecuta los comandos siguientes desde la carpeta del proyecto. La guía distingue
lo que se puede repetir con los archivos subidos a GitHub de lo que todavía
requiere el archivo histórico local completo.

## Los comandos actuales

**1. Comprobar el archivo guardado.**

```sh
python3 scripts/check_archive.py
```

Comprueba las huellas de los archivos y la aritmética exacta de la tabla. No
recalcula (f_t^L) ni los errores analíticos. Requiere el archivo histórico
completo, que de momento está local; un clon parcial de GitHub no basta.

**2. Reproducir un caso auditado.**

```sh
.venv/bin/python scripts/reproduce_case.py --m 4 --d -4
.venv/bin/python scripts/reproduce_case.py --m 7 --d -7
```

Actualmente estos dos casos tienen un procedimiento individual preparado.
Esto no significa que los demás caracteres de la tabla se hayan refutado ni
que ya tengan la misma auditoría. No se lanzan lotes de conductores.

El programa congela las entradas antes de calcular. Después ejecuta las etapas
de aritmética de intervalos una a una. Las mallas temporales de GP se reutilizan;
los valores de la función se recalculan con Arb/Acb. Por eso no hace falta volver
a ejecutar GP para estas repeticiones concretas. Los resultados quedan en
`runs/`, separados de los originales.

Si encuentra una repetición ya terminada, comprueba sus huellas y avisa que
está conservando ese resultado: **no vuelve a calcularlo ni lo sobrescribe**.
Si aparece un estado `running`, revisa el proceso y los registros antes de
reiniciarlo. Un estado `passed_saved_code_replay` significa que los programas
congelados han vuelto a pasar; por sí solo no completa la revisión matemática
de sus fórmulas.

**3. Revisar la cobertura de las regiones.**

```sh
.venv/bin/python scripts/audit_case.py --m 4 --d -4
.venv/bin/python scripts/audit_case.py --m 7 --d -7
```

Comprueba los parámetros, los extremos de las mallas, los bloques de (M) y las
inclusiones de dominios que justifican reutilizar una región. No vuelve a
evaluar las funciones. Necesita los resultados de la repetición correspondiente.

**4. Preparar una ejecución nueva de GP.**

```sh
python3 scripts/prepare_gp_run.py --config cases/m004_d-004.json --run-name m004_gp_trial01
```

Genera los archivos en una carpeta nueva y muestra el comando que debes
escribir dentro de PARI/GP. No ejecuta GP ni certifica las regiones.
La explicación completa está en [Preparar y ejecutar GP](gp-workflow-es.md).

## Qué estamos revisando en (d=-7)

La región (a) proviene de una caja más grande, con (t\le3/10) y
(1/10\le y\le1). Las regiones (b) y (c) se recalculan con
(t_0=6743/25000) y (y_0=3/20). Hay que comprobar tanto cada ejecución
como la inclusión de la región requerida dentro de la caja anterior.
El informe del caso explica la unión; no basta con que dos JSON digan `passed`.

## Orden del trabajo completo

Buscar (X) y pares candidatos → construir las mallas con GP → verificar (a)
y el lado izquierdo → verificar (b) y (c) → comprobar la cobertura y las
dependencias → preparar tablas y figuras.

Los comandos anteriores cubren la reproducción y la auditoría de dos casos ya
seleccionados. La búsqueda de parámetros y las figuras conservan todavía sus
programas de referencia; se les dará una entrada mantenida después de revisar
sus dependencias. No se presentan comandos nuevos para etapas que aún no se
han preparado.

El repositorio sigue siendo privado. La copia completa de todos los datos
históricos aún no está subida; véase `docs/storage-status.md`.

Los pasos pendientes se distinguen en [el plan del repositorio](repository-roadmap.md):
primero una base cómoda para nuevas mejoras; después el paquete completo
para revisión.


## Revisar las fórmulas AB

```sh
.venv/bin/python scripts/audit_ab_errors.py
```

Repite las comparaciones de las cotas AB y el control del límite theta=0.
No ejecuta nuevas certificaciones de regiones. El texto actualizado está en
`manuscript/Main_error_bounds_AB.tex`; la versión vigente se identifica
en `manuscript/current.json`. Véase [la explicación de la auditoría AB](formula-audit-ab.md).


## Revisar las fórmulas C

```sh
.venv/bin/python scripts/audit_c_errors.py
```

Compara las expresiones C, sus constantes y los programas conservados. No
recalcula las regiones completas. El paso C quedó recogido en
`manuscript/Main_error_bounds_ABC.tex`; `manuscript/current.json` identifica
la versión vigente.
La [explicación del paso C](formula-audit-c.md) distingue la cota puntual,
la envolvente por ordenadas y el uso de los extremos temporales.

## Presentación de la sección 7

La revisión editorial quedó en `manuscript/Main_numerical_results.tex`. La sección 7
conserva el método matemático, las tablas y las figuras, y deja los detalles
de ejecución en [la nota privada](numerical-implementation-private.md).
Esta revisión editorial no cambia los certificados ni cierra auditorías
matemáticas pendientes.

## Revisar derivadas e interpolación

```sh
.venv/bin/python scripts/audit_derivatives.py
```

El paso compara las cotas con GP y Arb, diferencia sumas finitas mediante
series, comprueba celdas guardadas y separa con intervalos los índices M
de las configuraciones retenidas. No reejecuta todas las regiones.
El borrador vigente es `manuscript/Main_derivatives_interpolation.tex`,
identificado por `manuscript/current.json`. Véase [el alcance y las cautelas
para M variable](formula-audit-derivatives.md).

## Ejecutar el verificador integrado

La entrada nueva para repetir el cálculo con los núcleos revisados es:

```sh
.venv/bin/python scripts/run_integrated_case.py --case m4 --run-name m004_integrated_trial02
.venv/bin/python scripts/run_integrated_case.py --case m7 --run-name m007_integrated_trial02
```

Espera el término de un caso antes de ejecutar el siguiente y usa carpetas
nuevas. No hace falta ejecutar GP para estas dos mallas guardadas. El cálculo
repite (a), el lado izquierdo y (b),(c); no vuelve a buscar los parámetros.
Los detalles, los módulos y las limitaciones están en [la guía del verificador
integrado](integrated-verifier-es.md). La entrada histórica `reproduce_case.py`
sigue conservando sus repeticiones originales y no las reemplaza.
