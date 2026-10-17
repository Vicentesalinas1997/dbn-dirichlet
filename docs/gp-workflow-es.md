# Preparar y ejecutar PARI/GP

El programa original está conservado en `src/reference_snapshot/03_region_a.gp`.
Para trabajar ahora, usa `scripts/prepare_gp_run.py`: crea una copia con la
ruta de salida correcta dentro de una carpeta nueva de `runs/`.
No necesitas editar a mano la ruta del archivo original.

## 1. Preparar una ejecución

Desde el Terminal:

```sh
cd /Users/vicentesalinas/Desktop/Polymath/dbn-dirichlet-private
python3 scripts/prepare_gp_run.py --config cases/m004_d-004.json --run-name m004_gp_trial01
```

La configuración contiene el discriminante, el conductor, (X,t_0,y_0,D)
y los demás parámetros del caso. Se comprueba que (d) sea fundamental,
(m=|d|), y que (y_0^2+2t_0<D^2). Estas comprobaciones no demuestran que
el par pase las regiones. El preparador no busca parámetros ni modifica la tabla.

El programa muestra el comando exacto para PARI/GP. En este ejemplo es:

```text
\r "/Users/vicentesalinas/Desktop/Polymath/dbn-dirichlet-private/runs/m004_gp_trial01/region_a.gp"
```

Escribe ese comando **dentro de GP**, no en el prompt del Terminal. Si ya
existe la carpeta, el preparador pide otro nombre; no borra resultados.

## 2. Qué ejecuta GP

Por defecto están activados el lado izquierdo y la malla espacial y temporal
de la región (a). Se procesan las franjas de truncamiento (M) que encuentre
el programa. Las integrales de comparación opcionales están desactivadas.

Los resultados principales quedan dentro de esa misma ejecución:

- `gp_region_a_left_edge/`: valores y resumen del lado izquierdo.
- `gp_region_a_full_boundary_time/`: valores sobre los contornos, nodos de
  tiempo y resumen por franja (M).
- `selected_candidate.json` y `selected_candidate.gp`: entradas utilizadas.
- `preparation_manifest.json`: huellas del original y de los archivos preparados.
- `source/region_a_reference.gp`: copia del original antes de cambiar la ruta.

Los CSV de GP sirven para construir las mallas y como diagnósticos. Una salida
favorable de GP todavía no es una certificación con aritmética de intervalos.
Después hay que ejecutar las verificaciones de Arb y comprobar la cobertura.
El comando general que conectará esa etapa con cualquier configuración nueva
todavía está pendiente; las reproducciones documentadas de m=4 y m=7 ya tienen
sus comandos individuales.

## 3. Comprobación breve, sin construir mallas

```sh
python3 scripts/prepare_gp_run.py --config cases/m004_d-004.json --run-name m004_gp_load_trial01 --check-only
```

Al cargar el GP generado, solo se definen las funciones y se comprueba la
configuración. El mensaje `GP_LOAD_CHECK_PASS` confirma esa carga; no significa
que se hayan verificado las regiones. Esta prueba se ejecutó localmente para
m=4,d=-4 y m=7,d=-7 con PARI/GP 2.17.4.

## 4. Diagnósticos opcionales

`--error-scan` activa la comparación con la integral de calor;
`--comparison-data` activa la exportación de comparaciones de Riemann--Siegel.
Son cálculos adicionales de punto flotante y pueden tardar. Ninguno reemplaza
las cotas de error ni la certificación con Arb. Estas opciones fueron
conservadas del programa de referencia; no se volvieron a ejecutar durante
la prueba breve de carga.

Las funciones numéricas del GP preparado no se cambian. Solo se sustituyen la
ruta de salida y cuatro interruptores; en el modo breve se agregan comprobaciones
de entrada. Esta preparación no equivale a una revisión de las fórmulas.
