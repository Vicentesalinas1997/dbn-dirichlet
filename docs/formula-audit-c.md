# Auditoría de la cota de tipo C

Se revisó la combinación de los dos restos de `prop:eC`, el prefactor de
`prop:magnitudes` y las mayorantes de la sección de verificación. No se
encontró una discrepancia local que obligue a cambiar los certificados o
las tablas actuales. Esto no completa la revisión independiente de los
teoremas de contorno y de coeficientes de los que depende el resto.

## Las dos contribuciones

Poniendo sigma_+=(1+y)/2 y sigma_-=(1-y)/2, ambas pertenecen a [0,1].
La proposición `prop:RtN_rigorous` se aplica a cada una. Su contribución
al coeficiente principal se combina exactamente como

\[
 2B+B(e^{\lambda_+}-1)+B(e^{\lambda_-}-1)
 =B(e^{\lambda_+}+e^{\lambda_-}).
\]

No se pierde un factor 2. Para las correcciones restantes,

\[
 \sum_{\pm}\left(\frac94\,9^{(1\pm y)/2}
                  +\frac54\,2^{-(1\pm y)/2}\right)
 =\frac{27}{4}(3^y+3^{-y})
  +\frac{5}{4\sqrt2}(2^{y/2}+2^{-y/2})=S(y).
\]

Los dos sumandos también cuentan cuando y=0. Además,
delta*b1=sqrt(T'/7.49), por lo que el denominador es V, y el exponente
2/(T-5/4) se convierte en 2/(x/2-5/4). No hay que introducir otro factor 2.
En t=0 se usa el límite lateral ya especificado en la aproximación efectiva.

## El prefactor

En la prueba de `prop:magnitudes`, la comparación de M0 se hace desde iT'
hasta sigma+iT con h=sigma-i*pi*t/8. El resto se acota por
|h|/(2T')+|h|^2/(4(T-1)); las cotas |h|<51/50 y |h|^2<133/128 dan 1.54.
Al incorporar Mt, los términos en t*pi^2 son
t*pi^2/64+t*pi^2/64-t*pi^2/32=0. Por eso el prefactor final contiene
exp(-t*ell^2/16), sin un factor gaussiano adicional.

La sustitución del denominador x-2 por x-5/2 absorbe el término restante
t/(x-2)^2. Es válida porque t<=1/2 y el numerador principal es al menos 1.
El prefactor se comprobó numéricamente contra los logaritmos explícitos de
M0 y Mt para ambas paridades, incluidos x=480, t=0, t=1/2 y y=0,1.
Estas comparaciones no sustituyen la estimación de Stirling previa.

## Monotonías

En la mayorante puntual `eq:epsilon_C_local`, el logaritmo de la potencia
principal tiene derivada en y igual a -log(mT'/(2pi))/4. En cambio,
S'/S<=log 3 y la derivada logarítmica de exp(lambda_+)+exp(lambda_-)
es como máximo 1/(2*d). La derivada logarítmica de una suma positiva es
una media ponderada de las derivadas logarítmicas de sus sumandos.
Por tanto basta tomar el máximo de esas dos cotas. La desigualdad es
estrictamente negativa porque mT'/(2pi)>=360/pi>81 y 1/(2*d)<log 3.
Así se evita depender del redondeo decimal -1.18.

Con x fijo, T' y V aumentan con t y exp(-t*ell^2/16) disminuye. Los demás
factores son independientes de t. Con t fijo, todos los factores de la
cota disminuyen o no aumentan con x. Para K_m se verifica
N'(x)<=1/(4x), N(x)>=1.54 y, por tanto,
d[N(x)/(x-5/2)]/dx<0. Estas son justificaciones analíticas; las muestras
de control no se usan como una prueba en todo el dominio.

## Mayorante puntual y envolvente implementada

La región (a) conserva una envolvente uniforme sobre v<=y<=D:
la potencia y lambda_- se evalúan en v; lambda_+ y S se evalúan en D.
Es válida y puede ser mayor que la cota puntual en y=v. No deben
confundirse las dos expresiones al comparar columnas numéricas.
La envolvente disminuye con x,v,t por separado, con D fijo.

En una celda de tiempo, el código toma el menor x, el primer tiempo
y la menor ordenada de toda la celda. En la barrera móvil esta última es
Y(t_final). No se necesita afirmar que t -> C(X,Y(t),t) sea monótona.
En la caja fija heredada de d=-7, la ordenada mínima es simplemente 1/10.

## Elección de la cota de C0

| Uso | Expresión del resto | Cota del coeficiente principal |
| --- | --- | --- |
| GP, región (a) | Envolvente con cap 1 | Cota logarítmica |
| Arb, región (a) y lado izquierdo completo | Envolvente con el cap seleccionado | Cota logarítmica |
| Arb, regiones (b),(c) | Mayorante puntual | 3.33*sqrt(m) |

El decimal 0.577215664901533 de la fórmula logarítmica es una cota superior
de la constante de Euler; se comprobó con Arb. No se confunde con su valor
exacto. La demostración de 3.33*sqrt(m) se revisó a partir de la cota
logarítmica: la función auxiliar es creciente para m>=8, y su valor en
400000 es menor que 3.32986; el tramo [3,8] tiene la cota 2.089.
Las desigualdades escalares se verificaron con intervalos.

Para ilustrar las elecciones, los valores siguientes están redondeados
solo para presentación. Son cotas uniformes, no valores de C0(p):

| m | Cota finita B_m* | Cota logarítmica | 3.33*sqrt(m) |
| --- | --- | --- | --- |
| 4 | 2.83682378 | 3.21453478 | 6.66000000 |
| 7 | 4.19832366 | 4.54659993 | 8.81035187 |

Cambiar la elección de (b),(c) por la logarítmica puede reducir su error C.
No se ha cambiado ningún certificado ni se deduce automáticamente una mejora
de Lambda: habría que ejecutar la nueva versión y buscar otro par admisible.

## Correspondencia reproducible y alcance

```sh
.venv/bin/python scripts/audit_c_errors.py
```

Pasaron 214 controles de álgebra numérica, constantes escalares,
correspondencia con las funciones conservadas y puntos de control de celdas.
Las comparaciones de GP son diagnósticos de punto flotante. Los puntos de
control no certifican por sí solos un continuo, ni se ejecutaron nuevamente
las regiones completas.

El módulo `src/verification/c_errors.py` separa `c_pointwise`, `c_uniform`
y `c_time_cell`, y permite indicar explícitamente la elección del coeficiente principal.
Su valor por defecto es la cota logarítmica; para reproducir (b),(c) se pasa
explícitamente `method='coarse'`. La precisión la elige el llamador.
No se ha sustituido silenciosamente este módulo en los verificadores históricos.

Se revisaron también las constantes y la separación de errores de la prueba
de `prop:RtN_rigorous`, pero siguen pendientes de validación independiente
sus entradas de contorno, `thm:Cjk_bound`, `thm:RSJk_bound` y la estimación
uniforme de Stirling. Los controles de M0/Mt no verifican la función Gamma.
Las derivadas de f y las restantes cadenas de certificados siguen siendo
un paso separado.

La nueva versión de trabajo es `manuscript/Main_error_bounds_ABC.tex`, indicada
por `manuscript/current.json`. Conserva todos los cambios AB anteriores y añade
seis ajustes locales relacionados con C; tablas, figuras y etiquetas se
mantienen idénticas.
