# Auditoría de las cotas de e_A+e_B

Se revisó el paso desde las cotas de las proposiciones `prop:eA`, `prop:eB`
y `prop:magnitudes` hasta las mayorantes de la sección de verificación y
su implementación en GP y Arb. No se completó aquí una auditoría independiente
del lema de aproximación previo, de e_C, de las derivadas ni de todas las
cadenas históricas de certificados.

## Resultado

La deducción de las mayorantes AB y las monotonías empleadas es consistente
con esas estimaciones previas. Se encontraron dos diferencias de implementación
que requieren una explicación y un extremo que requiere tratamiento numérico:

| Elemento | Qué hace el programa | Consecuencia |
| --- | --- | --- |
| Cap en GP | Usa 1 en las mayorantes AB, incluso si el contorno usa D=3/4. | Da una cota más conservadora, no una mejora dependiente de D. |
| H_n en la franja de GP | Inicializa el máximo de log H_n en 0; como H_n<=1 en la caja utilizada, acaba reemplazándolo por 1. | Es válido, pero no es el máximo más preciso que calcula Arb. |
| Integral en Arb original | Evalúa `(delta**theta-1)/theta` directamente. | En t=0,y=1 devuelve un valor no finito, aunque el límite matemático existe. |

El último extremo no aparece en las llamadas AB de los replays documentados
de m=4 y m=7. Los programas y certificados congelados no se alteraron.
El nuevo módulo `src/verification/ab_errors.py` trata el límite y no cambia
la elección de parámetros. Todavía no se ha conectado automáticamente a los
programas históricos de certificación: esa integración debe quedar registrada
como una nueva versión y una nueva ejecución.

## Deducción comprobada

Escribiendo ell=log(mx/(4pi)), la identidad entre los exponentes de las dos
sumas implica exactamente

\[
 |n^{-s_*^L(-)}|\le n^{y+|\kappa|}n^{-\operatorname{Re}s_*^L(+)}.
\]

Se conserva el factor de n hasta combinar las dos sumas; no se deduce la
versión más precisa a partir de una desigualdad en la que ya se extrajo M.
La prueba de `prop:magnitudes` proporciona el mismo factor eta_n para ambas.
La conversión de su denominador x/2-5/4 al denominador x-5/2 multiplica
el numerador por 2; de ahí sale el coeficiente t^2/16 de L_n^2.

La constante 1.3 también tiene margen. Después de separar el término
log(m)/2250, la parte restante se acota usando x>=480, t<=1/2,
log(x/(4pi))/(x-2) decreciente, pi^2<10 y pi<22/7 por

\[
 \frac54+\frac{10}{256}
 +\frac{4+11/7}{8\cdot478}+\frac1{4\cdot478^2}<1.3.
\]

El coeficiente adicional de log m es como máximo 1/(8*478), menor que
1/2250. Esta comprobación parte de la expansión de alpha indicada en la
proposición; no sustituye la auditoría pendiente de sus lemas anteriores.

Para n<=M<=delta_+<=q, H_n<=1 y |log(q/n^2)|<=ell. El factor de la segunda
suma se acota por G_m(x,D,t). Esto da la mayorante cerrada
`eq:epsilon_AB_local`. El test integral es válido porque 0<=theta_y<1:
u^(theta_y-1) es no creciente en u>=1. Su expresión mediante el cociente
se interpreta por continuidad en theta_y=0.

## Monotonías y extremos

- **En y:** theta_y tiene derivada -1/2+t/(2x^2)<0. El factor integral
  crece con theta_y; los demás factores de la mayorante cerrada no dependen
  de y, con el cap D fijado.
- **En t:** en la mayorante cerrada aumentan d_m, G_m, delta_+ y theta_y.
  Por tanto se puede usar el extremo temporal superior para esa mayorante.
- **En x:** el logaritmo del factor exp(d_m)-1 tiene derivada respecto de
  log x menor que -0.89; el factor integral aporta como máximo 1/2 y G_m
  no aumenta. La suma de esas contribuciones es negativa.
- **Suma finita:** la monotonía en x,y sigue siendo válida aunque N incluya
  términos posteriores al truncamiento natural. Para eta_n se completa el
  cuadrado en L=log(q/n^2), obteniendo un numerador acotado por
  a(1-5/(2x))^2-c<0. No se supone monotonía temporal de la suma finita:
  se maximizan sus factores por separado.

En una franja, Arb utiliza theta_y y eta_n en el extremo superior b_M,
el menor x=X y los máximos de H_n en las cuatro esquinas. El cap se mantiene
explícito. La mayorante AB se conserva sobre toda la franja activa; no se
confunde con una reevaluación más precisa en cada pequeño intervalo temporal.
El factor delta_box real que usa Arb y el máximo entero que usa GP son dos
cotas admisibles para el truncamiento natural de la caja. No es necesario
que los dos programas produzcan exactamente el mismo número.

Estas verificaciones son algebraicas. Los puntos numéricos de control no se
presentan como una demostración de monotonía en todo el dominio.

## Comprobaciones reproducibles

```sh
.venv/bin/python scripts/audit_ab_errors.py
```

El informe `audit/formulas/ab/checks.json` contiene 22 controles: coincidencia
con los programas conservados para las cotas cerrada, finita y de franja en
m=4 y m=7; límites elementales de la integral; una bola que cruza theta=0;
y comparaciones diagnósticas con GP. Todos pasaron. La suma finita completa
N=3989 se comparó en los dos puntos D=1; el control N=64 para D=3/4 es solo
una comparación de fórmulas, no una mayorante válida del truncamiento 3989.

El núcleo nuevo evalúa la continuación entera de `(exp(z)-1)/z` mediante
Arb. Esto permite también un intervalo que contenga cero; no añade una nueva
función matemática al artículo. La precisión la escoge quien llama al módulo,
sin modificar una variable global al importarlo.

## Cambios en el manuscrito

La nueva copia completa es `manuscript/Main_error_bounds_AB.tex`.
`manuscript/current.json` indica esa versión de trabajo; `Main.tex` conserva
el estado anterior con su huella original. El diff registra siete cambios
locales: dominio del cap, comparación término a término, límite removible,
monotonía temporal, extremos de franja y explicación del flujo GP/Arb.
No se cambiaron tablas, figuras ni pares de parámetros.

Siguen pendientes e_C, las derivadas y la integración del flujo mantenido
para cualquier candidato nuevo. No se presenta este paso como la validación
completa de las secciones 5--7 ni de todos los conductores tabulados.
