# Auditoría de derivadas e interpolación

## Resultado y alcance

Las cotas del lema `lem:derivative_bounds_L` son consistentes con la
derivación de las dos sumas finitas y con los programas conservados. No se
encontró un cambio de signo o un factor omitido que obligue a cambiar los
pares o certificados actuales. Se explicitan las hipótesis del truncamiento
fijo y se aclara el argumento de interpolación espacial.

La auditoría cubre el cálculo de derivadas, las mayorantes sobre cajas,
el movimiento de la frontera, el radio espacial y la geometría del índice M.
No vuelve a demostrar las entradas de contorno o Stirling, no reejecuta las
regiones completas y no cierra la procedencia de todos los certificados.

## Cálculo de las derivadas

Escribiendo L=log n y alpha_+=alpha_L(s_+), alpha_-=alpha_L(s_-), se tiene

\[
 \partial_xs_*^L(+)=-i/2-it\alpha_+'/4,\qquad
 \partial_xs_*^L(-)= i/2+it\alpha_-'/4,
\]

\[
 \partial_x\log\gamma^L
 =i(\alpha_-+\alpha_+)/2
 +it(\alpha_-\alpha_-'+\alpha_+\alpha_+')/4.
\]

El segundo sumando derivado tiene el factor
`partial_x log gamma - L partial_x s_*(-)`. Su módulo queda acotado por

\[
 (\mathcal A_L-L)/2
 +t(\mathcal A_L+L)/(4(x-2))
 \le \mathcal C_L\mathcal A_L+tL/(4(x-2)).
\]

Para el tiempo, los factores son exactamente

\[
 L(L-2\alpha_+)/4,\qquad
 [L(L-2\alpha_-)+\alpha_-^2-\alpha_+^2]/4.
\]

Las estimaciones de alpha y alpha' del manuscrito dan los factores impresos.
En particular, |alpha_-+alpha_+|<=A-pi/2 y |alpha_--alpha_+|<=D_L.
Se conserva M elevado a |kappa| al comparar los pesos de la segunda suma.
No se deriva el índice entero M: se deriva la continuación de la suma finita
con ese índice fijado. Basta 1<=M<=mx/(4pi); no hace falta que M sea el
truncamiento natural en toda la caja utilizada para interpolar.

El control de alpha no depende aquí de una aproximación de Gamma: alpha
es una función explícita. En sigma=0 y paridad impar, la cancelación puede
verse escribiendo su error como

\[
 \frac12\int_0^1\left(\frac1{u+iT}-\frac1{1+iT}\right)du,
\]

cuyo módulo es como máximo 1/(4T^2). En paridad par el error es exactamente
i/(2T). Integrar alpha' hasta 0<=sigma<=1 recupera la cota utilizada.
Las estimaciones de gamma y kappa se toman de `prop:magnitudes`.

## Cajas y extremos

La parte real inferior de s_*(+) aumenta con x, y los factores
q^(-y/2) y 1/(x-2) no aumentan. Para A se acotan por separado el logaritmo
en X+1 y el término racional en X. Los logaritmos de los pesos W_n y V_n
son bilineales en y,t. Son interpolaciones de sus cuatro valores de esquina,
por lo que su máximo se alcanza en una esquina. Los otros factores positivos
se acotan con el extremo temporal superior.

GP usa la ordenada superior 1 en estas mayorantes, incluso cuando se
selecciona un cap menor. Arb usa el cap seleccionado. Las expresiones coinciden
para D=1; para un cap menor la elección de GP es conservadora. GP prepara
pasos con derivadas sobre [t_actual,t_final_de_franja]; Arb vuelve a calcular
las derivadas sobre cada celda [t_j,t_(j+1)]. Ninguna elección autoriza usar
solo el valor de una derivada en el extremo izquierdo.

El radio espacial usa D_z de toda la franja. El transporte temporal usa
D_z y D_t de la celda concreta. Se comprobaron ambas distinciones contra
los programas y contra celdas guardadas de los replays m=4 y d=-7.

## Interpolación y número de vueltas

Cada lado tiene longitud a lo sumo uno; el punto de malla más cercano queda
a distancia <=1/(2n). Integrar la derivada espacial da D_z/(2n).
Entre dos valores aproximados consecutivos la distancia es <=D_z/n+2*eta.
Por ello, tanto cada media imagen real como su segmento poligonal quedan
en el disco de radio eta+D_z/(2n) alrededor del extremo más cercano.
El margen estricto mantiene el disco fuera de cero y justifica la homotopía.

Las abscisas recortadas son máximos o mínimos de funciones constantes y
afines: son Lipschitz con velocidad <=pi/4. Ambas ordenadas Y y U decrecen;
como U>=Y, la velocidad vertical queda acotada por 1/Y(t_derecho).
La suma pi/4+1/Y(t_derecho) acota la velocidad euclídea. La regla de la
cadena, válida casi en todas partes, y la integración dan el término
(D_t+velocidad*D_z)*paso. En la caja fija basta pi/4. Si sus lados tampoco
se recortan en x, este término horizontal es conservador.

Las bolas de Acb contienen los valores reales de la suma finita, incluido
el resto de Taylor. Sus cocientes encierran los incrementos de argumento;
el control dentro de (-pi/2,pi/2) y la integridad del número de vueltas
justifican aislar cero. Este paso no da información sobre el continuo sin
el control espacial anterior. La suma adicional de ETA_NUM es conservadora.

## M constante en las configuraciones actuales

Se comprobaron con Arb las 255 configuraciones distintas enlazadas a filas
que reportan verificación satisfactoria. Sobre cada caja completa,
los dos extremos de delta se separan del mismo par de enteros:

- 253 configuraciones tienen M=3989;
- las dos configuraciones de d=-395 tienen M=3988;
- ninguna de estas 255 configuraciones cambia de M dentro de la caja.

Esto es una comprobación de geometría de entradas guardadas, no una nueva
certificación de sus valores de f o de sus márgenes. La caja padre de d=-7
tiene además M=3989 en el replay documentado.

El argumento matemático por franjas también contempla M variable. Como
control geométrico adicional se usó el discriminante fundamental 200005,
que es 5*13*17*181 y es 1 módulo 4. Se eligió X para que una frontera de
truncamiento cruce x=X en t=1/8. Se comprobaron los intervalos activos y
las ramas pertinentes. No se evaluó una región libre de ceros para ese caso.

## Precaución para futuras franjas múltiples

El verificador histórico obtiene un rango inicial de M mediante punto flotante
y decide parte de los intervalos no reportados mediante una tolerancia 1e-40.
Los extremos impresos de tiempos y abscisas también se comparan con tolerancias.
Un control sintético exhibe una franja de duración 1e-50 que el nuevo núcleo
conserva y que la regla de intervalos omitidos con tolerancia 1e-40 no
detectaría. Estas reglas no son una demostración general para una franja
arbitrariamente corta o un extremo casi entero. No afectan a la separación estricta de M
que acaba de comprobarse para las configuraciones actuales.

El nuevo núcleo ofrece `certified_truncation_range` y `active_stripes`:
usa decisiones de enteros con intervalos, e informa que una decisión es
inconclusa si la bola cruza un entero o no permite decidir una duración.
No descarta silenciosamente intervalos pequeños. Debe incorporarse al flujo
general antes de anunciar cobertura rigurosa de futuros casos con M variable.
La evaluación de una frontera irracional debe utilizar sus fórmulas con
intervalos; una mera cercanía decimal no debe sustituir esa cobertura.

## Evidencia reproducible

Ejecutar desde la raíz del proyecto:

```sh
.venv/bin/python scripts/audit_derivatives.py
```

El informe `audit/formulas/derivatives/checks.json` registra 356 controles
satisfactorios. Incluye correspondencia con Arb y diagnósticos GP, derivadas
independientes mediante series de Acb, sumas completas con M=3989, controles
locales sobre cajas de intervalos, celdas guardadas y las 255 geometrías.
Las pruebas generales son las cuentas analíticas anteriores, no el número
de puntos de control. Se contrastó el cálculo con el Lemma 8.4 y el uso de
interpolación en la sección 8.4 del PDF local `Polymath2019.pdf`.

Los programas y certificados históricos siguen intactos. Los núcleos nuevos
no están sustituidos automáticamente en sus ejecuciones. Siguen pendientes
las entradas analíticas anteriores y la auditoría completa de procedencias,
composiciones y reutilizaciones de los certificados.
