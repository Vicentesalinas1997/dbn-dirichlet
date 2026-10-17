# Auditoría del resto integral y de su evolución por calor

## Resultado y alcance

Se revisaron la descomposición `prop:RtN_decomp`, las cotas de los
coeficientes (`thm:Cjk_bound`), la fórmula y las cotas de C0, la estimación
de `RS_J` (`thm:RSJk_bound`) y la demostración completa de
`prop:RtN_rigorous` en el manuscrito abierto. Las constantes y desigualdades
de ese bloque son compatibles con sus hipótesis. No se encontró un error
que obligue a modificar las cotas o repetir las regiones numéricas.

Se hizo una sola corrección de enunciado: escribir explícitamente
`sigma in R, T>0` en `prop:RtN_decomp`. Antes decía `sigma, T>0`, que
podía restringir ambas variables a valores positivos. La prueba permite
sigma real, y esa extensión es necesaria cuando se integra sobre toda
la recta. El cambio exacto y los hashes están en
`audit/formulas/integral_remainder/manuscript_changes.json` y
`manuscript.patch`. Ninguna otra línea del TeX se cambió en este paso.

La comparación principal usa el PDF local de Polymath, pp. 22--29,
Propositions 6.2--6.3, y el artículo de Arias de Reyna de 2011,
Theorems 4.1--4.2, pp. 999--1003. No se trata de una auditoría completa
de esos artículos ni de todas las dependencias del manuscrito.

## Fórmula de partida y normalización

La fórmula de Siegel con este mismo núcleo W se encuentra también,
con una demostración, en S. Tyagi, *Double Exponential method for Riemann
Zeta, Lerch and Dirichlet L-functions*, arXiv:2203.02509v2, §4,
ecuaciones (24)--(30). Se comprobó la página 9 visualmente para no
perder las conjugaciones durante la extracción del texto:
https://arxiv.org/pdf/2203.02509.

En esa normalización C=sum chi(n) exp(-2pi i n/m) y
rho=i^(-a/2) C^(-1/2) m^(1/4). Para el carácter real primitivo,
C=(-i)^a sqrt(m); con las raíces compatibles resulta rho=1. El factor
(m/pi)^(a/2) que añade el manuscrito es positivo, constante respecto
de s, y multiplica ambos sumandos de la identidad. Se obtiene exactamente
`xi_L`, con la conjugación de mu(1-conj(s)), y el mismo núcleo cotangente.

Esto verifica la normalización mediante una fuente primaria accesible.
No se ha leído directamente el artículo original de Siegel de 1943:
el DOI 10.2307/1968761 conduce a JSTOR sin entregar el texto completo.
La referencia original se conserva; comprobar su número de ecuación o
página exacta sigue siendo una tarea bibliográfica. El archivo local
`LibroSiegelRiemannFormula.pdf` es el artículo de O'Sullivan de 2023,
no una copia del original de Siegel.

## Descomposición en el punto de silla

Con delta=sqrt(mT/(2pi)), N=m floor(delta/m) y M=floor(delta),
se cruzan exactamente los polos N+1,...,M. El residuo del integrando
dividido por 2pi i es chi(n)n^(-s). Bajo x=delta+z, la parte exponencial
constante es exp(-s log delta+i pi delta^2/m), y la parte cuadrática
que queda fuera de g es exp(2pi i z^2/m). Ambos factores dan el U y
la potencia delta^(-sigma) impresos.

La sustitución x=N+m/2+imv/2 da x-delta=i(mv-ip)/2 y
dx/(2pi i)=m dv/(4pi). Además tau=1/(4sqrt(pi)delta). Estos factores
recuperan la definición de C_j y del resto sin una potencia de m
o un factor 2 omitidos. La parametrización usada después para valores
absolutos invierte la orientación de la misma recta; no altera las cotas.

Los coeficientes conservan implícitamente la rama fijada por N. La
identidad W(x+N)=(-1)^N W(x), porque N es múltiplo de m, explica por
qué no hay que insertar de nuevo una fase externa dependiente de N.
La notación abreviada de C_j no autoriza a identificar valores de
ramas diferentes sin su fase o residuo correspondiente.

## Coeficientes y los dos momentos gaussianos

La transformación zeta=-2iz xi da precisamente
f(zeta)=-log(1-zeta)/zeta^2-1/zeta-1/2, como en Arias de Reyna.
La identidad

\[
 1+f(\zeta)=\frac12+\int_0^1\frac{u}{1-u\zeta}\,du
\]

implica Re(1+f)>=h_r=1/2+1/r-log(1+r)/r^2 en |zeta|=r<1,
y h_r>=h_0=3/2-log 2. Sobre la recta exterior,

\[
 |W(\delta+im e^{-i\pi/4}x/2)|
 \le\frac{\varphi(m)}m\left(\pi+\frac{4\sqrt2}{|x|}\right).
\]

El término constante y el término 1/|x| generan, respectivamente,
Gamma((j+1)/2) y Gamma(j/2). Evaluarlos da la constante impresa.
La razón Gamma(j/2)/Gamma((j+1)/2) decrece para j>=1 y es sqrt(pi)
en j=1. Las elecciones r=8/9 para sigma>0 y r hacia 1 para sigma<=0
dan los factores 9^sigma y 2^(-sigma), respectivamente.

La cota común más débil se obtiene comparando escalas. En j=1 y m=3,
el prefactor normalizado ya es menor que 2/5; disminuye al aumentar m,
y cada potencia adicional de la razón (7.49 h_0)^(-1/2)<1 mejora la
comparación. Esto justifica el mismo c_1(0) que se usa luego en RS_J.
Cerca de x=0 el producto tiene orden O(|x|^(j-1)); es integrable para
j>=1 y permite tomar ambos límites laterales por convergencia dominada.

## Coeficiente principal C0

Se verificaron los signos y jacobianos de la relación de traslación
J(delta+m)=J(delta)-R y de la expresión con
rho=(-1)^m exp(-4pi i delta). Su combinación da
(1-rho)J=R-rho K_m, tal como en la fórmula cerrada. El signo menos
de la gaussiana orientada NE a SW y la fase exp(-i pi/8) son compatibles.
La aparente singularidad en rho=1 se elimina por continuación en una
rama de contorno fijo. Las derivadas que se usan en l'Hopital coinciden
con las sumas exponenciales, y el salto al cruzar un entero es el residuo
correspondiente con signo negativo.

Para la cota uniforme, el contorno fijo que cruza en M+1/2 permanece a
distancia de las clases de polos dada por los semienteros j+1/2.
La cota del cotangente da la función par decreciente Omega. La
convolución con una gaussiana también par decreciente se maximiza en
el centro. La integración resultante produce

\[
 g_m(a)=\frac{\sqrt m}{2\sqrt2 a}
  \operatorname{erf}\!\left(\sqrt{2\pi/m}\,a\right)
  +\frac12 E_1(2\pi a^2/m).
\]

Si A(a)=integral_0^a exp(-2pi u^2/m) du, entonces
g_m'(a)=-A(a)/a^2 y g_m''(a)=(2A(a)-a exp(-2pi a^2/m))/a^3>0.
La convexidad justifica la suma por puntos medios usada para obtener
la cota logarítmica B_m^*. La singularidad logarítmica en cero es
integrable. También se comprobaron el momento con log u y la cola
exponencial que aparece al extender la primera integral al infinito.
La cota universal 3.33 sqrt(m) conserva el rango 3<=m<=400000 de la
auditoría anterior de tipo C. No se extiende aquí a conductores arbitrarios.

## Resto RS_J y dominio de las partes reales

Poniendo k=J+1, el contorno auxiliar L=1/2+exp(i pi/4)R separa el
corte [1,infinito) de 0 y -2iz tau. El denominador tiene distancia al
menos 1/(2sqrt(2)). En el cierre izquierdo f=-1/2+O(1/|zeta|), de modo
que el arco es O(R^(-k-sigma)) y desaparece bajo las hipótesis del teorema.

Las cuatro cotas h>0.43, G<7.49, integral_L G<9.58 y Q<5.79 se
contrastaron con la prueba de Theorem 4.2 de Arias de Reyna,
después de (4.9). Son el mismo f y la misma recta, con otra
parametrización, y los redondeos del manuscrito son hacia fuera.
Se usan como estimaciones publicadas: no se afirma haber realizado una
nueva certificación de sus extremos e integral mediante intervalos.

Para sigma<0 se mantiene r=-sigma real. Entonces

\[
 |1-\zeta|^r G^{k/2}=Q^{r/2}G^{(k-r)/2},\qquad k-r\ge2.
\]

Esta es la justificación de la hipótesis J+sigma>=1, algo menos
restrictiva que redondear -sigma a un entero antes de estimar. No se
obtiene solamente copiando el enunciado de la fuente. La integración
de los dos momentos deja el prefactor máximo

\[
 \frac{9.58}{7.49}
 \left(\frac1{2\pi^{3/2}\sqrt{0.43m}}+\frac4{\pi^{5/2}}\right)
 <\frac25\qquad(m\ge3).
\]

Los factores en sigma se debilitan válidamente a 9^sigma y 2^(-sigma).
La mayorante es O(|x|^(k-1)) en cero. Esto justifica Fubini y los
valores continuados que se declaran, sin ignorar un polo del núcleo.

## Integración por calor

El desplazamiento gaussiano usa T'=T+pi t/8 y recorre una franja
horizontal de altura positiva. La rama integral de `lem:GaussianBound`
es suficiente: sobre una recta que cruza entre N y N+1, el núcleo está
acotado y la gaussiana de x domina las potencias x^(-sigma). La cota
de crecimiento es exp(O((1+|sigma|)log(2+|sigma|))), uniforme en esa
franja compacta de alturas; la gaussiana del calor domina ese crecimiento.
No se cruza un polo de Gamma ni el corte logarítmico en el desplazamiento.

Con u=sigma+sqrt(t)v y S=T'-1, Stirling y Taylor dan

\[
 |\eta_v|\le\frac{u^2}{4S}+\frac{|u|}{2T'}+\frac1{6S}
 \le\frac{u^2/2+5/12}{S}.
\]

La cancelación de la fase deja e^(pi i sigma/4), no una fase dependiente
de u. El promedio gaussiano del último mayorante menos uno es

\[
 \varepsilon=
 \frac{\exp(5/(12S)+\sigma^2/(2S-t))}{\sqrt{1-t/(2S)}}-1
 \le\exp\!\left(\frac{12\sigma^2+13}{24(T-5/4)}\right)-1.
\]

Todos los denominadores son positivos para T>=240 y 0<t<=1/2.
Para A=12sigma^2+13<=25, la desigualdad 24(T-5/4)>=A(A+1)
también comprueba el reemplazo racional con numerador 12sigma^2+14.
Se conserva la resta de uno; eliminarla agrandaría indebidamente esta
contribución en relación con los cálculos guardados.

Escribiendo q=delta b_1=sqrt(T'/7.49)>5 y L=floor(q^2)>=30,
la elección J(u)=1 si u>=0 y max(floor(-u)+3,L) si u<0 satisface
la condición de RS_J en toda la recta. La relación entre términos a
distancia dos es (j+1)/(2q^2)<=1/2 hasta L+1. La separación en índices
pares e impares da la suma finita <=1/(q-3/2).

Los dos promedios restantes se calculan completando el cuadrado. Con
lambda=log9 y lambda=-log2 sus factores gaussianos son, respectivamente,
menores que 2 y 8/7. Los numeradores del exponente residual son menores
que 2, uniformemente para 0<=sigma<=1 y t<=1/2.

Para la cola adicional j>=L+2>=32, u<=4-j<=-28. Su integral está
acotada por exp(-(j-4)^2+(j-4)). La desigualdad
Gamma((j+1)/2)<=j^j y log j<=j/4 da un producto <=1. La suma que
queda es geométrica y se absorbe en
c_1(0)2^(-sigma) exp(2/(T-5/4))/(16(q-3/2)). Finalmente
8/7+1/16<5/4 produce exactamente la constante impresa. No se precisa
estimar esta cola mediante una muestra numérica.

## Comprobaciones reproducibles y pendientes

`scripts/audit_integral_remainder.py` comprueba constantes, identidades
gaussianas y puntos de control a 256 bits. Registra aparte que no verifica
de nuevo las cotas globales publicadas de la recta de Arias de Reyna.
Para reproducir los controles sin sobrescribir el registro:

```sh
.venv/bin/python scripts/audit_integral_remainder.py --output audit/formulas/integral_remainder/checks_new.json
```

Las pruebas uniformes son los argumentos analíticos revisados, no las
muestras del script. No se ejecutaron búsquedas ni regiones (a), (b), (c),
y no se alteraron los programas de certificación, certificados, tablas o
figuras. El parámetro D no entra en este bloque; sólo restringe después
el dominio de evaluación de unas fórmulas que aquí son las mismas.

Quedan separados de este paso: la correspondencia de todas las salidas
históricas con sus productores, las cadenas de reutilización de certificados,
una prueba numérica completa con cambio de M y el paquete privado completo
para revisores. Tampoco se declara cerrada la revisión de dinámica de
ceros, de la sección de distribución ni de otras secciones del artículo.
