# Auditoría de Stirling y de los términos de Dirichlet

## Resultado y alcance

Se revisaron `elementaryball(v)`, `eq:Stirling_uniform_horizontal`,
`alphapl` y el enunciado y demostración de `lem:rtn_estimate` en
`manuscript/Main_derivatives_interpolation.tex`. El argumento es válido en
los dominios indicados. No hace falta modificar ese bloque del manuscrito,
las constantes del lema ni los parámetros numéricos.

La comparación principal es con las páginas 18--22 del PDF local
`Polymath2019.pdf`: Lemma 5.1 y Proposition 6.1. La rama de los términos
de Dirichlet de `lem:GaussianBound` y el desplazamiento `rtnchange` también
se comprobaron como dependencias locales. No se cierra aquí la rama del
resto integral, los coeficientes de Riemann--Siegel ni su deformación por calor.

## Stirling en el semiplano derecho

La prueba utiliza la cota de Polymath solamente en Re z>=0. Puede
comprobarse además desde DLMF 5.11.10--11, con K=2:

\[
 \Gamma(z)=\sqrt{2\pi}e^{(z-1/2)\log z-z}
 \left(1+\frac1{12z}+R_2(z)\right),\qquad
 |R_2(z)|\le\frac{c}{|z|^2},
\]

donde

\[
 c=\frac{(1+\pi^2/6)(1+2\sqrt2)}{16\pi^3}<0.0205.
\]

Para |z|>=1, el término relativo tiene módulo menor que uno. El test
geométrico da 1/(12|z|)+0.0205/|z|^2 <= 1/(12(|z|-0.246)). Aplicando
|log(1+w)|<=|w|/(1-|w|), el resto logarítmico queda acotado por
1/(12(|z|-0.246-1/12)) <= 1/(12(|z|-0.33)). La rama coincide con el
logaritmo analítico de Gamma por continuación desde el eje real positivo.

Fuentes comprobadas:

- https://dlmf.nist.gov/5.11.E10
- https://dlmf.nist.gov/5.11.E11
- La prueba de Lemma 5.1(v), página 19 del PDF local de Polymath.

## Extensión por reflexión

Para Re z<0 e Im z=v>=1, la fórmula de reflexión y la recurrencia de
Gamma dan, con las ramas especificadas en el manuscrito,

\[
 r_{\rm St}(z)=-r_{\rm St}(-z)-\log(1-e^{2\pi iz}).
\]

La igualdad logarítmica se fija sin un múltiplo de 2pi i por continuidad
desde el eje imaginario positivo: allí los dos valores del resto son
conjugados y su suma es -log(1-e^(-2pi v)), real. El dominio del segundo
cuadrante es conexo. La serie convergente del último logaritmo da
|log(1-e^(2pi i z))|<=1/(e^(2pi v)-1).

El término adicional se absorbe como indica el texto: v^2/(e^(6v)-1)
decrece para v>=1, 2pi>6 y e^6>115. Por tanto es menor que
1/(114v^2), y 1/114<0.17/12. A su vez,

\[
 \frac1{12(v-1/2)}-\frac1{12(v-0.33)}
 =\frac{0.17}{12(v-1/2)(v-0.33)}
 \ge\frac{0.17}{12v^2}.
\]

La conjugación cubre Im z<=-1. En el semiplano derecho, |z| es al menos
max(Re z,|Im z|); esto comprueba la forma con el máximo del enunciado.
Al sustituir z=(sigma+a+iT)/2, T>=2, se obtiene el error
1/(6(T-1)) de `eq:Stirling_uniform_horizontal`, para toda sigma real.
El factor (m/pi)^((s+a)/2) es explícito y no introduce otro error ni
una constante oculta dependiente del conductor.

La fórmula de reflexión de referencia es DLMF 5.5.3:
https://dlmf.nist.gov/5.5.E3.

### Por qué conservar esta extensión

La expresión con 1/(12(|z|-0.33)) del Lemma 5.1(v) impreso en Polymath
no puede trasladarse literalmente a todo el semiplano izquierdo con
Im z fijo. La reflexión deja un término que no tiende a cero cuando
Re z recorre enteros negativos de módulo creciente. Por ejemplo, en
z=-100+i el resto analítico es aproximadamente
0.0010359413444-0.0000083324168 i, mientras que esa cota en módulo es
aproximadamente 0.00083605. El control Acb registra la desigualdad estricta;
como la parte imaginaria del resto tiene módulo menor que pi, otro
logaritmo, que difiere en 2pi i, tampoco satisface esa cota.

Esta observación se refiere al dominio de esa fórmula impresa. No refuta
la cota final de Polymath ni pretende auditar todo su artículo. La versión
actual del manuscrito ya evita este problema: usa aquella cota en el
semiplano derecho y demuestra su propia cota horizontal por reflexión.
No se propone añadir esta discusión bibliográfica al artículo.

## Desplazamiento, Taylor y prefactor

Escribiendo s=sigma+iT y A_n=alpha_L(s)-log n, se tiene exactamente

\[
 \operatorname{Im}A_n
 =\tfrac12\arg(s+a)+\frac{T}{2|s+a|^2}>0
 \qquad(T>0).
\]

Todo el segmento desde s hasta s+sqrt(t)v+t A_n/2 permanece a altura
al menos T. Los polos de Gamma están en el eje real y no se cruzan al
desplazar el contorno. La cota de crecimiento de `r0nexpb` es uniforme en
la franja horizontal cerrada que se atraviesa; el factor gaussiano domina
exp(C|v|log(2+|v|)+C|v|). Así desaparecen las integrales de los extremos
y se justifica `rtnchange` para este término.

Además,

\[
 |\alpha_L'(s)|\le\frac1{2T}+\frac1{2T^2}
 \le\frac1{2(T-1)},
\]

también sobre el segmento desplazado. Taylor aplicado al logaritmo
analítico de M0 da un resto de módulo como máximo
|sqrt(t)v+t A_n/2|^2/(4(T-1)). La desigualdad
|u+w|^2<=2|u|^2+2|w|^2 produce los coeficientes tv^2/2 y t^2|A_n|^2/8.

El resto de Stirling aporta 1/6 en el numerador. Reemplazarlo por 1/2,
como hace el manuscrito, es conservador y válido. No se propone reducirlo
en esta auditoría, porque las cotas y programas posteriores usan esa elección.

El prefactor se simplifica por la identidad exacta

\[
 \frac t4(\alpha_L-\log n)^2-s\log n
 =\frac t4\alpha_L^2+\frac t4\log^2n
  -\left(s+\frac t2\alpha_L\right)\log n.
\]

Esto recupera precisamente Mt, b_n=exp(t log^2n/4) y el exponente del
lema. Si chi(n)=0, ambos lados del enunciado son cero; no se divide
por el carácter en ninguna parte.

## Integral gaussiana y dominio temporal

Con A=t^2|A_n|^2/8+1/2>=0 y z=t/(2(T-1)), se tiene 0<z<1/4, pues
T>2 y 0<t<=1/2. La mayorante se integra exactamente:

\[
 I=e^{A/(T-1)}(1-z)^{-1/2}.
\]

La desigualdad -log(1-z)<=z/(1-z) da

\[
 \log I\le\frac A{T-1}+\frac{t}{4(T-1-t/2)}
 \le\frac{A+t/4}{T-5/4}.
\]

Todos los denominadores son positivos. Para un error complejo E(v) con
|E(v)|<=B(v), la normalización de la medida gaussiana implica
|integral exp(E)-1|<=integral(exp(B)-1)=I-1. Este es el último paso
del lema y coincide con el procedimiento de Proposition 6.1 de Polymath.

El lema afirma t>0. Para este término, el límite t hacia cero se obtiene
por convergencia dominada usando la misma cota de crecimiento. Esto no
verifica por sí solo el límite del resto integral ni todo `EffectiveRSa`.
El parámetro D no entra en esta prueba: la uniformidad en sigma real
incluye las partes reales utilizadas para ambos valores de D del manuscrito.

## Controles y pendientes

El comando

```sh
.venv/bin/python scripts/audit_stirling_rtn.py --output audit/formulas/stirling_rtn/checks_new.json
```

realiza controles escalares, identidades y evaluaciones Acb. El archivo
`checks.json` de este paso registra 113 controles satisfactorios a 256 bits.
Las pruebas de dominio continuo son las desigualdades anteriores; no se
deducen de los puntos de control. No se ejecutaron regiones libres de ceros
ni se modificaron el TeX, los códigos de certificación o los resultados.

El siguiente bloque pendiente es la descomposición y las cotas de los
coeficientes y de RS_J, junto con su integración en `prop:RtN_rigorous`.
La procedencia de los restantes certificados y sus reutilizaciones sigue
siendo una tarea separada.
