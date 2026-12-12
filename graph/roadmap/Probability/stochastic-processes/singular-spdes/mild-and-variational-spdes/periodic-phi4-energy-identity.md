# Even-power energy identity for the periodic Φ⁴₂ remainder

Let $v$ be a [mild periodic remainder](periodic-phi4-shifted-local-lifespan.md) on $(0,T]$ for the generator $\Delta-1$ and the drift $-F(v,A)$. Use its continuous coefficient paths and let $F(v,A)=\sum_{j=0}^3v^j A_{3-j}$, where $A_0=a_3>0$. All spatial integrals and $\|u\|_{L^r}=(\int_{\mathbb T^2}|u|^r\,dz)^{1/r}$ use Lebesgue measure on the unit period square. For positive times $\nabla v$ denotes the spatial gradient: its $j$-th component represents the distribution $\varphi\mapsto-\int_{\mathbb T^2}v\,\partial_j\varphi\,dz$ on smooth periodic tests. For an even integer $p\ge 2$, all $0<s<t\le T$ satisfy

$$
\begin{aligned}
\frac{\|v(t)\|_{L^p}^p-\|v(s)\|_{L^p}^p}{p}
= -\int_s^t\Big(& (p-1)\int_{\mathbb T^2}|v(r)|^{p-2}|\nabla v(r)|^2\,dz
+\|v(r)\|_{L^p}^p\\
&+\langle F(v(r),A_r),v(r)^{p-1}\rangle\Big)\,dr .
\end{aligned}
$$

Here $\langle\cdot,\cdot\rangle$ agrees with the real $L^2$ pairing on smooth functions and is its continuous Besov extension for distributional coefficients. The gradient factor $|v|^{p-2}$ is $1$ for $p=2$. The last pairing contains the nonnegative term $a_3\|v(r)\|_{L^{p+2}}^{p+2}$. The corresponding differential identity holds at $0<t<T$; the energy identity does not require that the distributional initial datum belong to $L^p$.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Short-time control for the shifted periodic Φ⁴₂ remainder](periodic-phi4-shifted-local-lifespan.md) (mild equation and coefficient convention)
- [Besov dual pairing on the torus](periodic-besov-dual-pairing.md)

## Proof depends on

- [Besov dual pairing on the torus](periodic-besov-dual-pairing.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md)

## Expansion

Record the positive-time regularity and weak integration by parts on the torus: in the spatial weak formulation, testing the Laplacian with $v^{p-1}$ gives $-(p-1)\int v^{p-2}|\nabla v|^2\,dz$ with no boundary term. State the regularity under which this power is an admissible test. Include the time-increment estimate used to identify the change in $\|v\|_{L^p}^p$ with the integral of the dual pairing; absence of an $L^p$ trace at time zero must not be used as a restriction on $x$.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), Proposition 3.5, (3.9)–(3.10), p. 1214, Remark 3.6 and (3.13), p. 1215, and Proposition A.8, p. 1242.
