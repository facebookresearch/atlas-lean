# An overdamped free displacement meets equilibrium at most once

Consider the free equation $m x''+c x'+kx=0$ with $m,k,c>0$ and $c^2>4mk$. Put $p=c/(2m)$ and $r_{1,2}=-p\pm\sqrt{p^2-k/m}$. In the characteristic-root form of the displacement,

$$x(t)=C_1e^{r_1t}+C_2e^{r_2t},$$

suppose $C_1,C_2$ are not both zero. There is at most one time $t\ge0$ when $x(t)=0$, although $x(t)$ tends to zero as $t\to\infty$.

Both roots are negative because $0<\sqrt{p^2-k/m}<p$. If one coefficient vanishes, the other exponential never vanishes. Otherwise a zero requires $e^{(r_2-r_1)t}=-C_1/C_2$. Since $r_1\ne r_2$, the exponential on the left is strictly monotone and takes the specified value at most once.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../forced-damped-oscillator-and-resonance/mass-spring-damper.md): $x$ is measured from the spring’s equilibrium.
- [Damping rate of the forced-oscillator convention](../forced-damped-oscillator-and-resonance/atlas-damping.md): its rate is denoted by $p$ here.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Damping regimes of the mass–spring–damper](../forced-damped-oscillator-and-resonance/regime-iff.md): the overdamped condition makes the characteristic roots real and distinct.
- [The exponential product law](../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar case gives $e^{r_2t}/e^{r_1t}=e^{(r_2-r_1)t}$ in the zero equation.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): a positive ratio determines at most one real exponent; a nonpositive ratio is never an exponential.
- [Decaying exponential tends to zero](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): applies to each of the two negative-root modes.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §2.4.3, overdamping discussion and Figure 2.3, pp. 100–101, especially the zero equation across the page break; §2.2.1, Theorem 2.2.1(i), p. 85, for the distinct-root form.
