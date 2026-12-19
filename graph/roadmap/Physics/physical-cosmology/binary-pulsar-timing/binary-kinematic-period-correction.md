# Combined kinematic correction to the period derivative

Assume twice differentiable barycenter paths at separation $d>0$, with accelerations $a_0,a_1$ due to the Galactic gravitational field alone. Let $\hat n$ point from the Solar System to the binary, $\mu$ be their relative proper motion and $c>0$ the speed of light. Use Solar System barycentric reception time $t$ for the observed period and binary barycentric emission time $\tau$ for the intrinsic period, paired at the same orbital phase with $dt/d\tau=1+v_R/c$ to first order, where $v_R$ is the signed radial velocity. The extrinsic derivative is $\dot P_b^{\mathrm{gal}}=dP_b^{\mathrm{obs}}/dt-dP_b^{\mathrm{intr}}/d\tau$. In the leading kinematic term use a common period $P_b>0$ and neglect relative corrections of order velocity divided by $c$ to that term. Then

$$
\dot P_b^{\mathrm{gal}}=P_b(A+S)=\frac{P_b}{c}\left[\hat n\cdot(a_1-a_0)+\mu^2d\right].
$$

Here $A$ is the projected Galactic acceleration divided by $c$ and $S$ the Shklovskii rate. The superscript $\mathrm{gal}$ includes **both** contributions. The projections of the in-plane and vertical parts of the relative acceleration, each divided by $c$, are denoted by $A_{\parallel}$ and $A_{\perp}$, respectively. They give $A=A_{\parallel}+A_{\perp}$.

## Depends on

- [Radial motion of a binary relative to the Solar System](binary-barycenter-line-of-sight.md)
- [First-order Doppler factor of an orbital period](first-order-orbital-doppler-factor.md)
- [Line-of-sight contribution from Galactic acceleration](galactic-acceleration-contribution.md)
- [Shklovskii contribution to the orbital period derivative](shklovskii-orbital-period-term.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): change the intrinsic period from emission time to reception time.

## Sources

- T. Damour and J. H. Taylor, [*On the orbital period change of the binary pulsar PSR 1913+16*](https://articles.adsabs.harvard.edu/pdf/1991ApJ...366..501D), Astrophysical Journal 366 (1991), 501–511, §II, (2.1)–(2.2), (2.8), p. 502, and §V after (5.6), p. 509 (frame conventions and accuracy of (2.2)).
- D. Pathak and M. Bagchi, [*Dynamical effects in the observed rate of change of the orbital and the spin periods of radio pulsars: Improvement in the method of estimation and its implications*](https://arxiv.org/pdf/1712.06590v2), Astrophysical Journal 868 (2018), 123; read in arXiv:1712.06590v2, whose numbering and pages are used: §2, (1)–(4) and the sum of absolute corrections, pp. 2–3, and (19), p. 9.
