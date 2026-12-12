# Condition G2 for unforced annulus crossings

Let $\mathbb D=\{z\in\mathbb C:|z|<1\}$. Consider a family of pairs consisting of a conformal map from a planar domain $U$ onto $\mathbb D$ and a Borel probability measure on the space of curves, the continuous maps $[0,1]\to\mathbb C$ modulo increasing reparametrization with the Fréchet distance, carried by simple oriented curves $\gamma$ from marked boundary prime ends $a$ to $b$ with $\gamma((0,1))\subset U$. The map sends $a,b$ to $-1,+1$, respectively. Use a good parametrization: curves with the same initial segment up to reparametrization traverse that segment with the same clock. Let $\mathcal F_\tau$ be the right-continuous exploration filtration at a stopping time $0\le\tau\le1$.

For an annulus $A=\{z:r<|z-z_0|<R\}$, set $U_\tau=U\setminus\gamma[0,\tau]$. If the inner circle does not meet $\partial U_\tau$, set $A_\tau^{\mathrm u}=\varnothing$. Otherwise, $A_\tau^{\mathrm u}$ is the union of those connected components of $A\cap U_\tau$ that do not separate a neighborhood of the tip $\gamma(\tau)$ from a neighborhood of $b$ in $U_\tau$. An *unforced crossing* is a subarc of the remaining curve joining the two circles with interior in $A_\tau^{\mathrm u}$.

The family satisfies **Condition G2** if there is a single $C>1$ such that for every member law, every stopping time $\tau$, and every annulus with $0<Cr\le R$,

$$
\mathbb P\!\left(\gamma[\tau,1]\text{ makes an unforced crossing of } A\mid\mathcal F_\tau\right)<\tfrac12
\quad\text{almost surely}.
$$

## Depends on

- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Fréchet distance of curves](../../../ComputerScience/computational-geometry/curve-similarity/frechet-distance-of-curves.md)

## Proof depends on

None. This page defines a condition.

## Sources

- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [doi:10.1214/15-AOP1074](https://doi.org/10.1214/15-AOP1074), [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), §2.1.1, p. 14, Eq. (14) (the space of curves and its metric); §§2.1.2–2.1.3, pp. 15–17, Definition 2.3 and Eq. (16).
