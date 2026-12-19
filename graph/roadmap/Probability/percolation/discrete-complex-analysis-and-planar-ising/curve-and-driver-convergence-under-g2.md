# Curve and Loewner driver convergence under Condition G2

Let $(\gamma_n)$ be simple random curves in the upper half-plane $\mathbb H$, from $0$ to $\infty$, parametrized by half-plane capacity in the convention $g_t(z)=z+2t/z+O(z^{-2})$. Let $(W_n)$ be their real chordal Loewner driving processes. Suppose the family satisfies Condition G2. Equip the closure of $\mathbb H$, with $\infty$ added, with the bounded metric $d(z,w)=|\psi(z)-\psi(w)|$, where $\psi(z)=(z-i)/(z+i)$ and $\psi(\infty)=1$, so that $\psi$ sends $0,\infty$ to $-1,+1$.

Then the laws of $W_n$ are tight for locally uniform convergence on $[0,\infty)$. The laws of $\gamma_n$ are tight both for the uniformly reparametrized curve metric and for locally uniform convergence of the capacity-parametrized paths on $[0,\infty)$. Weak convergence in any one of these three topologies implies weak convergence in the other two. The limits agree: the limiting curve is driven by the limiting process. In the reparametrized curve metric, the distance of two curves is the Fréchet distance of their images under $\psi$: the infimum of the uniform distance over orientation-preserving reparametrizations of the two paths from start to finish.

## Depends on

- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)
- [Solution of the Loewner equation on a set of times](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-loewner-solution-on.md)
- [Half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Tight family of probability measures](../../convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Fréchet distance of curves](../../../ComputerScience/computational-geometry/curve-similarity/frechet-distance-of-curves.md)

## Proof depends on

- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)
- [Solution of the Loewner equation on a set of times](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-loewner-solution-on.md)

## Expansion

Separate the uniform curve-regularity estimate, the strict increase and divergence of capacity for subsequential limits, and the comparison of the driving processes with their curves. Theorem 1.5 and §3 locate these prerequisites.

## Sources

- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [doi:10.1214/15-AOP1074](https://doi.org/10.1214/15-AOP1074), [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), pp. 8–9, Theorem 1.5 and Corollary 1.7, with the bounded metric on $\mathbb H$ of p. 9 (any bounded metric, for instance through a map onto $\mathbb D$); §3 for the proof. The comparison of all three topologies is Corollary 1.7.
