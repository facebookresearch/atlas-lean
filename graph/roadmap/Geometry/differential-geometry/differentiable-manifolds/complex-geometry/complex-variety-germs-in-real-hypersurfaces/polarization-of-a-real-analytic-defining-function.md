# Local polarization of a real-analytic defining function

Let $p$ lie on a real-analytic hypersurface $M\subseteq\mathbb C^n$. Fix a real-analytic defining function $r:W\to\mathbb R$ on an open neighborhood $W$ of $p$: its zero set in $W$ is $M\cap W$ and $dr$ is nonzero there. Real analyticity means that locally $r$ is the sum of an absolutely convergent power series in the $2n$ real coordinates.

There is an open polydisc $U\subseteq W$ centered at $p$ such that, with $U^*=\{\bar z:z\in U\}$, there is exactly one holomorphic function $R:U\times U^*\to\mathbb C$ satisfying

$$R(z,\bar z)=r(z)\qquad(z\in U).$$

This function is the *polarization* of $r$. In the expansion of $r$ at $p$ in powers of $z-p$ and $\bar z-\bar p$, replace $\bar z$ by an independent variable $\zeta\in U^*$. The resulting series converges absolutely to $R(z,\zeta)$ throughout $U\times U^*$. Uniqueness concerns $R$ for the chosen $r$ and $U$, not the choice of polydisc.

## Depends on

- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [Real-analytic functions on open subsets of $\mathbb R^n$](../../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): here the real dimension is $2n$ and the convergence convention is absolute.
- [Polydisc](../../../../../Analysis/complex-analysis/several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md): each factor is an open disc of positive finite radius.
- [Absolute convergence at a polyradius](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/has-l1-bound.md): the radii here are the coordinate moduli of $z-p$ and $\zeta-\bar p$.
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the differential of $r$ is real, whereas $R$ is complex differentiable in all $2n$ complex variables jointly.

## Proof depends on

- [Holomorphic extension from a real coordinate domain](../../../../../Analysis/complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/holomorphic-extension-of-real-analytic-data-from-a-real-coordinate-domain.md): complexification in the real and imaginary coordinates before the change to $z$ and $\zeta$.
- [Preservation of absolute convergence under decreasing the radii](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/mono.md): the comparison of coordinate moduli in the product of polydiscs.
- [Weierstrass M-test](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): absolute bounds for the series on smaller closed polydiscs.
- [Analyticity of locally uniform limits of holomorphic functions](../../../../../Analysis/complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/analytic-on-nhd-of-tendsto-locally-unifo.md): the partial sums are polynomials in the independent variables.
- [Preconnectedness of convex sets](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/preconnectedness-of-convex-sets.md): for the domain $U\times U^*$ in the uniqueness assertion.
- [Uniqueness of holomorphic functions on the conjugate diagonal](uniqueness-on-the-conjugate-diagonal.md): the prescribed values are on the diagonal in $U\times U^*$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, Definition 3.1.1, p. 104, Proposition 3.1.3, p. 105, the change of variables and Lemma 3.1.4, pp. 106–107, the product of polydiscs immediately before Proposition 3.1.5 and the proposition itself, p. 107, and Remarks 3.1.6–3.1.7, p. 108. See also §1.2, Theorem 1.2.1, pp. 20–21, for holomorphy of power series, and §6.8, p. 198 and the opening of the proof of Theorem 6.8.5, p. 201, for the local defining function and the choice of polydisc.
