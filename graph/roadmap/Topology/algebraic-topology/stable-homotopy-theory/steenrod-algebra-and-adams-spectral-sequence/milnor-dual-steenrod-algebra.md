# Milnor dual Steenrod algebra

The graded dual $\mathcal{A}_* = \operatorname{Hom}_{\mathbb{F}_p}(\mathcal{A}_p, \mathbb{F}_p) \cong H_*(H\mathbb{F}_p; \mathbb{F}_p)$ is a free graded-commutative Hopf algebra over $\mathbb{F}_p$: $\mathbb{F}_2[\xi_1, \xi_2, \dots]$ for $p = 2$, and $\mathbb{F}_p[\xi_1, \xi_2, \dots] \otimes \Lambda(\tau_0, \tau_1, \dots)$ for odd $p$.

Because $\mathcal{A}_p$ is a finite-type cocommutative graded Hopf algebra over $\mathbb{F}_p$, its degreewise linear dual $\mathcal{A}_* = \bigoplus_{n \ge 0} \operatorname{Hom}_{\mathbb{F}_p}(\mathcal{A}_p^n, \mathbb{F}_p)$ is a commutative (graded-commutative) graded Hopf algebra, canonically isomorphic to $H_*(H\mathbb{F}_p; \mathbb{F}_p)$. Set $\xi_0 = 1$.

1. **Prime $p = 2$:** As a graded commutative $\mathbb{F}_2$-algebra,

$$
\mathcal{A}_* \cong \mathbb{F}_2[\xi_1, \xi_2, \xi_3, \dots], \qquad |\xi_k| = 2^k - 1,
$$

with coproduct dual to composition in $\mathcal{A}_2$ given by

$$
\Delta(\xi_k) = \sum_{i=0}^{k} \xi_{k-i}^{2^i} \otimes \xi_i.
$$

In particular, $\Delta(\xi_1) = \xi_1 \otimes 1 + 1 \otimes \xi_1$ and $\Delta(\xi_2) = \xi_2 \otimes 1 + \xi_1^2 \otimes \xi_1 + 1 \otimes \xi_2$.
2. **Odd prime $p$:** As a graded-commutative $\mathbb{F}_p$-algebra,

$$
\mathcal{A}_* \cong \mathbb{F}_p[\xi_1, \xi_2, \dots] \otimes_{\mathbb{F}_p} \Lambda_{\mathbb{F}_p}(\tau_0, \tau_1, \dots), \qquad |\xi_k| = 2(p^k - 1), \quad |\tau_k| = 2p^k - 1,
$$

with coproduct

$$
\Delta(\xi_k) = \sum_{i=0}^{k} \xi_{k-i}^{p^i} \otimes \xi_i, \qquad \Delta(\tau_k) = \tau_k \otimes 1 + \sum_{i=0}^{k} \xi_{k-i}^{p^i} \otimes \tau_i.
$$

## Expansion

Break Milnor's proof into: (1) definition of the dual coaction $\lambda^* \colon H^*(X; \mathbb{F}_p) \to H^*(X; \mathbb{F}_p) \widehat{\otimes} \mathcal{A}_*$ and verification that $\lambda^*$ is a ring homomorphism; (2) evaluation of $\lambda^*$ on the generator $x \in H^1(\mathbb{RP}^\infty; \mathbb{F}_2)$ (for $p=2$: $\lambda^*(x) = \sum_{k \ge 0} x^{2^k} \otimes \xi_k$) and on $u \in H^1(B\mathbb{Z}/p; \mathbb{F}_p)$, $v = \beta u \in H^2(B\mathbb{Z}/p; \mathbb{F}_p)$ (for odd $p$); (3) derivation of the coproduct formulas from coassociativity $(\lambda^* \otimes \mathrm{id}) \circ \lambda^* = (\mathrm{id} \otimes \Delta) \circ \lambda^*$; and (4) dimension comparison between polynomial/exterior monomials in $\mathcal{A}_*$ and the Serre–Cartan admissible basis of $\mathcal{A}_p$.

## Depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)

## Proof depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)
- [Cartan formula for Steenrod operations](cartan-formula-steenrod-operations.md)
- [Natural-number dimension of the dual space](../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/natural-number-dimension-of-the-dual.md)

## Sources

- J. W. Milnor, [“The Steenrod algebra and its dual”](https://doi.org/10.2307/1969932), *Annals of Mathematics* **67** (1958), 150–171, Theorems 2 and 3.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 3, Theorem 3.1.1.
