# The dual of a representation

Let $k$ be a commutative semiring, let $G$ be a group, and let $\rho$ be a representation of $G$ on a $k$-semimodule $V$ with commutative addition, that is, a homomorphism from $G$ to the monoid of the $k$-linear maps $V\to V$. The **dual representation** of $\rho$ is the representation of $G$ on $V^*=\operatorname{Hom}_k(V,k)$ that sends $g\in G$ to the map

$$
V^*\longrightarrow V^*,\qquad f\longmapsto f\circ\rho(g^{-1}).
$$

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011, for representations on finite-dimensional vector spaces; the place is §3.4, p. 36, of the preprint edition arXiv:0901.0827v5.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Basic.lean#L670 "Representation.dual").
