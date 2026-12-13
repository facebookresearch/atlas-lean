# Character of a tensor product of representations

Let $G$ be a monoid, $k$ a field, and $\rho$ and $\sigma$ representations of $G$ on finite-dimensional $k$-vector spaces $V$ and $W$, with characters $\chi_\rho$ and $\chi_\sigma$. Let $\rho \otimes \sigma$ be the tensor product representation of $G$ on $V \otimes_k W$, which sends $g \in G$ to $\rho(g) \otimes \sigma(g)$. Then its character is the pointwise product of the two characters: for every $g \in G$,

$$
\chi_{\rho \otimes \sigma}(g) = \chi_\rho(g)\, \chi_\sigma(g).
$$

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>, §3.4, p. 37 (stated for representations of a group over the book's standing algebraically closed field; the statement above follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.char_tensor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Character.lean#L69 "Representation.char_tensor"), with the tensor product representation [`Representation.tprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Basic.lean#L618 "Representation.tprod").
