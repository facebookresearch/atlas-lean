# Character of the dual representation at an element is the character at its inverse

Let $G$ be a group, $k$ a field, and $\rho$ a representation of $G$ on a finite-dimensional $k$-vector space $V$, with character $\chi_\rho$. Let $\rho^*$ be the dual representation of $G$ on the dual space $V^* = \operatorname{Hom}_k(V, k)$, which sends $g \in G$ to the map $f \mapsto f \circ \rho(g^{-1})$. Then for every $g \in G$,

$$
\chi_{\rho^*}(g) = \chi_\rho(g^{-1}).
$$

The group $G$ need not be finite. For a finite group over $\mathbb{C}$, the conjugate form is [Character of the dual representation](char-dual-eq-conj.md).

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>, §3.4, p. 36 (stated for representations of a group over the book's standing algebraically closed field; the statement above follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.char_dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Character.lean#L94 "Representation.char_dual"), with the dual representation [`Representation.dual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Basic.lean#L670 "Representation.dual").
