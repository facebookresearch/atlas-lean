# The average of a character is the dimension of the invariants

Let $G$ be a finite group and $k$ a field in which $|G|$ is invertible, and let $\rho$ be a representation of $G$ on a finite-dimensional $k$-vector space $V$ with character $\chi_\rho$. Then

$$
\frac{1}{|G|} \sum_{g \in G} \chi_\rho(g) = \dim_k V^G,
$$

where $V^G = \{v \in V : \rho(g) v = v \text{ for all } g\}$ is the subspace of invariants and the dimension is read in $k$.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, proof of Theorem 3.8, p. 37 (over $\mathbb{C}$; the general field follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Representation.card_inv_mul_sum_char_eq_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Character.lean#L114 "Representation.card_inv_mul_sum_char_eq_finrank").
