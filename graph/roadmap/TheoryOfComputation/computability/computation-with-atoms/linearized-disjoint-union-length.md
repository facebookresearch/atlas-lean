# Length of a linearized disjoint union

Let $P$ and $Q$ be equivariant sets over the same oligomorphic atom
structure, so the automorphism group $G$ has finitely many orbits on tuples
of each fixed finite size. Let $K$ be any field, with trivial atom action.
For a set $X$ with a $G$-action, let $\operatorname{Lin}_K(X)$ be the free
vector space of finitely supported linear combinations of its basis elements
$e_x$, with $g e_x=e_{gx}$. Write $\ell(V)$ for the supremum of the numbers
of strict inclusions in chains of $G$-invariant subspaces of $V$.

For the disjoint union $P\sqcup Q$, with the action preserving the two tags,

$$
\ell(\operatorname{Lin}_K(P\sqcup Q))
=\ell(\operatorname{Lin}_K(P))+\ell(\operatorname{Lin}_K(Q)).
$$

The lengths take values in the extended natural numbers: an unbounded
length is $\infty$, and a sum with $\infty$ is $\infty$. An empty summand
contributes zero.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Length of a module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [Subrepresentations and monoid-algebra submodules](subrepresentations-and-monoid-algebra-submodules.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), Definition 4.1, Lemma 4.3(ii), and Appendix A.
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Module.length_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L207), for the corresponding module-length law.
