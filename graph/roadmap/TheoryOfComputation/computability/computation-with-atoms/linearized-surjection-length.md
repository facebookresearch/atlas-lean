# Equivariant surjections do not increase linearized length

Let $P$ and $Q$ be equivariant sets over the same oligomorphic atom structure,
so its automorphism group $G$ has finitely many orbits on tuples of each fixed
finite size. Let $K$ be any field with trivial atom action. Suppose
$f:P\to Q$ is surjective and commutes with the $G$-actions. For such a set
$X$, the free vector space $\operatorname{Lin}_K(X)$ has basis $e_x$ indexed
by $x\in X$, with the action $g e_x=e_{gx}$ extended linearly. If $\ell$
counts the supremum of strict-inclusion chain lengths among invariant
subspaces, then

$$
\ell(\operatorname{Lin}_K(Q))\le \ell(\operatorname{Lin}_K(P)).
$$

The inequality uses the extended natural numbers, with $\infty$ for
unbounded length; no finite-length assumption is needed. The empty basis
gives the zero space of length zero.

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Length of a module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [Subrepresentations and monoid-algebra submodules](subrepresentations-and-monoid-algebra-submodules.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), Definition 4.1, Lemma 4.3(iii), and Appendix A.
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Module.length_le_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L200), for the corresponding module-length inequality.
