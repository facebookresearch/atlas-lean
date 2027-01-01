# Length recurrence for ordered-atom tuple spaces

Let $K$ be any field with trivial atom action and $T_k$ the strictly increasing
$k$-tuples in $(\mathbb Q,<)$, for $k\ge 0$. The order automorphisms of the
rationals act on the free space $\operatorname{Lin}_K(T_k)$ by renaming the
coordinates of its basis tuples. Write $\ell_k$ for the supremum of the numbers
of strict inclusions in chains of subspaces invariant under that action.

Every $\ell_k$ is finite. The base value is $\ell_0=1$ because $T_0$ has just the
empty tuple. For $k\ge 1$ the lengths satisfy

$$
\ell_k\le 1+k\ell_{k-1}.
$$

## Depends on

- [Orbit-finitely spanned vector spaces](orbit-finitely-spanned-vector-spaces.md)
- [Length of a module](../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [Cog extraction in ordered-atom tuple spaces](ordered-atom-cog-extraction.md)
- [Balanced ordered-atom vectors are spanned by cogs](balanced-ordered-atom-vectors-span-cogs.md)
- [Homogeneity of countable dense order atoms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-05/exists-rel-aut-of-cmp.md)
- [Subrepresentations and monoid-algebra submodules](subrepresentations-and-monoid-algebra-submodules.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), Definition 4.1 and Lemma 4.5, including the gap-sum maps and the use of Lemma 4.3(i).
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Module.length_eq_add_of_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L167), [`Module.length_le_of_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L194), and [`Module.length_pi_of_fintype`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L213) supply the corresponding module-length rules.
