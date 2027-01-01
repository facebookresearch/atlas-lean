# Tuple covers of single atom orbits

Let the atom structure be either the equality atoms $(\mathbb N,=)$ or the
ordered atoms $(\mathbb Q,<)$, with its full automorphism group $G$. Let $X$
be a nonempty set with a $G$-action consisting of one orbit and with every
element finitely supported. A finite set of atoms supports an element when
every automorphism fixing those atoms pointwise also fixes that element.
Let $k$ be the minimum size of a support of an element of $X$; the value is
the same at each element of the orbit.

There is a $G$-equivariant surjection onto $X$ from the $k$-tuples of pairwise
distinct atoms in the equality case, and from the strictly increasing
$k$-tuples in the ordered case. The domain uses the coordinatewise action.
For $k=0$ the domain is the singleton containing the empty tuple.

## Depends on

- [Atom dimension of an equivariant orbit-finite set](atom-dimension.md)

## Proof depends on

- [Homogeneity of countable dense order atoms](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-02/part-05/exists-rel-aut-of-cmp.md)

## Sources

- M. Bojańczyk, J. Fijalkow, B. Klin and J. Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §2 and the single-orbit steps in the proofs of Theorem 4.8 and Corollary 4.9.
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.Perm.exists_smul_eq_embedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L513) and the permutation action's multiple transitivity, for the equality case.
