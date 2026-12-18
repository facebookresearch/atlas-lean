# Orbit-finitely spanned vector spaces

A vector space with atoms is orbit-finitely spanned when a set containing only finitely many orbits spans it. Linear combinations remain finite. Neither finite ordinary dimension nor the existence of an orbit-finite basis is part of the definition.

Fix a field $K$ on which atom renamings act trivially. The carrier is a set with atoms, and addition and scalar multiplication are finitely supported maps. An orbit-finite subset $X$ spans $V$ when every vector is a finite linear combination of vectors in $X$. For an orbit-finite set $Q$, write $\operatorname{Lin}_K(Q)$ for the free vector space with basis $e_q$ indexed by $q\in Q$; renaming sends $e_q$ to $e_{\pi q}$. Coefficients in a vector are zero outside a finite set of indices. This is stronger than saying that a coefficient function is fixed by permutations fixing finitely many atoms: the constant-one function on infinitely many atoms is invariant but is not such a vector.

For equality atoms, the differences $e_a-e_b$ with $a\ne b$ form a single orbit of generators of their span. These generators are dependent: for three distinct atoms, $(e_a-e_b)+(e_b-e_c)=e_a-e_c$.

## Depends on

- [Nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md)
- [Orbit Finite](../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md)
- [Nondeterministic nominal automaton](../../undecidable-problems/automata-over-data-and-structures/nominal-automata/nominal-automata-and-residual-nominal-automata.md)
- [Equivariant elements of a nominal set](../../../ComputerScience/programming-language-semantics/nominal-sets/is-equivariant.md)

## Proof depends on

None.

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, definition of $\operatorname{Lin} Q$; §6, Example 6.1 and Definition 6.3.
