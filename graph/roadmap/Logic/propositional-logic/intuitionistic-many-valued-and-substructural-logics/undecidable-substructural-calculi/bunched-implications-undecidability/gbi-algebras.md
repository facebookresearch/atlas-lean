# GBI-algebras

A GBI-algebra is defined as a Heyting algebra with a monoid structure on the same set whose multiplication has a left and a right division for the lattice order; it is the algebraic counterpart of the non-commutative variant of BI.

A *GBI-algebra* (generalized bunched implication algebra) is an algebra $(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ such that

1. $(A, \wedge, \vee, \to, \top, \bot)$ is a [Heyting algebra](../../intuitionistic-propositional-logic/heyting-algebra-semantics-of-ipc.md), with lattice order $\le$, greatest element $\top$ and least element $\bot$;
2. $(A, \cdot, 1)$ is a monoid: $\cdot$ is associative and $1 \cdot x = x = x \cdot 1$ for all $x \in A$; the multiplication need not be commutative;
3. $\backslash$ is the left division and $/$ the right division of $\cdot$, that is, for all $x, y, z \in A$,

    $$
    x \cdot y \le z \iff y \le x \backslash z \iff x \le z / y.
    $$

## Remarks

The definition is Definition 4 of the source (p. 46:4). The source introduces GBI-algebras as the algebras of the algebraic semantics of GBI-logic, the residuated Heyting algebras, that is, bounded residuated lattices equipped with a Heyting implication, whose lattice reduct is then distributive (p. 46:2).

## Depends on

- [Heyting algebra semantics of intuitionistic propositional logic](../../intuitionistic-propositional-logic/heyting-algebra-semantics-of-ipc.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 1 (p. 46:2) and Section 2, Definition 4 (p. 46:4).
