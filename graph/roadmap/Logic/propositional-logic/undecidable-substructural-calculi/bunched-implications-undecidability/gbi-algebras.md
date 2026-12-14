# GBI-algebras

A GBI-algebra is defined as a Heyting algebra with a monoid structure on the same set whose multiplication has a left and a right division for the lattice order; it is the algebraic counterpart of the non-commutative variant of BI.

A *GBI-algebra* (generalized bunched implication algebra) is an algebra $(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ such that

1. $(A, \wedge, \vee, \to, \top, \bot)$ is a [Heyting algebra](../../intuitionistic-propositional-logic/heyting-algebra-semantics-of-ipc.md), with lattice order $\le$, greatest element $\top$ and least element $\bot$;
2. $(A, \cdot, 1)$ is a monoid: $\cdot$ is associative and $1 \cdot x = x = x \cdot 1$ for all $x \in A$; the multiplication need not be commutative;
3. $\backslash$ and $/$ are the left and right divisions of $\cdot$: for all $x, y, z \in A$,

    $$
    x \cdot y \le z \iff y \le x \backslash z \iff x \le z / y.
    $$

## Remarks

The source defines: "A GBI-algebra is an algebra of the form $\mathbf A = (A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ where $(A, \wedge, \vee, \to, \top, \bot)$ is a Heyting algebra, $(A, \cdot, 1)$ is a monoid, and $\backslash, /$ are the left and right divisions of $\cdot$; that is, for all $x, y, z \in A$, $x \cdot y \le z$ iff $y \le x\backslash z$ iff $x \le z/y$." (Definition 4, p. 46:4), after "The algebraic semantics of GBI-logic is given by residuated Heyting algebras, i.e., bounded residuated lattices with a Heyting implication (hence the underlying lattice is distributive). These algebras are called GBI-algebras" (p. 46:2).

## Depends on

- [Heyting algebra semantics of intuitionistic propositional logic](../../intuitionistic-propositional-logic/heyting-algebra-semantics-of-ipc.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 1 (p. 46:2) and Section 2, Definition 4 (p. 46:4).
