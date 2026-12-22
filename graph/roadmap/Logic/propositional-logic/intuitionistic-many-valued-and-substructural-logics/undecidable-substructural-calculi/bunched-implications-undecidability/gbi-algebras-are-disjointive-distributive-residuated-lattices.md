# GBI-algebras are disjointive distributive residuated lattices

Every GBI-algebra, with its Heyting negation as the unary operation and without its implication and unit, is a disjointive distributive residuated lattice.

Let $(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ be a [GBI-algebra](gbi-algebras.md), and put $\neg x = x \to \bot$ for $x \in A$. Then $(A, \wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /)$ is a [disjointive distributive residuated lattice](disjointive-distributive-residuated-lattices.md).

## Remarks

The statement is an observation of the source (p. 46:5), which identifies (G)BI-algebras with their reducts when no confusion can arise. The negation is the intuitionistic negation $\neg x := x \to \bot$ of the Heyting algebra reduct, which satisfies the pseudocomplement law $x \wedge y \le \bot$ iff $y \le \neg x$ (p. 46:4).

## Depends on

- [GBI-algebras](gbi-algebras.md)
- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)
- [Heyting algebra semantics of intuitionistic propositional logic](../../intuitionistic-propositional-logic/heyting-algebra-semantics-of-ipc.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the paragraph after Definition 4 and the sentence after Definition 5 (pp. 46:4–46:5).
