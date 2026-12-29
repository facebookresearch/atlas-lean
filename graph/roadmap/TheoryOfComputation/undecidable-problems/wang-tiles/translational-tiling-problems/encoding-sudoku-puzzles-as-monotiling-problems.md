# Sudoku puzzles can be encoded as monotiling problems

Every Sudoku puzzle can be translated, by an algorithm, into the question whether one finite tile tiles a periodic subset of a group $\mathbb{Z}^2 \times G_0$ with $G_0$ finite.

**Lemma (Greenfeld and Tao).** Take [Sudoku rules](sudoku-puzzles.md) and initial conditions whose digits are $0, \dots, s - 1$ for some $s \ge 1$, a rule given by its width and the list of its functions and an initial condition by its period and the list of its pairs, and finite [abelian groups](../../../../GroupTheory/group-basics/abelian-group.md) $G_0$, sets $E \subseteq G_0$ and finite sets $F \subseteq \mathbb{Z}^2 \times G_0$ given as on the page on [translational tilings](translational-tilings-by-finitely-many-tiles.md), all coded by natural numbers through codings computable in both directions. There is a function $f \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations that sends the code of every such pair $(S, C)$ to the code of a triple $(G_0, E, F)$ such that the $(S, C)$-Sudoku puzzle has a solution if and only if $F$ tiles $\mathbb{Z}^2 \times E$.

## Depends on

- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for expressible and weakly expressible properties of functions $\alpha \colon G \to H$, for $G$ finitely generated and $H$ finite abelian, given by systems of functional equations $\biguplus_{j} (\alpha(x + h_{i,j}) + E_{i,j}) = E'_i$ for all $x \in G$ (Definition 6.1, pp. 33–35); for Proposition 6.3 (pp. 35–36), by which every weakly expressible property is satisfiable exactly when a single tile computed from it tiles a periodic set; and for Theorem 6.4 (p. 36), by which solvability of an $(S, C)$-Sudoku puzzle is equivalent to satisfiability of a weakly expressible property over $\mathbb{Z}^2 \times \mathbb{Z}/2\mathbb{Z}$ computed from $S$ and $C$.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Theorem 3.3 (p. 12), proved in Section 6 (pp. 33–42), in the numbering of that version.
