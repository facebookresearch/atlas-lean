# Sudoku puzzles reduce to weakly expressible properties

Every Sudoku puzzle can be translated, by an algorithm, into a weakly expressible property of functions on $\mathbb{Z}^2 \times \mathbb{Z}/2\mathbb{Z}$ that is satisfiable exactly when the puzzle has a solution.

**Lemma (Greenfeld and Tao).** Take [Sudoku rules](sudoku-puzzles.md) and initial conditions whose digits are $0, \dots, s - 1$ for some $s \ge 1$, a rule given by its width and the list of its functions and an initial condition by its period and the list of its pairs, and [witnesses](expressible-and-weakly-expressible-properties.md) of weakly expressible $(\mathbb{Z}^2 \times \mathbb{Z}/2\mathbb{Z}, H_1)$-properties for finite [abelian groups](../../../../GroupTheory/group-basics/abelian-group.md) $H_1$, all coded by natural numbers through codings computable in both directions. There is a function $f \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations that sends the code of every such pair $(S, C)$ of a Sudoku rule $S$ and an initial condition $C$ to the code of a witness of a weakly expressible $(\mathbb{Z}^2 \times \mathbb{Z}/2\mathbb{Z}, H_1)$-property $P$, for some finite abelian group $H_1$, such that the $(S, C)$-Sudoku puzzle has a solution if and only if $P$ is satisfiable.

## Depends on

- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [Expressible and weakly expressible properties](expressible-and-weakly-expressible-properties.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion links pages showing that lifts to larger families of functions (Definition 6.5, p. 36) and conjunctions keep expressibility and weak expressibility, and that existential quantifications keep weak expressibility, with witnesses computed along the way (Lemma 6.6, pp. 36–37); for the expressibility of periodicity (Lemma 6.8, p. 37), of $e$-boolean functions (Definition 6.10 and Lemma 6.11, p. 38) and of periodized permutations (Lemma 6.13, pp. 39–40); for the weak expressibility of boolean constraints (Lemma 6.12, pp. 38–39); and for the weakly expressible property that the source builds from $S$ and $C$, with its equivalence to the solvability of the puzzle (Section 6.2, pp. 40–42).

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Theorem 6.4 (p. 36), proved in Sections 6.1 and 6.2 (pp. 37–42), in the numbering of that version.
