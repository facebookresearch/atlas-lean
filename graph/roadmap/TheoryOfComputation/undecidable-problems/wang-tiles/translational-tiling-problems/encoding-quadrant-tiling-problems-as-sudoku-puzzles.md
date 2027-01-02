# Quadrant tiling problems reduce to Sudoku puzzles

Every quadrant tiling problem with at least one tile type can be translated, by an algorithm, into a Sudoku puzzle that has a solution exactly when the tiling problem does.

**Lemma (Greenfeld and Tao).** Take [quadrant tiling instances](../quadrant-tiling/quadrant-tiling-problem.md) $(T, H, V)$ whose tile types are $0, \dots, m - 1$ for some $m \ge 1$, with $H$ and $V$ given as lists of pairs, and [Sudoku rules](sudoku-puzzles.md) and initial conditions whose digits are $0, \dots, s - 1$ for some $s \ge 1$, a rule given by its width and the list of its functions and an initial condition by its period and the list of its pairs, all coded by natural numbers through codings computable in both directions. There is a function $f \colon \mathbb{N} \to \mathbb{N}$ computed by a [multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary representations that sends the code of every such instance $(T, H, V)$ to the code of a pair $(S, C)$, made of a Sudoku rule $S$ together with an initial condition $C$, for which $(T, H, V)$ has a solution exactly when the $(S, C)$-Sudoku puzzle has one.

## Depends on

- [The quadrant tiling problem](../quadrant-tiling/quadrant-tiling-problem.md)
- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decorated p₁ × p₂-adic Sudoku rules](decorated-p1-p2-adic-sudoku-rules.md)
- [Decorated Sudoku solutions with non-constant columns encode quadrant tilings](decorated-sudoku-solutions-encode-quadrant-tilings.md)
- [An initial condition of period p₁p₂ detects non-constant columns](initial-condition-detects-non-constant-columns.md)

## Expansion

A good expansion adds a page for the computability of the map sending a quadrant tiling instance, as a domino set $R$, to the decorated rule $S^R$ of Definition 5.1 (p. 28), for two fixed distinct primes $p_1, p_2 > 48$ such as $53$ and $59$ (p. 27), and to the initial condition of period $p_1 p_2$ (pp. 32–33); the source states this computability as part of Theorem 3.2 and gives no separate argument for it.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Theorem 3.2 (p. 12), whose proof at the end of Section 5 (pp. 32–33) combines Proposition 5.2 (p. 28) with an initial condition of period $p_1 p_2$, in the numbering of that version. The source states it for domino sets $(W, R_1, R_2)$, with a nonempty finite set $W$ of pips and horizontal and vertical domino sets $R_1, R_2 \subseteq W \times W$, and for domino functions on $\mathbb{N}^2$ (Definitions 2.1 and 2.2, pp. 7–8); these are the quadrant tiling instances with $T = W$, $H = R_1$ and $V = R_2$, and their solutions.
