# Programming the line and column constraints

The construction in §6.2 of Greenfeld and Tao encodes the digit alphabet $\Sigma$ and the residues modulo the period $q$ by sign strings. For each of the two alphabets the encoding is injective and its image is disjoint from its negative. The digit strings specify the allowed line words; the residue strings track the permutations required by the initial condition, one permutation for each column.

## Depends on

- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)
- [Weak expressibility by functional equations with subsets](weak-expressibility-by-functional-equations.md)

## Proof depends on

- [Functional constraints for programming Sudoku](functional-constraints-for-programming-sudoku.md)

## Expansion

Separate the constructive closure rules (lifting, conjunction and existential quantification) from the constraints they combine: periodicity, Boolean functions, admissible Boolean tuples and periodized permutations. The last step of §6.2 goes in both directions between a solution of these constraints and a filling of the strip satisfying both the line rule and the column condition.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Lemmas 6.6, 6.8, 6.11–6.13 and §6.2, “Programming a Sudoku puzzle.”
