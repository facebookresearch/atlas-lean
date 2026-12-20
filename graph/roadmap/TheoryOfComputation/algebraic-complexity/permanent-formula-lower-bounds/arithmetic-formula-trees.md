# Arithmetic formula trees

Let $F$ be a field and $X$ a finite set of indeterminates. An arithmetic formula over $F$ in $X$ is a finite tree built as follows:

- A single leaf carries either a variable from $X$ or a constant from $F$.
- An internal node joins two formulas, in left-to-right order, under one of the operations $+$, $-$, $\times$ or $/$. The left operand comes first in a difference or quotient.

The root gives the output. Each use of an input or subformula occupies a separate position in the tree, even when the labels and operations agree throughout two subtrees. A formula is **division-free** if it has no $/$ node. Whether division is valid is a question about evaluation, not about the shape of the tree.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Sources

- L. Alcock et al., [*Arithmetic Expression Construction*](https://erikdemaine.org/papers/ArithmeticGames_ISAAC2020/paper.pdf), ISAAC 2020, §§1–1.1, Figure 1 and §2.1, lines 192–198 of the authors' copy, for the ordered operations and repeated inputs in a formula.
- R. Andrews and A. Wigderson, [*Constant-Depth Arithmetic Circuits for Linear Algebra Problems*](https://arxiv.org/pdf/2404.10839v2), FOCS 2024, arXiv:2404.10839v2, §2.2.1, Definitions 2.1–2.2, for the variable and scalar inputs and binary gates; their gate list omits subtraction.
