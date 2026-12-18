# Propositional Horn form of a ground definite program

A ground definite program over a finite set $A$ of variable-free atoms is a finite ground normal program over $A$ in which no rule has negation as failure in its body. Each rule $a \leftarrow b_1,\ldots,b_m$ has a head $a$ in $A$ and a body given by a finite ordered list $(b_1,\ldots,b_m)$ of elements of $A$, with repetitions allowed and $m=0$ denoting the empty list. Regard the atoms of $A$ as distinct propositional letters. If $m=0$, assign the rule the atomic formula $a$. If $m\ge 1$, set $C_1=b_1$ and $C_j=(C_{j-1}\land b_j)$ for $2\le j\le m$, and assign the rule the formula $C_m\to a$. The propositional Horn form of the program is the set of formulas assigned to its rules.

## Depends on

- [Normal logic program](logic-programs/normal-logic-program.md)
- [Ground normal rule](../../ComputerScience/programming-language-semantics/effects-modules-and-logic-programming/ground-rule.md)

## Proof depends on

None.

## Sources

- V. Lifschitz, "Twelve Definitions of a Stable Model", Proceedings of ICLP 2008, LNCS 5366, pp. 37–51, Section 1, equation (1), and Section 4, equation (8), restricted to rules without negative body literals. <https://www.cs.utexas.edu/~vl/papers/12defs.pdf>
