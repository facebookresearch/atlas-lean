# Interpreting ordinal notations

An ordinal notation is either zero or a node with an exponent notation $e$, a positive natural coefficient $n$, and a tail notation $t$. Its interpretation takes values in the ordinals of Lean's lowest universe and sends zero to zero and sends the node to $\omega^{E} n+T$, where $E$ and $T$ are the interpretations of $e$ and $t$.

## Idea

The interpretation makes sense before any normal-form test: different notation trees can denote the same ordinal.

## Statements

- [The ordinal denoted by an expression (`ONote.repr`)](the-ordinal-denoted-by-an-expression.md).
