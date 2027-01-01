# Fixing inputs of a Boolean circuit to constants

Let $C$ be a single-output [Boolean circuit](matrix-encoded-boolean-circuit.md) with $n$ inputs and size $m$. Let $I\subseteq\{1,\dots,n\}$ be a set of input positions, let $a:I\to\{0,1\}$, and let $j_1<\dots<j_k$ be the other positions, $k=n-|I|$. For $y\in\{0,1\}^k$ let $a\cup y\in\{0,1\}^n$ be the word with the bit $a(i)$ at each position $i\in I$ and the bit $y_l$ at the position $j_l$.

Then there is a single-output Boolean circuit $C_a$ with $k$ inputs and size $m$ such that $C_a(y)=C(a\cup y)$ for all $y\in\{0,1\}^k$.

## Depends on

- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)

## Proof depends on

None.

## Expansion

The input vertices at the positions in $I$ become constant vertices. No further steps need pages.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, <https://theory.cs.princeton.edu/complexity/book.pdf>, Definition 6.1, for Boolean circuits, as background; the constant vertices are the convention of the page on circuits.
- The statement and its proof are derived here.
