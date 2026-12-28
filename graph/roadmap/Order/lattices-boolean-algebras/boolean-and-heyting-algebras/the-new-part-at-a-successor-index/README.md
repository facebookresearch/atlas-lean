# The new part at a successor index

Let $I$ be a linear order with no maximal element and with a finite enumeration of each lower ray. Suppose $I$ has an addition and an element $1$ such that the order successor of $i$ is $i+1$. Let $f$ take values in a generalized Boolean algebra, a distributive lattice with bottom and relative complements. Write $a\setminus b$ for the complement of $a\wedge b$ in the interval from bottom to $a$. The new part of a value is what remains after subtracting the join of all strictly earlier values. For $i\in I$, the new part at $i+1$ is $f(i+1)\setminus\bigvee_{j\le i}f(j)$, where $\bigvee$ denotes the finite join.

## Idea

For a sequence of sets, this isolates the points appearing for the first time at the next stage.

## Statements

- [The new part at a successor index (`disjointed_add_one`)](the-new-part-at-a-successor-index.md).
