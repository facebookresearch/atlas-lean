# The Ackermann function

The Ackermann function $A$ takes two natural numbers and is defined by $A(0,n)=n+1$, $A(m+1,0)=A(m,1)$ and $A(m+1,n+1)=A(m,A(m+1,n))$.

## Idea

Moving one column to the right uses the preceding entry as an input to the row above, rather than merely adding a fixed increment.

## Statements

- [Nested recursion on two natural numbers](nested-recursion-on-two-natural-numbers.md) (`ack`)
