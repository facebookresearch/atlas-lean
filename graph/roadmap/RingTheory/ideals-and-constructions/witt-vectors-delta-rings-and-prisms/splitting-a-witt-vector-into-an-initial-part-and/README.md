# Splitting a Witt vector into an initial part and a tail

Let $p$ be prime, $R$ a commutative ring, $x$ a $p$-typical Witt vector over $R$, and $n$ a natural number. Form one Witt vector by keeping the coordinates of $x$ with index less than $n$ and zeroing the rest; form another by keeping the coordinates with index at least $n$ and zeroing the rest. Their sum, using Witt addition, is $x$. Indices start at zero, so when $n=0$ the initial part is zero.

## Idea

Witt addition is not generally coordinatewise, so reconstruction is more than the familiar operation of splicing two sequences.

## Statements

- [Splitting a Witt vector into an initial part and a tail (`WittVector.init_add_tail`)](splitting-a-witt-vector-into-an-initial-part-and.md).
