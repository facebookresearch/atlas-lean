# Bounding recurrences by a monotone map

Let $f$ be a monotone self-map of a preorder and $x,y$ sequences with $x(0)\le y(0)$. For a natural $n$, if $x(k+1)\le f(x(k))$ and $f(y(k))\le y(k+1)$ for all $k<n$, then $x(n)\le y(n)$.

## Idea

An inductive step inserts the comparison of the two images between the upper estimate for $x$ and the lower estimate for $y$.

## Statements

- [Bounding recurrences by a monotone map (`Monotone.seq_le_seq`)](bounding-recurrences-by-a-monotone-map.md).
