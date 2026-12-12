# Subdeterminant bound for minimal nonzero nonnegative solutions

Let $A=(a_{ij})$ be an integer matrix with $n$ rows and $r\ge 1$ columns, let $b\in\mathbb Z^n$, and consider the equations $Aq+b=0$. Put $w=\sum_{i=1}^{n}|b_i|$. Suppose $D$ bounds the absolute determinants of all square submatrices of $A$, the **coefficient matrix**, without adjoining $b$ (the empty minor is $1$).

Let $q\in\mathbb Z_{\ge 0}^r$ be a nonzero solution. It is minimal if every nonzero solution $q'$ with $q'_j\le q_j$ for all $j$ equals $q$. For every such minimal $q$,

$$
q_j\le (w+r)D\qquad(1\le j\le r).
$$

Individual coordinates may be zero. Even when $b=0$, the zero vector is not a competitor in the definition of minimality.

## Depends on

None.

## Proof depends on

- [From augmented minors to the coefficient-minor bound](from-augmented-to-coefficient-minors.md)

## Sources

- A. Kościelski and L. Pacholski, [Complexity of Makanin's Algorithm](https://doi.org/10.1145/234533.234543), *Journal of the ACM* 43(4) (1996), 670–684, [Definition 3.1, p. 676](https://ii.uni.wroc.pl/~aje/WordEq2015/papers/KoscielskiPacholski.pdf#page=7) and [Theorem 4.1, p. 681](https://ii.uni.wroc.pl/~aje/WordEq2015/papers/KoscielskiPacholski.pdf#page=12).
