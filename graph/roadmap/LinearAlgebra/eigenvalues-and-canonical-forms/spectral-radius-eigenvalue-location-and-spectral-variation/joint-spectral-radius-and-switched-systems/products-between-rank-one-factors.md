# Products between rank-one factors

Let $B$ be a real $n\times n$ matrix, $n\ge1$, and let $A=uv^{\mathsf T}$ for nonzero column vectors $u,v\in\mathbb R^n$. For $s\ge1$ and integers $a_0,\ldots,a_s\ge0$ one has

$$
B^{a_0}A B^{a_1}A\cdots A B^{a_s}
=\left(\prod_{j=1}^{s-1} v^{\mathsf T}B^{a_j}u\right) B^{a_0}A B^{a_s}.
$$

There are $s$ occurrences of $A$ on the left. When $s=1$ the scalar product over the empty index set is one. An exponent zero gives the identity matrix, so adjacent copies of $A$ are allowed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Induct on the number of occurrences of $A$, using $AB^jA=(v^{\mathsf T}B^ju)A$ without dividing by the scalar.

## Sources

Derived here.
