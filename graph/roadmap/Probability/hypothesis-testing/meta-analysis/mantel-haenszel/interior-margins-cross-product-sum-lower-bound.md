# Lower bound on the cross-product sum under interior margins

Let $K\ge 1$ be an integer and $0<\delta\le 1/2$. For each $1\le i\le K$ let $A_i,B_i,C_i,D_i$
be the nonnegative real entries, in row order, of a $2\times 2$ table with total
$T_i=A_i+B_i+C_i+D_i>0$. Suppose that both row sums ($A_i+B_i$, $C_i+D_i$) and both column sums
($A_i+C_i$, $B_i+D_i$) are at least $\delta T_i$. Write

$$
H=\sum_{i=1}^K T_i,\qquad P=\sum_{i=1}^K \frac{A_iD_i}{T_i},\qquad
Q=\sum_{i=1}^K \frac{B_iC_i}{T_i}.
$$

Then $(A_iD_i+B_iC_i)/T_i\ge (\delta^2/2)T_i$ for every $i$, and consequently
$P+Q\ge (\delta^2/2)H$. Equality is attained when $\delta=1/2$ and
$A_i=B_i=C_i=D_i=T_i/4$ for all $i$.

## Depends on

None.

## Proof depends on

- Elementary inequalities for nonnegative real numbers after normalizing by $T_i$ and permuting
  rows and columns so that the smallest entry lies in the upper-left corner (plain text).

## Sources

- The statement and its proof are derived here.
