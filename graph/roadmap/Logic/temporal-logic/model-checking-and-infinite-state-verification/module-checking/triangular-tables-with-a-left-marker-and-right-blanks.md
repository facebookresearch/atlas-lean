# Triangular tables with a left marker and right blanks

A **triangular rule** has a finite alphabet $\Lambda$, a start letter $a\in\Lambda$, a blank $B\in\Lambda$, a left marker $\#\notin\Lambda$, a set $E\subseteq\Lambda$ of forbidden letters, and a total function

$$
N:(\Lambda\cup\{\#\})\times\Lambda\times\Lambda\longrightarrow\Lambda.
$$

Its **table** has one row $x_i$ of length $i$ for each integer $i\ge 1$. Set $x_1[1]=a$. When reading row $i$, use $x_i[0]=\#$ and $x_i[j]=B$ for every $j>i$. Compute the entire next row from the old one:

$$
x_{i+1}[k]=N\bigl(x_i[k-1],x_i[k],x_i[k+1]\bigr),\qquad 1\le k\le i+1.
$$

In particular the new last entry uses the triple $(x_i[i],B,B)$. The table **avoids** $E$ if $x_i[k]\notin E$ for every $i\ge 1$ and $1\le k\le i$. The test includes the start letter but not the padding. The start and blank may coincide, and $E$ may be empty or all of $\Lambda$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Separate the finite rule data from the recursion on row number and the predicate that all displayed entries avoid the forbidden set.

## Sources

The triangular rule, its table and avoidance are defined here.
