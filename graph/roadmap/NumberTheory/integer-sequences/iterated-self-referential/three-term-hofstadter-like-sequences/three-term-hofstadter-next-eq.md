# Next term with known predecessors

Let $x$ be an array of $m$ computed integer terms
with either padding choice, and set $n=m+1$. If the lookups at $n-i$ are defined with values
$b_i$ for $i=1,2,3$, the next term is the sum of the lookups at $n-b_1,n-b_2,n-b_3$ when all
three are defined, and is undefined otherwise.
