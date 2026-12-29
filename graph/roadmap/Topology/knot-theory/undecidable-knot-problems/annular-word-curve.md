# The simple polygonal curve associated with a word

Fix an integer $n\ge 0$ and formal generator symbols $a_1,\ldots,a_n$. For each $i$, form an annulus $A_i$ from a unit square by identifying the left and right sides at equal heights. Identify their resulting vertical segments with a common interval $I=[0,1]$, with no other intersections, and glue the top edge of a separate square $S$ to $I$ in increasing order from left to right. Write $A=S\cup\bigcup_{i=1}^n A_i$ for this [annular complex](annular-complex.md).

Let $w=a_{i_1}^{\varepsilon_1}\cdots a_{i_\ell}^{\varepsilon_\ell}$ be a word of length $\ell\ge 0$, with $1\le i_k\le n$ and $\varepsilon_k\in\{1,-1\}$ for $1\le k\le\ell$. Choose heights $0<t_0<\cdots<t_\ell<1$ on $I$. For letter $k$, in the square for $A_{i_k}$ draw the straight segment from height $t_{k-1}$ on the left side to height $t_k$ on the right side if $\varepsilon_k=1$, and from the right side to the left side at those respective heights if $\varepsilon_k=-1$. In $A$, these segments concatenate to an arc $\alpha(w)$; for the empty word take $\alpha(w)=\{t_0\}$. Define $c(w)$ by closing this arc along the portion of $\partial S$ complementary to the open segment between its endpoints. Orient the resulting simple polygonal curve by following the letters in order. For the empty word, $c(w)$ is all of $\partial S$, oriented in the direction of increasing height along $I$.

Number the square $S$ by $0$ and the generator squares by $1,\ldots,n$. With $\mathrm{true}$ for a positive letter and $\mathrm{false}$ for its inverse, the loop is based at the top left corner of $S$: it follows $I$ to $t_0$, traverses the word arc, and returns through the top right, bottom right and bottom left corners in that order.

## Sources

- John C. Stillwell, "Unsolvability of the knot problem for surface complexes", Bull. Austral. Math. Soc. 20 (1979), 131–137, doi:10.1017/S000497270000914X, proof of Theorem 1, p. 134.
