# Counting rooted self-avoiding walks

Fix an integer $d \ge 1$ and a length $n \ge 0$. Let $c_n(d)$ count the ordered sequences
$(v_0,\ldots,v_n)$ of distinct vertices in $\mathbb Z^d$ with $v_0=0$. Each step changes one
coordinate by $1$ or $-1$ and leaves the others fixed.

On the square lattice write $c_n=c_n(2)$. The one-vertex walk gives $c_0=1$. For two steps
there are $c_2=12$ walks. After the first step east, for instance, the second step can go
north, east or south. Going west would revisit the origin.

## Sources

- L. Avena, M. Heydenreich, F. den Hollander, E. Verbitskiy and W. van Zuijlen, [*Random Walks*](https://prob.math.leidenuniv.nl/lecturenotes/RandomWalks.pdf), lecture notes, February 2016, §4.1, p. 38, (4.1) and Exercise 4.1.
