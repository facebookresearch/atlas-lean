# Maurey's convex-hull cover

Let a nonempty set of $m$ points in a real inner product
space lie in a closed ball of radius $r$. For $0<ε≤r$, put $s=\lceil r^2/ε^2\rceil$.
There is a finite subset of the convex hull with at most $\binom{m+s-2}{s-1}$ elements such
that every point in the hull is within distance $ε$ of one of them.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §27.3.3, Theorem 27.12, (27.26), p. 534, bounds the covering number using the smallest enclosing radius. Its covering centers may lie in the ambient space (§27.1, Definition 27.1, pp. 522–523). This proof uses a supplied enclosing ball and projects the constructed centers into the convex hull without increasing the radius or cardinality. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
