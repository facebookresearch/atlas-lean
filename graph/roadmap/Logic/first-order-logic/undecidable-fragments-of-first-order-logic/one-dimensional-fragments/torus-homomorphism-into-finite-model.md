# A square torus maps homomorphically into every finite model of the counting grid axioms

Let $\mathcal A$ be a finite model of the counting grid sentence $\eta$, and let $\mathcal A^*=(A,H,V)$ be its interpreted adjacency structure. There exist a positive integer $n$ and a function $h:\{0,\ldots,n-1\}^2\to A$ such that, for every $0\le i,j<n$, the pair $(h(i,j),h((i+1)\bmod n,j))$ belongs to $H$ and the pair $(h(i,j),h(i,(j+1)\bmod n))$ belongs to $V$. Here $\bmod n$ returns the least nonnegative residue. These are the horizontal and vertical successor relations of the square torus; the function is not required to be injective.

## Depends on

- [Horizontal and vertical adjacency in a grid encoding](grid-adjacency-interpretation.md)
- [Counting axioms for grid encodings](counting-grid-axioms.md)

## Proof depends on

- [The quarter-plane grid maps homomorphically into every model of the counting grid axioms](grid-homomorphism-into-counting-model.md)

## Sources

- E. Kieroński and A. Kuusisto, "Complexity and Expressivity of Uniform One-Dimensional Fragment with Equality", Mathematical Foundations of Computer Science 2014 (MFCS 2014), Part I, LNCS 8634 (2014), doi:10.1007/978-3-662-44522-8_31; arXiv:1409.0731v1, Section 5, property (iv) in the proof of Theorem 5.3, pp. 17–18.
