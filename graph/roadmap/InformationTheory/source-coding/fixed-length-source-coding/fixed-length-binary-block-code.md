# Fixed-length binary block codes

Let $\mathcal X$ be a nonempty finite alphabet, $n\geq 1$ a block length, and $m\geq 0$ an integer bit budget. A fixed-length binary block code is a pair of deterministic maps, an encoder $e$ and a decoder $d$,

$$e:\mathcal X^n\longrightarrow\{0,1\}^m,\qquad d:\{0,1\}^m\longrightarrow\mathcal X^n.$$

The encoder need not be injective on all blocks, and no condition relates $d$ to $e$. A budget of $m=0$ permits only the empty binary word.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [author manuscript](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf) of August 16, 2024, Definition 11.1 (p. 213) and Remark 11.1 (pp. 213–214) (fixed output length, specialized to blocks in $\mathcal X^n$, and the convention allowing undetected errors, with no erasure symbol).
