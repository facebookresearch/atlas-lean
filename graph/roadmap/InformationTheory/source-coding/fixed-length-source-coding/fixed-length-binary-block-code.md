# Fixed-length binary block codes and their error

Let $\mathcal X$ be a nonempty finite alphabet, $n\geq 1$ a block length, and $m\geq 0$ an integer bit budget. A fixed-length binary block code is a pair of deterministic maps

$$e:\mathcal X^n\longrightarrow\{0,1\}^m,\qquad d:\{0,1\}^m\longrightarrow\mathcal X^n.$$

Its error for a random block $X^n$ is $\Pr[d(e(X^n))\ne X^n]$. The encoder need not be injective on all blocks. At a target rate $R\geq 0$ bits per symbol, the rounded budget is $m=\lceil nR\rceil$; $m=0$ permits only the empty binary word.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [author manuscript](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), Definition 11.1 and Remark 11.1 (fixed output length and the convention allowing undetected errors).
