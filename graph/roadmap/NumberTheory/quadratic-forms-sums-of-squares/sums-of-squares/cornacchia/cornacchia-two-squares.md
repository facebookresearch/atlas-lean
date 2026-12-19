# Cornacchia's algorithm for two squares

Given $m$ and a representative $t$ of a square
root of $-1$ modulo $m$, perform Euclidean divisions starting with $(m,t)$ until the first
remainder $r$ satisfying $r^2\le m$. Return $r$ and the corresponding convergent denominator.

## Sources

- F. Morain and J.-L. Nicolas, [*On Cornacchia’s algorithm*](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Articles/cornac.pdf), §5, Lemma 5.1 and Theorem 5.2, pp. 7–8, specialized to $d=1$.
