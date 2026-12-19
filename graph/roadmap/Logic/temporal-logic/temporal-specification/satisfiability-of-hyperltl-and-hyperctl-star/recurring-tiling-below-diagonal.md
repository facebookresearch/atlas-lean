# Recurring tiling below the diagonal

Let $\mathbb N=\{0,1,2,\ldots\}$ and let $D=\{(i,j)\in\mathbb N^2:j\le i\}$, with column index $i$ and row index $j$. An instance consists of a finite color set $C$, a finite nonempty set $\mathcal T$ of tiles $\tau:\{E,W,N,S\}\to C$, and a designated tile $\tau_0\in\mathcal T$. The directions $E,W,N,S$ denote east, west, north, and south. The instance is positive if there is a function $f:D\to\mathcal T$ such that $f(i,j)(E)=f(i+1,j)(W)$ and $f(i,j)(N)=f(i,j+1)(S)$ whenever both cells in the corresponding equality lie in $D$, and such that for every $j\in\mathbb N$ there is an $i\ge j$ with $f(i,j)=\tau_0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, proof of Lemma 3.3, p. 3:7, and proof of Theorem 3.4, p. 3:9.
