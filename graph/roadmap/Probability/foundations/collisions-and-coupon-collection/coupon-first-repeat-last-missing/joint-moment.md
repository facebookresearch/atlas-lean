# Coupled binomial moments

For $k\le t$ and every $j$,

$$n^{-t}\sum_{w\ \mathrm{fresh}}\binom{M(w)}{j}
  =\mathrm{survival}(n,k)\binom{n-k}{j}\Bigl(\frac{n-j}{n}\Bigr)^{t-k},$$

where the sum runs over the words $w:\mathrm{Fin}\,t\to\mathrm{Fin}\,n$ whose first $k$ letters are
pairwise distinct and $M(w)$ is the number of labels missing from $w$. Division by $n=0$ is read
as $0$, so the identity also holds for $n=0$.

## Sources

- derived here by counting injections and unrestricted suffix words.
