# Exact maximum number of maximal cliques

On a fixed set of $n$ vertices the largest
number of inclusion-maximal cliques is $3^{n/3}$ if $n\equiv0\pmod3$,
$4\cdot3^{(n-4)/3}$ if $n\equiv1\pmod3$ and $n>1$, and $2\cdot3^{(n-2)/3}$ if
$n\equiv2\pmod3$. A single vertex has one maximal clique; on zero vertices the empty clique
is maximal.

## Sources

- D. R. Wood, *On the number of maximal independent sets in a graph*, [Theorem 1 and the following sharpness examples, pp. 17–18](https://users.monash.edu/~davidwo/papers/MoonMoser-DMTCS.pdf#page=1), for the independent-set bound and attainment for $n\ge2$, attributed to Miller and Muller and, independently, Moon and Moser. The clique statement follows here by graph complementation; the empty and singleton cases are checked directly.
