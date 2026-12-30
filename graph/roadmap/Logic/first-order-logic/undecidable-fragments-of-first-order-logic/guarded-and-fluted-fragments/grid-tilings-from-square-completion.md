# Grid tilings from square completion

Let $\mathcal C=(C,H,V)$ be a grid tiling system, $X$ a nonempty set and $R,U$ binary relations on $X$. Let $\ell:X\to C$ label each point with one tile. Suppose that for all $a,b\in X$,

$$
aRb\implies (\ell(a),\ell(b))\in H,
\qquad
aUb\implies (\ell(a),\ell(b))\in V.
$$

If $C$ is empty, there is no such labelling. A grid map is a function $g:\mathbb N^2\to X$, not necessarily injective, such that for every $i,j\in\mathbb N=\{0,1,\ldots\}$,

$$
g(i,j)\,R\,g(i+1,j),
\qquad
g(i,j)\,U\,g(i,j+1).
$$

For every grid map $g$, the pullback $\ell\circ g$ is a tiling of $\mathbb N^2$ for $\mathcal C$.

Suppose in addition that every point has both an $R$-successor and a $U$-successor, and that every pair of such moves from a common point completes to a square: whenever $aRb$ and $aUc$, some $d\in X$ satisfies $bUd$ and $cRd$. Then a grid map exists. If $X$ is finite, one can choose a grid map whose pullback tiling has positive horizontal and vertical periods.

## Depends on

- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)

## Proof depends on

None.

## Expansion

Existence of a grid map periodic in both coordinates for finite nonempty sets with the successor and square conditions above, independently of the tile labels.

## Sources

- The result is derived here. For the definitions of a tiling system, a tiling and periodicity only: I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*, Annals of Pure and Applied Logic 173(1) (2022), article 103042, arXiv:2006.11169v1, Section 4, p. 28 (not read; unverified).
