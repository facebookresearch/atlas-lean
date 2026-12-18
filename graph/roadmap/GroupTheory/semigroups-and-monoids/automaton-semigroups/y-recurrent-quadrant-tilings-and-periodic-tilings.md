# Y-recurrent quadrant tilings and periodic plane tilings

Let $\mathcal W$ be a [Wang tile set](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with finite color set $C$. A quadrant tiling is a map $g:\mathbb N^2\to\mathcal W$, with coordinates including zero, satisfying

$$
g(x,y)_E=g(x+1,y)_W,
\qquad
g(x,y)_N=g(x,y+1)_S
\qquad\text{for every }(x,y)\in\mathbb N^2.
$$

Its $i$th horizontal word is the infinite word $g(0,i)_Sg(1,i)_S\cdots$ over $C$, for $i\in\mathbb N$. The tiling is $y$-recurrent if two horizontal words with distinct indices coincide.

The tile set $\mathcal W$ admits a $y$-recurrent quadrant tiling if and only if it admits a valid plane tiling $f:\mathbb Z^2\to\mathcal W$ for which there exists a nonzero vector $v\in\mathbb Z^2$ such that $f(t+v)=f(t)$ for every $t\in\mathbb Z^2$.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Expansion

- Prove that a finite Wang tile set admitting a valid plane tiling invariant under a nonzero translation admits a valid plane tiling $f$ and an integer $v_y>0$ such that $f(x,y)=f(x,y+v_y)$ for every $(x,y)\in\mathbb Z^2$ (used without proof in D'Angeli, Rodaro and Wächter, §4, proof of Lemma 4.4).

## Sources

- D. D'Angeli, E. Rodaro and J. P. Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237 (2020), 15–52, doi:10.1007/s11856-020-1972-5; read as arXiv:1712.07408v3, <https://arxiv.org/abs/1712.07408v3>: §4, the Wang tilings definitions preceding Lemma 4.4, and Lemma 4.4 with its proof.
