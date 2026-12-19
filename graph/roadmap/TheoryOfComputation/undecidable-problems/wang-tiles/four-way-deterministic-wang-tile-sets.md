# Four-way deterministic Wang tile sets

A finite [Wang tile set](wang-tiles-and-valid-tilings.md) $T$ is *four-way deterministic* when, for each of the four adjacent pairs of sides

$$
(N,E),\quad (N,W),\quad (S,E),\quad (S,W),
$$

the colors on that pair determine the tile: if $s,t\in T$ have $s_C=t_C$ and $s_D=t_D$ for one of these pairs $(C,D)$, then $s=t$. Equivalently, each of the four maps $t\mapsto(t_C,t_D)$ is injective on $T$.

Thus the condition is determinism at every corner. It is not determinism from a pair of opposite sides, and it does not assert that $T$ admits a tiling.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Sources

- Ville Lukkarila, "The 4-way deterministic tiling problem is undecidable", *Theoretical Computer Science* 410(16):1516–1533, 2009, doi:[10.1016/j.tcs.2008.12.006](https://doi.org/10.1016/j.tcs.2008.12.006): the definition in Section 1.
- Daniele D'Angeli, Emanuele Rodaro and Jan Philipp Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237(1):15–52, 2020, doi:[10.1007/s11856-020-1972-5](https://doi.org/10.1007/s11856-020-1972-5); arXiv:1712.07408v3, Section 4, p. 24, the paragraph immediately before Lemma 4.5.
