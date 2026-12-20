# The weak cycle tiling problem is undecidable

No algorithm decides, given a finite set $T$ of Wang tiles, whether copies of
its tiles form a nontrivial simple cycle on the square lattice with matching
colors along successive edges of the cycle. This is the unseeded problem: the
input is $T$, not a prescribed tile or cycle.

## Depends on

- [Weak cycle tilings by Wang tiles](weak-cycle-tilings.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Deferred to the expansion of this node.

## Expansion

Jolivet and Kari use this undecidability theorem as an input; they do not
prove it from a substitution. An expansion should follow Kari's proof for
finite weak cycles, not the infinite-snake problem or the strong cycle
problem in which every pair of adjacent tiles must match.

## Sources

- J. Kari, [“Infinite Snake Tiling Problems”](https://doi.org/10.1007/3-540-45005-X_6), *Developments in Language Theory* (DLT 2002), LNCS 2450, Springer (2003), 67–77 (cycle tiling).
- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), opening of §3, p. 6 (the precise weak cycle problem and its undecidability, attributed to Kari).
