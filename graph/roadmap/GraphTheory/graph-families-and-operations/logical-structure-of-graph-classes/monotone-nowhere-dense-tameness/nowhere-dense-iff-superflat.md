# Nowhere density is equivalent to superflatness

A class of simple undirected graphs is nowhere dense if and only if it is superflat. No closure assumption is needed.

## Proof

An exact $r$-subdivision of $K_m$ is a topological clique model with paths of length $r+1$. Thus if superflatness fails, arbitrarily large clique models occur at one bounded topological depth and nowhere density fails.

Conversely, if nowhere density fails, the shallow-minor comparison gives a fixed $d$ and arbitrarily large topological clique models with path lengths in $\{1,\ldots,2d+1\}$. Colour each pair of branch vertices by the length of its representing path. For every $m$, the finite Ramsey theorem supplies a model large enough to contain $m$ branch vertices all of whose pairs have the same colour. There are only $2d+1$ colours, so one length $\ell$ works for unbounded $m$. Keeping just those paths yields $K_m^{\ell-1}$ as a subgraph for every $m$ (restrict a larger witness if necessary). This is failure of superflatness at a single subdivision depth.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Superflat graph classes](superflat-classes.md)

## Proof depends on

- [Shallow clique-minor obstructions are equivalent in the topological form](shallow-clique-obstructions-equivalent.md)
- [Finite Ramsey theorem for pairs](../../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Fact 1 and Remark 2 (finite Ramsey theorem applied to path lengths).
