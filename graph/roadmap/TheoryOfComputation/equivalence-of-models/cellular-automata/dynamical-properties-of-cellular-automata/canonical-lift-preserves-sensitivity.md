# The canonical lift preserves sensitivity

Let $F$ be a $d$-dimensional cellular automaton on the full shift over a finite alphabet. Its *canonical lift* $F^{\uparrow}$ to dimension $d+1$ uses the same alphabet and local table; its neighborhood consists of $(v,0)$ for the old neighborhood vectors $v$. Thus each slice with fixed last coordinate evolves independently by $F$.

With the respective product metrics, $F^{\uparrow}$ is sensitive to initial conditions if and only if $F$ is sensitive to initial conditions. This is the sensitivity clause of Proposition 1. The lift changes the dimension by appending zero to finite neighborhood coordinates, not by imposing any matching condition between slices.

## Depends on

- [Cellular automata on the integer lattice](../cellular-automata-on-z-d.md)
- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §2, Proposition 1 (definition and sensitivity clause); also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
