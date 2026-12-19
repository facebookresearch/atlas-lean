# Centered blocking words for one-dimensional cellular automata

Let $F$ be the global rule of a one-dimensional [cellular automaton](../cellular-automata-on-z-d.md) with finite alphabet $S$ and radius $r$. Use the centered convention of Sablik and Theyssier: a word $u$ on a finite interval centered at $0$ is *blocking* if every pair of configurations $x,y\in S^{\mathbb Z}$ having $u$ on that interval satisfies

$$
F^t(x)(z)=F^t(y)(z)\qquad\text{for all }t\in\mathbb N\text{ and }-r\le z\le r.
$$

The protected interval includes both endpoints. Its contents may change with time; the two orbits must agree there at each time. This convention protects the $2r+1$ central columns, rather than the $2r$ columns of the standard convention discussed by the source.

## Depends on

- [Cellular automata on the integer lattice](../cellular-automata-on-z-d.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §5, p. 708, and its footnote on the protected columns; also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2), §5, footnote 3.
