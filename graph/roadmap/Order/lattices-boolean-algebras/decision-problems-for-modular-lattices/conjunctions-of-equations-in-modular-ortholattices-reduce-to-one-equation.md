# In modular ortholattices a conjunction of equations is equivalent to one equation t = 1

An *ortholattice* is a bounded lattice with an order-reversing involution $x \mapsto x^\perp$ such that $x \vee x^\perp = 1$ and $x \wedge x^\perp = 0$. In the class of [modular](../modular-lattice.md) ortholattices, every finite conjunction $\pi(\bar x)$ of lattice equations in the language of ortholattices is equivalent to a single equation $t(\bar x) = 1$ for a term $t$ computed from $\pi$.

## Proof sketch

For $z=x^\perp\wedge y^\perp$, we have $z\le x^\perp$. If $x\vee z=1$, modularity gives

$$x^\perp=(x\vee z)\wedge x^\perp=(x\wedge x^\perp)\vee z=z,$$

so $x^\perp\le y^\perp$, hence $y\le x$. Conversely, if $y\le x$, then $z=x^\perp$ and $x\vee z=1$. For an input equation $s_j=t_j$, use this test twice, with $(x,y)=(t_j,s_j)$ and $(s_j,t_j)$. The equation saying the meet of all the resulting terms equals $1$ is equivalent to all the input equations, because a finite meet is top exactly when every factor is top. Use the constant $1$ for the empty conjunction. The construction uses no auxiliary variables.

## Depends on

- [Modular lattice](../modular-lattice.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler, "On the consistency problem for modular lattices and related structures", *International Journal of Algebra and Computation* 26(8), 2016, pp. 1573–1595, doi:[10.1142/S0218196716500697](https://doi.org/10.1142/S0218196716500697); read in the arXiv PDF of arXiv:1607.03315, <https://arxiv.org/abs/1607.03315v1>, whose numbering (that of v1) is used: Section 8, Fact 26 with its proof, and the definition of ortholattices before Corollary 25.
