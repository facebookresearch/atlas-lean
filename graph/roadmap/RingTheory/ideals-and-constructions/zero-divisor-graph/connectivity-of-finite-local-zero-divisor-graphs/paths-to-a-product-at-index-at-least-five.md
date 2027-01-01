# Paths to a product at nilpotency index at least five

**Lemma (Akhtar and Lee, §3, proof of Proposition 3.6, case $r\geq5$, p. 419).** Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$. Let $r$ be the least positive integer for which $\mathfrak m^r=0$, and suppose $r\geq5$. Write $I=\operatorname{ann}(\mathfrak m)$ and assume $\operatorname{ann}(t)\ne I$ for every $t\in\mathfrak m$. Let $H$ be the zero-divisor graph of $R$ with the nonzero elements of $I$ deleted. There exist $u\in\mathfrak m^{r-3}$ and $v\in\mathfrak m$ such that $x=uv$ is a vertex of $H$ and every vertex of $H$ can be joined to $x$ by a path in $H$.

**Proof.** Since $\mathfrak m^{r-2}\mathfrak m\ne0$, the ideal $\mathfrak m^{r-2}$ is not contained in $I$. Its elements are finite sums of products of the indicated form, so at least one product $x=uv$ lies outside $I$. Then $u\notin I$ as well, since $I$ is an ideal. Moreover, $ux\in\mathfrak m^{2r-5}=0$. This joins $u$ to $x$ if they are distinct.

Let $y$ be any other vertex of $H$, and choose a neighbor $z$ of $y$ in $H$. If $zu=0$, use the sequence $y,z,u,x$. If $zu$ is nonzero and lies in $I$, then $zx=(zu)v=0$, so use $y,z,x$. If $zu\notin I$, it is a vertex of $H$ with $y(zu)=0$ and $x(zu)=0$, so use $y,zu,x$. Each sequence stays in $H$ and has zero products between consecutive entries; removing repetitions gives a path.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The annihilator count for a finite local ring](nonzero-annihilator-count.md)
- [The zero-divisor graph](../zero-divisor-graph.md)

## Proof depends on

- [A surviving neighbor when there is no annihilator witness](surviving-neighbor-without-an-annihilator-witness.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, Definition 2.1, p. 416, and §3, proof of Proposition 3.6, case $r\geq5$, p. 419.
