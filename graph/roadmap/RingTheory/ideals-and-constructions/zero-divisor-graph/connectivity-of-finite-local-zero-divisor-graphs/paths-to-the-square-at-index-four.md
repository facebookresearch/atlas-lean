# Paths to the square of the maximal ideal at nilpotency index four

**Lemma (Akhtar and Lee, §3, proof of Proposition 3.6, case $r=4$, p. 419).** Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$ satisfying $\mathfrak m^4=0$ and $\mathfrak m^3\ne0$. Write $I=\operatorname{ann}(\mathfrak m)$ and assume $\operatorname{ann}(t)\ne I$ for every $t\in\mathfrak m$. Let $H$ be the zero-divisor graph of $R$ with the nonzero elements of $I$ deleted. There is a vertex $x\in\mathfrak m^2\setminus I$ such that every vertex of $H$ can be joined to $x$ by a path in $H$.

**Proof.** Since $\mathfrak m^2\mathfrak m\ne0$, some $x\in\mathfrak m^2$ lies outside $I$. For a vertex $y\ne x$ of $H$, choose a neighbor $z$ of $y$ in $H$. If $z\mathfrak m\subseteq I$, then $z\mathfrak m^2=0$, so $y,z,x$ joins $y$ to $x$. Otherwise choose $w\in\mathfrak m$ with $zw\notin I$. The vertex $zw$ lies in $\mathfrak m^2\setminus I$; it satisfies $y(zw)=0$ because $yz=0$, and $x(zw)=0$ because $\mathfrak m^4=0$. Thus $y,zw,x$ joins $y$ to $x$. If the intermediate vertex is an endpoint, omit the repeated entry.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The annihilator count for a finite local ring](nonzero-annihilator-count.md)
- [The zero-divisor graph](../zero-divisor-graph.md)

## Proof depends on

- [A surviving neighbor when there is no annihilator witness](surviving-neighbor-without-an-annihilator-witness.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, Definition 2.1, p. 416, and §3, proof of Proposition 3.6, case $r=4$, p. 419.
