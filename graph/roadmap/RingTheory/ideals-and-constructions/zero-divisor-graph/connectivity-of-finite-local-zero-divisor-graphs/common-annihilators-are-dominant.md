# Nonzero common annihilators are dominant vertices

**Lemma (Akhtar and Lee, §3, local-ring setup after Theorem 3.1, pp. 417–418, and paragraph introducing Proposition 3.4, p. 418).** Let $R$ be a finite commutative local ring with maximal ideal $\mathfrak m$ and $\mathfrak m^2\ne 0$. Write $\operatorname{ann}(\mathfrak m)$ for the elements of $R$ that annihilate every element of $\mathfrak m$, and let $A_R=\operatorname{ann}(\mathfrak m)\setminus\{0\}$. Then $A_R$ is nonempty, and each of its elements is a dominant vertex of the zero-divisor graph $\Gamma_R$: it is adjacent to every other vertex.

Since $R$ is Artinian, Nakayama’s lemma gives nilpotence of $\mathfrak m$. Let $r$ be the least positive integer with $\mathfrak m^r=0$. The hypothesis gives $r\ge 3$, so $\mathfrak m^{r-1}$ is nonzero and lies in $\operatorname{ann}(\mathfrak m)$ because $\mathfrak m^{r-1}\mathfrak m=0$. Thus $A_R$ is nonempty.

For any $a\in A_R$, a nonzero element of $\mathfrak m$ annihilates $a$, so $a$ is a vertex of $\Gamma_R$. Every other vertex $b$ is a nonunit and therefore belongs to $\mathfrak m$. Hence $ab=0$, so the distinct vertices $a$ and $b$ are adjacent by Definition 2.1 (§2, p. 416).

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The annihilator count for a finite local ring](common-annihilator.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, Definition 2.1, p. 416; §3, local-ring setup after Theorem 3.1, pp. 417–418, and paragraph introducing Proposition 3.4, p. 418.
