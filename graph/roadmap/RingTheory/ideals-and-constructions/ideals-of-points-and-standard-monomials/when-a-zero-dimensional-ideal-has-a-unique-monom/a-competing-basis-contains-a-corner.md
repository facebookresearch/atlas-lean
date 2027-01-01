# A different monomial quotient basis contains a corner of the first

**Lemma (Li–Zhang–Dong, §3.1, converse proof of Proposition 3, Cases I–II, pp. 4–5).** Let $F$ be a field of characteristic zero, let $R=F[x_1,\ldots,x_d]$ with $d\ge1$, and let $I$ be a zero-dimensional ideal of $R$. Suppose $O$ and $O'$ are different finite divisor-closed sets of monomials such that the families of residue classes $(t+I)_{t\in O}$ and $(t+I)_{t\in O'}$, indexed by the monomials, are $F$-bases of $R/I$. Then $O'$ contains a corner of $O$ together with every divisor of that corner. Here a corner of $O$ is a monomial outside $O$ that is minimal under divisibility among the monomials outside $O$.

**Proof.** Both sets have the same cardinality because the families they index are bases of the same quotient, so choose a monomial $t\in O'\setminus O$. Among the divisors of $t$ outside $O$, choose one that is minimal under divisibility. Such a choice exists because there are finitely many divisors and $t$ is among them. Every proper divisor of the chosen monomial is also a divisor of $t$ and lies in $O$ by minimality. Thus the chosen monomial is a corner of $O$. Divisor closure of $O'$ puts that corner and all its divisors in $O'$.

## Depends on

- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, equation (1), p. 2, and §3.1, converse proof of Proposition 3, Cases I–II, pp. 4–5. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
