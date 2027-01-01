# Monomials earlier than a corner in every elimination order divide it

**Lemma (Li–Zhang–Dong, §3.1, proof of Proposition 3, equation (5), p. 4).** Let $F$ be a field of characteristic zero and $R=F[x_1,\ldots,x_d]$ with $d\ge1$. Let $O$ be a finite divisor-closed set of monomials whose classes form an $F$-basis of $R/I$ for a zero-dimensional ideal $I$. Let $x^\alpha$ be a corner of $O$: it is outside $O$, and every proper divisor belongs to $O$. For each $1\le i\le d$, choose a monomial order $\prec_i$ in which $x_i$ is greater than every monomial not involving $x_i$. Write $O_i$ for the members of $O$ strictly earlier than $x^\alpha$ in $\prec_i$. Then

$$\bigcap_{i=1}^d O_i \subseteq \{x^\beta : \beta\le\alpha,\ \beta\ne\alpha\}\subseteq O,$$

where $x^\beta=\prod_{j=1}^d x_j^{\beta_j}$ for a tuple $\beta$ of nonnegative integers, and $\beta\le\alpha$ means $\beta_j\le\alpha_j$ for every $j$.

**Proof.** If $\beta_i>\alpha_i$, the order $\prec_i$ places $x^\alpha$ strictly before $x_i^{\alpha_i+1}$: after the common factor $x_i^{\alpha_i}$ is removed, the comparison is between a monomial not involving $x_i$ and $x_i$. Since this power divides $x^\beta$, the monomial $x^\beta$ cannot be earlier than $x^\alpha$ in that order. Membership in every $O_i$ therefore bounds every exponent by the corresponding exponent of $\alpha$. The monomial cannot be $x^\alpha$ itself, and the corner condition puts all the proper divisors in $O$.

## Depends on

- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, equation (1), p. 2, and §3.1, definition of an elimination order and proof of Proposition 3, equation (5), p. 4. Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
