# Monomials preceding a corner in every elimination order divide it

**Lemma (Li–Zhang–Dong, §3.1, proof of Proposition 3, equation (5)).** Let $I$ be a zero-dimensional ideal in $R=F[x_1,\ldots,x_d]$, where $d\ge 1$ and $F$ is a field of characteristic zero. Let $O$ be a divisor-closed set of monomials whose residue classes form an $F$-basis of $R/I$. A corner $m$ of $O$ is a monomial outside $O$ for which $m/x_i$ belongs to $O$ whenever $x_i$ divides $m$. For each $i$, choose a monomial order $\prec_i$ in which $x_i$ is greater than every monomial not involving $x_i$, and put $O_i=\{t\in O:t\prec_i m\}$. Then every monomial in $\bigcap_{i=1}^d O_i$ is a proper divisor of $m$, and every proper divisor of $m$ belongs to $O$.

Indeed, if $t$ has a larger exponent of $x_i$ than $m$, cancel their common power of $x_i$ in the comparison under $\prec_i$. The remaining part of $t$ is at least $x_i$, whereas the remaining part of $m$ is below $x_i$. Thus $t$ cannot precede $m$ under that order. A monomial in every $O_i$ therefore divides $m$ and is not equal to it. Each proper divisor of $m$ divides some $m/x_i$ with $x_i$ dividing $m$, so it belongs to $O$ by divisor closure.

## Depends on

- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, equation (1), p. 2 (corners), and §3.1, p. 4 (elimination order and equation (5) in the proof of Proposition 3). Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
