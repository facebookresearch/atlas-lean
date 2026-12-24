# The unique monomial quotient basis of a Cartesian point set

**Theorem (Li–Zhang–Dong, §3.2, Proposition 10, pp. 8–9).** Let $F$ be a field of characteristic zero and $d\ge 1$. Let $A\subseteq\mathbb N_0^d$ be finite and closed under coordinatewise decrease, and let $u_i:\mathbb N_0\to F$ be injective for $i=1,\ldots,d$. Put $\Xi=\{(u_1(\alpha_1),\ldots,u_d(\alpha_d)):\alpha=(\alpha_1,\ldots,\alpha_d)\in A\}$. In the polynomial ring $R=F[x_1,\ldots,x_d]$, let $I(\Xi)$ be the ideal of polynomials that vanish at every point of $\Xi$. Then

$$N=\{x_1^{\alpha_1}\cdots x_d^{\alpha_d}:\alpha\in A\}$$

is the unique finite set of monomials closed under taking divisors whose residue classes form an $F$-basis of $R/I(\Xi)$.

Theorem 1 identifies $N$ as the Gröbner staircase for every monomial order. To prove uniqueness among all divisor-closed bases, Proposition 10 applies the divisor test at the corners, the monomials outside $N$ whose proper divisors all belong to $N$. In the induction on $d$, the first missing pure power of $x_d$ has a relation given by the product of the linear factors for the occupied $x_d$-values. Any other corner projects to a corner in the slice at its $x_d$-exponent $j$. The lower-dimensional relation for that slice vanishes on the later slices as well, by nesting. Multiplying by $\prod_{i=0}^{j-1}(x_d-u_d(i))$, with the empty product equal to $1$, makes it vanish on the earlier slices and gives the required relation among divisors of the original corner.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [A divisor test for uniqueness of a monomial quotient basis](dependence-at-the-corners.md)
- [Cartesian point sets and nested coordinate fibers](cartesian-point-sets-and-nested-coordinate-fibers.md)

## Sources

- Zhe Li, Shugong Zhang and Tian Dong, [*Finite Sets of Affine Points with Unique Associated Monomial Order Quotient Bases*](https://arxiv.org/pdf/1102.2471v3), arXiv:1102.2471v3 (1 May 2011), §2, Definition 1, Theorem 1 (attributed there to Sauer), and equation (3) (p. 3); §3.1, Proposition 3 (pp. 4–5); and §3.2, Theorem 7 and Proposition 10 (pp. 7–9). Published in *Journal of Algebra and Its Applications* 11 (2012), article 1250025.
