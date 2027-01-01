# Low-degree certificates of the Boolean block system have large coefficients

**Theorem (Raghavendra–Weitz).** Let $r=\tfrac14-Y_1$ be the objective of the [Boolean block system](boolean-block-repeated-squaring-system.md) with $n$ blocks, in $N=2n^2$ variables. It has a [sum-of-squares certificate of nonnegativity](../../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) of degree two. But there are absolute constants $c,c'>0$ such that for all sufficiently large $n$ and every integer $d$ with $2\le d\le c\sqrt N$, every certificate of degree at most $d$ of $r\ge0$ from the equations of the system contains a coefficient of absolute value at least

$$
N^{-d}\,2^{2^{c'\sqrt N}} .
$$

The coefficients are those of the polynomials in the certificate in the usual monomial basis; the bound is on their magnitude, not on the length of an encoding.

## Remarks

**The source's claims beyond the statement above.** Raghavendra and Weitz, Theorem 2, p. 80:3, print the range as $d\le\sqrt N$ and the lower bound as $\Omega(N^{-d}2^{\exp(\sqrt N)})$, without naming constants (not read; unverified).

## Depends on

- [Boolean block system for repeated squaring](boolean-block-repeated-squaring-system.md)
- [Sum-of-squares certificate of nonnegativity](../../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md)

## Proof depends on

- [Degree-two certificate for the Boolean block system](degree-two-certificate-for-the-block-system.md)
- [Product of knapsack pseudo-expectations on the block system](product-of-knapsack-pseudo-expectations.md)

## Expansion

For $r=1/4-Y_1$, the [square identity](boolean-squaring-chain-square-identity.md) at $k=n$ and $\epsilon=1/4$ gives a degree-two certificate with $a^2=1/(4n)$ and $b_i^2=n^{2^i-1}$.

The single-block input to the lower bound is the normalized functional form of the [Boolean knapsack degree lower bound](../../../../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/grigoriev-knapsack-sos-degree-lower-bound.md). For some absolute $c>0$, all sufficiently large $n$, and integers $2\le d\le cn$, the argument uses a degree-$d$ functional in each block that sends $1$ to $1$, is nonnegative on squares of total degree at most $d$, and annihilates all multiples of the Boolean equations and of $Y_i-\rho_i$ whose total degree is at most $d$, where $\rho_i=(1/2)^{2^{i-1}}$. The prescribed sum in block $i$ is $n+\rho_i$; bit complementation converts the sum $n-\rho_i$ into $n+\rho_i$ without raising degrees. This use of an implicit knapsack constant does not establish the printed numerical cutoff $d\le\sqrt N$ for this specialization.

The [block-product lemma](boolean-knapsack-product-positivity.md) constructs the product functional $\Phi$, the functional $L$ of [Product of knapsack pseudo-expectations on the block system](product-of-knapsack-pseudo-expectations.md), from these inputs and gives positivity on the permitted squares: its moment matrix is the principal submatrix of the tensor product of the block moment matrices indexed by monomials of total degree at most $\lfloor d/2\rfloor$. The product rule carries over the Boolean cancellations and gives $\Phi(hY_i)=\rho_i\Phi(h)$ for $\deg h\le d-1$. Thus $\rho_{i+1}=\rho_i^2$ makes $\Phi$ vanish on all degree-at-most-$d$ multiples of the chain equations, and $\Phi(r)=-1/4$. For a monomial $m$ of degree at most $d-2$, two applications of the same substitution rule give $\Phi(mY_n^2)=2^{-2^n}\Phi(m)$. To bound $|\Phi(m)|$, split $m$ into monomials $u,v$ of degrees at most $\lfloor d/2\rfloor$. Boolean reduction gives $\Phi(u^2)=\Phi(u)$ and $\Phi(v^2)=\Phi(v)$; normalization and Cauchy–Schwarz give $0\le\Phi(u^2),\Phi(v^2)\le1$ and hence $|\Phi(m)|\le1$.

The multiplier of $Y_n^2$ has total degree at most $d-2$, so its usual monomial basis has at most $\binom{N+d-2}{d-2}$ nonzero terms. Applying $\Phi$ to the certificate forces the terminal multiplier to contribute at most $-1/4$. The terminal-monomial bound and the exact count therefore force some coefficient of that multiplier to have absolute value at least

$$
\frac{2^{2^n-2}}{\binom{N+d-2}{d-2}}.
$$

If this coefficient is a reduced rational, the bit length of the magnitude of its numerator is at least $2^n-2-\log_2\binom{N+d-2}{d-2}$, since the denominator is a positive integer. The exact count and this rational consequence concern the specialization, not the source's Theorem 2, and do not presume a finite exact encoding of arbitrary real coefficients.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Theorem 2, p. 80:3, and its proof in §5.2, p. 80:11 (not read; unverified).
