# Boolean quadratic systems with large coefficients in low-degree certificates

**Theorem (Raghavendra–Weitz, Theorem 2).** There is a family of systems of quadratic equations on $N$ variables, including $x_j^2-x_j=0$ for every variable, and an objective polynomial with a degree-two [sum-of-squares certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). Nevertheless every certificate in the theorem’s low-degree range has a large coefficient. With $N$ denoting the paper’s variable count $n$, its displayed range is $d\le\sqrt N$ and its displayed lower bound on the maximum absolute coefficient is $\Omega(N^{-d}2^{\exp(\sqrt N)})$. Coefficients are measured in the usual monomial basis. This is a square-root-scale degree obstruction, not a proof-search time bound.

## Depends on

- [Sum-of-squares certificates, their equality multipliers, and total degree](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). The only Boolean axioms here are the explicitly listed equations.

## Proof depends on


- The repeated-squaring degree-two certificate in §5.1, display $(*)$, and the Boolean block substitution in §5.2.
- The linear-degree Boolean knapsack pseudoexpectation, its product across blocks, and the bound it gives on every low-degree multiple of the terminal equality. Section 5.2 uses an asymptotic knapsack degree bound. The implicit constants and the block count must be reconciled before treating the printed range as an exact cutoff for a particular parametrized instance.
- [Square identity for the Boolean block squaring chain](boolean-squaring-chain-square-identity.md)
- [Positivity on squares for products of Boolean knapsack functionals](boolean-knapsack-product-positivity.md)
- [Grigoriev's Sum-of-Squares degree lower bound for Boolean Knapsack](../../../TheoryOfComputation/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/grigoriev-knapsack-sos-degree-lower-bound.md)

## Expansion

Take $n$ blocks of $2n$ distinct variables $w_{ij}$, so $N=2n^2$, and put $Y_i=\sum_{j=1}^{2n}w_{ij}-n$. The equations are $w_{ij}^2-w_{ij}=0$ for every bit, $Y_i^2-Y_{i+1}=0$ for $1\le i<n$, and $Y_n^2=0$, with no inequalities. For $r=1/4-Y_1$, the [square identity](boolean-squaring-chain-square-identity.md) at $k=n$ and $\epsilon=1/4$ gives a degree-two certificate with $a^2=1/(4n)$ and $b_i^2=n^{2^i-1}$.

The single-block input to the lower bound is the normalized functional form of the [Boolean knapsack degree lower bound](../../../TheoryOfComputation/hierarchy-theorems-and-barriers/proof-complexity-and-barrier-frontiers/grigoriev-knapsack-sos-degree-lower-bound.md). For some absolute $c>0$, all sufficiently large $n$, and integers $2\le d\le cn$, the argument uses a degree-$d$ functional in each block that sends $1$ to $1$, is nonnegative on squares of total degree at most $d$, and annihilates all multiples of the Boolean equations and of $Y_i-\rho_i$ whose total degree is at most $d$, where $\rho_i=(1/2)^{2^{i-1}}$. The prescribed sum in block $i$ is $n+\rho_i$; bit complementation converts the sum $n-\rho_i$ into $n+\rho_i$ without raising degrees. This use of an implicit knapsack constant does not establish the printed numerical cutoff $d\le\sqrt N$ for this specialization.

The [block-product lemma](boolean-knapsack-product-positivity.md) constructs the product functional $\Phi$ from these inputs and gives positivity on the permitted squares: its moment matrix is the principal submatrix of the tensor product of the block moment matrices indexed by monomials of total degree at most $\lfloor d/2\rfloor$. The product rule carries over the Boolean cancellations and gives $\Phi(hY_i)=\rho_i\Phi(h)$ for $\deg h\le d-1$. Thus $\rho_{i+1}=\rho_i^2$ makes $\Phi$ vanish on all degree-at-most-$d$ multiples of the chain equations, and $\Phi(r)=-1/4$. For a monomial $m$ of degree at most $d-2$, two applications of the same substitution rule give $\Phi(mY_n^2)=2^{-2^n}\Phi(m)$. To bound $|\Phi(m)|$, split $m$ into monomials $u,v$ of degrees at most $\lfloor d/2\rfloor$. Boolean reduction gives $\Phi(u^2)=\Phi(u)$ and $\Phi(v^2)=\Phi(v)$; normalization and Cauchy–Schwarz give $0\le\Phi(u^2),\Phi(v^2)\le1$ and hence $|\Phi(m)|\le1$.

The multiplier of $Y_n^2$ has total degree at most $d-2$, so its usual monomial basis has at most $\binom{N+d-2}{d-2}$ nonzero terms. Applying $\Phi$ to the certificate forces the terminal multiplier to contribute at most $-1/4$. The terminal-monomial bound and the exact count therefore force some coefficient of that multiplier to have absolute value at least

$$
\frac{2^{2^n-2}}{\binom{N+d-2}{d-2}}.
$$

If this coefficient is a reduced rational, the bit length of the magnitude of its numerator is at least $2^n-2-\log_2\binom{N+d-2}{d-2}$, since the denominator is a positive integer. The exact count and this rational consequence concern the specialization, not the displayed statement of Theorem 2, and do not presume a finite exact encoding of arbitrary real coefficients.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Theorem 2, p. 80:3, and §§5.1–5.2, pp. 80:10–11. Section 5.2 uses $n$ blocks of $2k$ bits and then takes $k=n$; hence the total number of variables here is $2n^2$. The expansion retains the unspecified constant from the knapsack estimate and does not identify it with the coefficient of $\sqrt N$ in the printed headline.
- [Barak and Steurer, *Integrality Gap for the Knapsack Problem*](https://www.sumofsquares.org/public/lec-lowerbound-knapsack.pdf), Theorem 1: for a sum $s\le m/2$ on $m$ bits the pseudoexpectation has degree $\Omega(s)$. The coefficient argument uses this theorem, not a numerical value of its implicit constant.
