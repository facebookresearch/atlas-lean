# Product of knapsack pseudo-expectations on the block system

There is an absolute constant $c>0$ with the following property. Let $n\ge1$ and let $D$ be an integer with $2\le D\le cn$. In the notation of the [Boolean block system](boolean-block-repeated-squaring-system.md), there is a degree-$D$ [pseudo-expectation](../../lasserre-hierarchy/pseudo-expectation.md) $L$ in the $N=2n^2$ variables $w_{ij}$ for the equations $Y_i^2-Y_{i+1}=0$, $1\le i<n$, such that

- $L(Y_1)=\tfrac12$, so $L(r)=-\tfrac14$ for the objective $r=\tfrac14-Y_1$;
- $|L(m)|\le1$ for every monomial $m$ of degree at most $D$;
- $L(mY_n^2)=2^{-2^n}L(m)$ for every monomial $m$ of degree at most $D-2$.

## Depends on

- [Boolean block system for repeated squaring](boolean-block-repeated-squaring-system.md)
- [Degree-$d$ pseudo-expectation](../../lasserre-hierarchy/pseudo-expectation.md)

## Proof depends on

- [Knapsack pseudo-expectation](knapsack-pseudo-expectation.md)
- [Positivity on squares for products of Boolean knapsack functionals](boolean-knapsack-product-positivity.md): for $k=n$ and $d=D$, the product of the functionals of the blocks is nonnegative on squares.

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, §5.2, p. 80:11, for the product of the knapsack functionals of the blocks (not read; unverified).
