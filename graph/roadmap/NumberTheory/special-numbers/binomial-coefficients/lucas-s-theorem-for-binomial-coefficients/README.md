# Lucas’s theorem for binomial coefficients

Let $p$ be prime and $a,n,k\in\mathbb N$ with $n,k<p^a$. Denote the base-$p$ digits by $n_i=\lfloor n/p^i\rfloor\bmod p$ and $k_i=\lfloor k/p^i\rfloor\bmod p$. Then

$$\binom nk\equiv\prod_{i=0}^{a-1}\binom{n_i}{k_i}\pmod p.$$

A binomial coefficient is zero when its lower entry exceeds its upper entry; for $a=0$ the product is empty.

## Idea

The test looks at columns in the two digit expansions independently. A lower digit larger than the corresponding upper digit makes its factor vanish modulo $p$.

## Statements

- [A digit product for a binomial coefficient modulo a prime](a-digit-product-for-a-binomial-coefficient-modul.md) — `Choose.choose_modEq_prod_range_choose_nat`.
