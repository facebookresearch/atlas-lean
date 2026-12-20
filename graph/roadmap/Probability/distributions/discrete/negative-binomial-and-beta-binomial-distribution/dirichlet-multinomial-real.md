# Dirichlet–multinomial mass function

For a finite type `ι`, a natural number `N`,
parameters `a : ι → ℝ` and counts `x : ι → ℕ`, the real number $N!/\prod_i x_i!$ times
$\Gamma(\sum_i a_i)/\Gamma(\sum_i a_i + N) \cdot \prod_i \Gamma(a_i + x_i)/\Gamma(a_i)$ when
$\sum_i x_i = N$, and $0$ otherwise: the multinomial coefficient of `x` times the marginal
likelihood `dirichletMarginal a x`.

## Sources

- introduced here, for the Dirichlet-multinomial distribution of S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650, Corollary 3.2, which is stated there for positive parameters.
