# The Dirichlet–multinomial law is a Dirichlet mixture of multinomial laws

Let
$a = (a_0, \dots, a_m)$ have positive entries, let `N` be a natural number and `x` a count vector.
Drawing a probability vector `p` from the Dirichlet distribution $\mathrm{Dir}(a)$ and then the
counts of `N` independent draws from `p` gives the counts `x` with probability
`dirichletMultinomialReal N a x`:
$\int$ `ofReal (multinomialReal N p x)` $d\,\mathrm{Dir}(a)(p)$
= `ofReal (dirichletMultinomialReal N a x)`.

## Sources

- derived here, from `lintegral_prod_pow_dirichletMeasure`.
