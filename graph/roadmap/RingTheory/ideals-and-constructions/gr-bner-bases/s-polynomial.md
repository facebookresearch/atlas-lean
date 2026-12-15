# S-polynomial of two multivariate polynomials

Let $R$ be a commutative ring, $\sigma$ a set of variables and $\preceq$ a [monomial order](monomial-order.md) on $\sigma$. For a nonzero $f$ in the [multivariate polynomial ring](multivariate-polynomial-ring.md) $R[x_i : i \in \sigma]$ write $\deg f$ for the exponent vector of its leading monomial and $\mathrm{lc}(f)$ for its leading coefficient, with $\deg 0 = 0$ and $\mathrm{lc}(0) = 0$. The *S-polynomial* of $f$ and $g$ is

$$
S(f, g) = \mathrm{lc}(g)\, x^{\deg g - \deg f} f - \mathrm{lc}(f)\, x^{\deg f - \deg g} g ,
$$

where the differences of exponent vectors are truncated at $0$ in each coordinate, so that $x^{\deg g - \deg f} x^{\deg f} = x^{\deg f - \deg g} x^{\deg g}$ is the least common multiple of the two leading monomials.

## Depends on

- [Monomial order](monomial-order.md)
- [Multivariate polynomial ring](multivariate-polynomial-ring.md)

## Proof depends on

None.

## Sources

- H. Sterk, *Algebra 3: algorithms in algebra*, lecture notes, 2003–2004 (<https://sterk.win.tue.nl/algebra3/hoofd.pdf>): Definition 1.6.6.
