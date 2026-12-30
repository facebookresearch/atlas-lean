# Surviving monomials from degree bounds on digit prefixes

Let $k$ be an algebraically closed field of prime characteristic $p$, let $d\ge n\ge 1$ be
integers and put $R=k[x_1,\ldots,x_n]$. For $e\ge 1$ write
$I_e=(x_1^{p^e},\ldots,x_n^{p^e})$.

Fix $e\ge1$ and digits $0\le a_j<p$ for $1\le j\le e$. Put $N_0=0$ and
$N_j=pN_{j-1}+a_j$. For every exponent vector $\alpha$ of nonnegative integers with
$|\alpha|=\sum_i\alpha_i=d$, take a separate indeterminate $c_\alpha$. Write
$F=\sum_{|\alpha|=d} c_\alpha x^\alpha$. Then

$$
F^{N_e}\notin I_e\,k[c_\alpha,x_1,\ldots,x_n]
\quad\Longleftrightarrow\quad dN_j\le n(p^j-1)\quad(1\le j\le e).
$$

The nonmembership on the left means that some monomial $x^\beta$ with all $\beta_i<p^e$
has a coefficient in $F^{N_e}$ that is a nonzero polynomial in the $c_\alpha$. This includes $F^0=1$.

## Depends on

- [Characteristic of a field](../../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Multivariate polynomials and their coefficients](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md)
- [Frobenius powers](../bracket-power.md) and [their generators](../generators-and-iteration.md)

## Proof depends on

- [Frobenius powers of finite sums](../../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)
- The multinomial formula for powers less than the characteristic.

## Expansion

Compare the sufficient direction with Key Lemma 4.8. Check that the chosen coefficient
monomial determines the multiplicities separately at every digit, including zero digits.

## Sources

The equivalence for independent coefficient variables is derived here. Compare
Karen E. Smith and Adela Vraciu, *Values of the F-pure threshold for homogeneous polynomials*,
arXiv:2207.11800v1, Key Lemma 4.8, pp. 8–10.
