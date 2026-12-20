# Reciprocal sum of primitive nondeficient numbers

Let $\sigma(n)$ denote the sum of the positive divisors of $n$. Let
$\mathcal N$ consist of the positive integers $n$ such that
$\sigma(n)\ge2n$ but $\sigma(d)<2d$ for every positive proper divisor
$d$ of $n$. Then

$$
\sum_{n\in\mathcal N}\frac1n<\infty.
$$

These are the primitive nondeficient numbers, called primitive abundant
numbers in Erdős's cited paper. The weak inequality at $n$ is intentional.
Every perfect number belongs to this set, so the reciprocal sum over all
perfect numbers, including any odd perfect numbers, also converges.

## Depends on

- [Primitive nondeficient numbers](../../../arithmetic-functions/perfect-numbers/primitive-non-deficient-numbers/is-primitive-nondeficient.md).

## Proof depends on

The counting and summation prerequisites are specified under Expansion.

## Expansion

Extract Erdős's upper bound for the number of primitive nondeficient
integers up to $x$, with its constants and eventual range, and prove that
the resulting bound divided by $x^2$ is integrable. Add the partial-summation
bridge to convergence. For the perfect-number consequence, show that every
proper divisor of a perfect number is deficient, then use subset comparison.
Link these prerequisites before exposing the final convergence theorem as a
proof task. Mere primitiveness under divisibility would not suffice: the
set of all primes is primitive and has divergent reciprocal sum.

## Sources

- Paul Erdős, *On primitive abundant numbers*, Journal of the London
  Mathematical Society 10 (1935), 49–58, opening definition, convergence
  statement and counting estimates on p. 49:
  <https://users.renyi.hu/~p_erdos/1935-05.pdf>.
  The opening paragraph credits the convergence theorem to Erdős's earlier
  paper in the same journal, volume 9 (1934), 278–283.
