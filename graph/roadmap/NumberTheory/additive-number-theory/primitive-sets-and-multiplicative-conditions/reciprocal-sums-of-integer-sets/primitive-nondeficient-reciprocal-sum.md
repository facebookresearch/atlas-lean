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
- [Exponent-one part of a positive integer](prime-exponent-one-part.md)
- For $m\ge1$, Erdős’s quadratic part of $m$ is `Nat.powerfulPart m`, the [powerful part of a natural number](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/powerful-part.md).
- [A counting bound for integers with many distinct prime divisors](many-distinct-prime-factors-count.md)

## Expansion

Use the exponent-one and quadratic parts in Erdős’s counting argument and the reciprocal-divisor inequality in the many-prime case. Complete the estimates for the exceptions and for the primitive nondeficient integers that satisfy both restrictions. State the resulting upper bound for the number of primitive nondeficient integers up to $x$, including its constants and eventual range. Prove that the bound divided by $x^2$ is integrable on that range, then use partial summation to deduce convergence of the reciprocal sum. For the perfect-number consequence, prove that every positive proper divisor of a perfect number is deficient, then use subset comparison. Link these prerequisites before treating the final convergence statement as a proof task. Divisibility-primitiveness alone does not suffice: no prime divides a different prime, yet the reciprocal sum over all primes diverges.

## Sources

- Paul Erdős, *On primitive abundant numbers*, Journal of the London
  Mathematical Society 10 (1935), 49–58, opening definition, convergence
  statement and counting estimates on p. 49:
  <https://users.renyi.hu/~p_erdos/1935-05.pdf>.
  The opening paragraph credits the convergence theorem to Erdős's earlier
  paper in the same journal, volume 9 (1934), 278–283.
