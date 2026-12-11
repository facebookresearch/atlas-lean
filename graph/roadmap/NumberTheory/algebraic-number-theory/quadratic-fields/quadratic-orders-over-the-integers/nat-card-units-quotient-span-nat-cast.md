# Number of units of $\mathcal{O}_K/f\mathcal{O}_K$ for a quadratic field

Let $K$ be a
number field with $[K : \mathbb{Q}] = 2$, with ring of integers $\mathcal{O}_K$
(`integralClosure ℤ K`), and let $f \geq 1$ be an integer. Then the unit group of the finite
ring $\mathcal{O}_K/f\mathcal{O}_K$ has

$$\#\bigl((\mathcal{O}_K/f\mathcal{O}_K)^\times\bigr) = f^2 \prod_{p \mid f}
\left(1 - \frac{1}{p}\right)\left(1 - \frac{\chi(p)}{p}\right)$$

elements, as an identity of rational numbers, where $p$ runs over the prime factors of $f$
(`Nat.primeFactors`) and $\chi(p)$, given by `NumberField.quadraticSplittingSign K p`, is $1$,
$-1$ or $0$ as $p$ splits, is inert or ramifies in $K$.

The proof applies `Ideal.natCard_units_quotient` (the count
$N(\mathfrak{a}) \prod_{\mathfrak{p} \mid \mathfrak{a}} (1 - 1/N(\mathfrak{p}))$, attributed
there to F. Keune, *Number Fields*, 2023, Chapter 6, Exercise 1(iii)) to
$\mathfrak{a} = f\mathcal{O}_K$, of norm $f^2$, and groups the primes $\mathfrak{p} \mid f$ by the
rational prime below them, using the decomposition
`NumberField.normalizedFactors_span_natCast_of_finrank_eq_two`.

For $K = \mathbb{Q}(i)$ and $f = p$ prime this recovers the number $n_p$ of units of
$\mathbb{Z}[i]/p\mathbb{Z}[i] \cong \mathbb{F}_p[T]/(T^2 + 1)$ computed in K. Conrad,
*The conductor ideal of an order*, Example 5.4 (pp. 16–17): for $p = 2$ the ring "has two
units"; for $p > 2$, "$n_p = p^2 - 1 = (p-1)(p+1)$" when $\mathbb{F}_p[T]/(T^2 + 1)$ is a field
and "$n_p = (p-1)^2$" when it is isomorphic to $\mathbb{F}_p \times \mathbb{F}_p$.
