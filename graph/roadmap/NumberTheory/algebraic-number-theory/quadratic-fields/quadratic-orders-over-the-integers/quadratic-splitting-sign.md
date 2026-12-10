# The splitting sign of a rational prime in a quadratic field

For a number field $K$ with
ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`) and a natural number $p$, let $F$ be the
multiset `normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})` of normalized prime factors
of $p\mathcal{O}_K$; when $p \neq 0$ its product is $p\mathcal{O}_K$. The sign is

* $1$ if $F$ has exactly two distinct elements;
* $-1$ otherwise, if $F$ has exactly one element counted with multiplicity;
* $0$ in all remaining cases (in particular for $p = 0$, where $F$ is empty).

For a rational prime $p$ in a quadratic field these are the split, inert and ramified cases: when
$[K : \mathbb{Q}] = 2$ and $p$ is prime, the sign is $1$ exactly when $p$ splits, $-1$ exactly
when $p$ is inert ($p\mathcal{O}_K$ prime), and $0$ exactly when
$p\mathcal{O}_K = \mathfrak{p}^2$ ($p$ ramifies); see
`NumberField.normalizedFactors_span_natCast_of_finrank_eq_two` and
`NumberField.quadraticSplittingSign_eq_zero_iff`. The definition makes sense for every number
field and every $p$, where it carries no meaning beyond the above description.
