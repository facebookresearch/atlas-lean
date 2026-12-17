# Cramér's rate at an upper support endpoint is determined by its atom

Let $X$ be a measurable
real random variable on a probability space, let $X\le B$ almost surely, and
put $p=\Pr(X=B)$. For every sample size $n$, the probability that the sum of
$n$ independent copies is at least $nB$ is $p^n$.

Write $\psi(t)=\log\mathbb E[\exp(tX)]$ on the domain of finite exponential
moments. If $p>0$, then $\psi(t)-tB$ tends to $\log p$ as $t\to+\infty$,
and the least upper bound of $tB-\psi(t)$ over that domain is $-\log p$.
If $p=0$, the centered log moment tends to $-\infty$ and the same set of
conjugate values is unbounded above.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.14(c), (III.3), p. 332, asks to compare the conjugate and the endpoint tail exponent. The formulation for any almost-sure upper bound, without requiring finite moments at negative tilts, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
