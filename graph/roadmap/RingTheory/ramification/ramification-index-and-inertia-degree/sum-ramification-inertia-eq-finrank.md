# Ramification indices times inertia degrees sum to the rank

Let $R$ be an integral domain, $S$ a commutative $R$-algebra that is finite and flat as an
$R$-module, and $\mathfrak p$ a prime ideal of $R$. For each of the finitely many prime ideals
$\mathfrak q$ of $S$ lying over $\mathfrak p$, let

- $e(\mathfrak q)$, the ramification index of $\mathfrak q$ over $R$, be the length of
  $S_{\mathfrak q}/\mathfrak pS_{\mathfrak q}$ as a module over the localization $S_{\mathfrak q}$;
- $f(\mathfrak q)$, the inertia degree of $\mathfrak q$ over $R$, be the degree of the residue field
  of $S_{\mathfrak q}$ over the residue field of $R_{\mathfrak p}$.

Then

$$
\sum_{\mathfrak q}e(\mathfrak q)\,f(\mathfrak q)=\operatorname{rank}_RS ,
$$

where the sum runs over the prime ideals of $S$ lying over $\mathfrak p$, and
$\operatorname{rank}_RS$ is the rank of the $R$-module $S$: the dimension of
$S\otimes_R\operatorname{Frac}(R)$ over the fraction field $\operatorname{Frac}(R)$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/RingTheory/RamificationInertia/Basic.lean`,
  `Ideal.sum_ramification_inertia_eq_finrank` (lines 69–75).
