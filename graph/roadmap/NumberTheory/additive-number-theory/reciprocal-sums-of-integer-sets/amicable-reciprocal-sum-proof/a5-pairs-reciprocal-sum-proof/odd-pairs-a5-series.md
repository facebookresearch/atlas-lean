# Odd amicable pairs in $\mathcal A_5$: the computed series

For an integer $k$ let $L_k = \exp(\sqrt{k}/5)$, let $\mu_k$ be the product of $p/(p-1)$ over the first
$\lfloor 4 \log k \rfloor$ odd primes $p$, and let $\nu_k = 2.5$ for $k \le 5000$ and $\nu_k = \mu_k$ for $k > 5000$,
where $\log$ is the natural logarithm. Then

$$
0.005944 \sum_{k \ge 1500} \frac{(\nu_k - 1)\bigl(k - \tfrac12 + \log(\nu_k - 1) - \log(10 L_k) + 0.79\bigr)}{10 L_k}
< 0.3387.
$$

## Depends on

All terminology is defined in the statement.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.2, p. 1518 (the computed sum ending the odd–odd case; $\mu_k$ as in §3.2, p. 1511).
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
