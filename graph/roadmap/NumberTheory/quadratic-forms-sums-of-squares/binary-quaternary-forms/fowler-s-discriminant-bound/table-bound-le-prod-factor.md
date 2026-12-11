# Oesterlé's table

For a finite set $P$ of at most $k$ primes,

$$\mathrm{tableBound}(k) \le
  \prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $\mathrm{tableBound}(k)$ is $1, \tfrac14, \tfrac1{12}, \tfrac1{36}$ for $k = 0, 1, 2, 3$ and
$\tfrac16 \left(\tfrac12\right)^k$ for $k \ge 4$, obtained from the four exceptional factor values
and the lower bound $\tfrac12$ at every remaining prime.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, whose factors at $p = 2, 3, 5, 7$ and bound for $p \ge 11$ give the constants $1, 4, 12, 36$ of his implications; for $k \ge 4$, Guy Fowler, arXiv:2405.06456v2, proof of Proposition 2.6, p. 8.
