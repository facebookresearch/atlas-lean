# Théorème 1 and a bound on the 2-adic valuation of the class number

Let $D < 0$ be a
fundamental discriminant and $C$ a real number with

$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(|D|)$ is the set of primes dividing $|D|$ other than the largest one and $h(D)$ is the
Gauss class number (Oesterlé's Théorème 1 at $D$). If $v_2(h(D)) \le k$, then

$$\log |D| \le \mathrm{tableBound}(k)^{-1}\, C\, h(D).$$

Here $P(|D|)$ is `D.natAbs.primeFactors` with its largest element erased and $v_2(h(D))$ is
`padicValNat 2 (gaussClassNumber D)`.

The proof: $P(|D|)$ has at most $v_2(h(D)) \le k$ elements by genus theory
(`MetaMathlibExt.card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`), so
$\vartheta(|D|) \ge \mathrm{tableBound}(k) > 0$ (`tableBound_le_prod_factor`), and
$\log |D| \ge 0$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and the deduction on pp. 310–311.
