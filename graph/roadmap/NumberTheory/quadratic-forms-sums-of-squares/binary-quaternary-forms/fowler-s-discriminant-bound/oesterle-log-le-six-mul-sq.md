# Fowler's square bound from Théorème 1

Let $D < 0$ be a fundamental discriminant and $C$ a
real number with

$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(|D|)$ is the set of primes dividing $|D|$ other than the largest one and $h(D)$ is the
Gauss class number (Oesterlé's Théorème 1 at $D$). Then

$$\log |D| \le 6\, C\, h(D)^2.$$

With Oesterlé's admissible constant $C = 7000$ this is Fowler's $h(D)^2 \ge \log |D| / 42000$.

The proof: $\vartheta(|D|) \ge \tfrac16\, 2^{-v_2(h(D))}$
(`MetaMathlibExt.oesterle_product_lower_bound`) and $2^{v_2(h(D))} \le h(D)$ when $h(D) \ne 0$;
when $h(D) = 0$ the hypothesis forces $\log |D| = 0$.

## Sources

- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint arXiv:2405.06456v2, Proposition 2.6 and its proof, pp. 8–9, whose argument runs with any constant in place of $7000$.
