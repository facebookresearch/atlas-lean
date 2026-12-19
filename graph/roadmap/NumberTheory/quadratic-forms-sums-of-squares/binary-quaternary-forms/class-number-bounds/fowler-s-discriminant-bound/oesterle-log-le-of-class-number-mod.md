# Oesterlé's 2-adic consequences of Théorème 1

Let $D < 0$ be a fundamental discriminant,
let $P(|D|)$ be the set of primes dividing $|D|$ other than the largest one, let $h(D)$ be the
Gauss class number, and let $C$ be a real number with

$$\vartheta(|D|) \log |D| \le C\, h(D), \qquad
  \vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)$$

(Oesterlé's Théorème 1 at $D$). Then, with the same constant $C$,
- $h(D)$ odd $\Rightarrow \log |D| \le C\, h(D)$;
- $h(D) \equiv 2 \pmod 4 \Rightarrow \log |D| \le 4C\, h(D)$;
- $h(D) \equiv 4 \pmod 8 \Rightarrow \log |D| \le 12C\, h(D)$;
- $h(D) \equiv 8 \pmod{16} \Rightarrow \log |D| \le 36C\, h(D)$.

The proof: by genus theory $P(|D|)$ has at most $v_2(h(D))$ elements, and the factors of
$\vartheta$ are $\tfrac13, \tfrac14, \tfrac13, \tfrac38$ at $p = 2, 3, 5, 7$ and at least
$\tfrac12$ at every other prime (`OesterleTwoAdic.log_le_of_mod_two_pow`).

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and the four implications on pp. 310–311.
