# High-frequency Friedgut–Kalai–Naor theorem

Fix $0 < p < 1$ and an integer $k \ge 1$. Let $f : \mathcal{P}([n]) \to \mathbb{R}$ have [degree](p-biased-walsh-expansion-variation-and-juntas.md) $k$, $f^{>k} = 0$, and let $\varepsilon = \| |f| - 1 \|_2^2$ be its squared distance from the nearest Boolean function. Then there is a set $\mathcal{J} \subseteq [n]$ of coordinates, of size bounded by a constant depending only on $k$ (and $p$), such that

$$\mathrm{Vr}_f(\overline{\mathcal{J}}) \le (1 + o(1))\, \varepsilon, \qquad \overline{\mathcal{J}} = [n] \setminus \mathcal{J},$$

where $o(1)$ tends to $0$ as $\varepsilon \to 0$. Explicitly, with $\delta = \min\{\delta_p, \delta_{1/2}\}$, the smaller of the constants of the [hypercontractivity of the $p$-biased noise operator](hypercontractivity-of-the-p-biased-noise-operator.md) for $p$ and for $\tfrac12$, and $\tau = \delta^{16k} / (3 \cdot 1064^4)$, one may take $\mathcal{J} = \{i : \mathrm{Vr}_f(\{i\}) > \tau\}$, which has at most $k/\tau$ elements, and when $\varepsilon < \tau$,

$$\mathrm{Vr}_f(\overline{\mathcal{J}}) < \varepsilon \bigl(1 + 1064\, \delta^{-4k} (2\varepsilon)^{1/4}\bigr).$$

## Depends on

- [$p$-biased Walsh expansion, variation and juntas](p-biased-walsh-expansion-variation-and-juntas.md)

## Proof depends on

- [Hypercontractivity of the $p$-biased noise operator from 2 to 4](hypercontractivity-of-the-p-biased-noise-operator.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Theorem 16.1 and its proof (Chapter 16, Section 16.1 with Lemma 16.2, Propositions 16.3 and 16.4, and Claim 14.10); Lemma 16.2 takes "$\delta = \min(\delta_p, \delta_{1/2})$ … the minimum between the $\delta$ parameters obtained from Theorem 13.13 for $p$ and for $1/2$" and is proved with Claim 14.10 on the product $\mu^l_p \times \mu^m_{1/2}$ (Section 16.2).
