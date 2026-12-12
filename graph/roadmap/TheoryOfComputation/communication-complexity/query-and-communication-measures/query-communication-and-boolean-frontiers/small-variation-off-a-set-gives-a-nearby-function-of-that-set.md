# Small variation off a set gives a nearby function of that set

Fix $0 < p < 1$. Let $f : \mathcal{P}([n]) \to \{-1, 1\}$ be Boolean, $I \subseteq [n]$, $\overline{I} = [n] \setminus I$ and $\varepsilon > 0$. If the [variation](p-biased-walsh-expansion-variation-and-juntas.md) of $f$ on $\overline{I}$ satisfies $\mathrm{Vr}_f(\overline{I}) < 2\varepsilon$, then some Boolean function $g : \mathcal{P}([n]) \to \{-1, 1\}$ depending only on the coordinates in $I$ has

$$\Pr_{x \sim \mu^n_p}[f(x) \ne g(x)] < \varepsilon.$$

One may take $g = \operatorname{sign}(\mathrm{Avg}_{\overline{I}}[f])$, with $\operatorname{sign}(0) = 1$.

## Depends on

- [$p$-biased Walsh expansion, variation and juntas](p-biased-walsh-expansion-variation-and-juntas.md)

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Proposition 13.8 and its proof (Chapter 13).
