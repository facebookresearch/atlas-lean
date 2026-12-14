# Kindler–Safra junta approximation theorem

Fix a bias $0 < p < 1$ and an integer $k \ge 1$. There is a constant $J$, depending only on $k$ (and $p$), such that the following holds. If a Boolean function $f : \mathcal{P}([n]) \to \{-1, 1\}$ has [weight on biased Walsh products of size greater than $k$](p-biased-low-degree-truncation-degree-and-linearity.md)

$$\varepsilon = \sum_{|S| > k} \widehat{f}(S)^2,$$

then $f$ is a $((1 + o(1))\varepsilon, J)$-[junta](p-biased-juntas.md): some Boolean function $g$ depending on at most $J$ coordinates has $\Pr_{x \sim \mu^n_p}[f(x) \ne g(x)] \le (1 + o(1))\varepsilon$, where $o(1)$ tends to $0$ as $\varepsilon \to 0$. The weight $\varepsilon$ is the same for the characters $\varphi_S$, which differ from Kindler's $\chi_S$ by the sign $(-1)^{|S|}$. For $p = \tfrac12$ this is the statement for the uniform measure on $\{-1, 1\}^n$, with the usual Fourier coefficients.

## Remarks

The source's claims beyond the statement above. Kindler writes: "Theorem 12.3 was proven in [FKN01] for the case $k = 1$, and with respect to the uniform measure $\mu_{1/2}$." (Chapter 12), and quotes: "Theorem [Bou01]. Let $f : \mathcal{P}([n]) \to \{-1, 1\}$ be a boolean function, and let $k$ be a positive integer and $\epsilon > 0$ any fixed constant. Then for every $\eta > 0$ there is a constant $c_\eta$, such that if $\sum_{|S|>k} \widehat{f}(S)^2 < c_\eta k^{-\frac12 - \eta}$ then $f$ is an $(\epsilon, k^{10k})$-junta with respect to $\mu_{1/2}$." (Chapter 12), where [Bou01] is J. Bourgain, "On the distribution of the Fourier spectrum of Boolean functions", *Israel Journal of Mathematics* 131 (2002); see [Bourgain's Fourier tail bound](bourgain-fourier-tail-bound.md).

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)
- [Juntas and approximate juntas under the $p$-biased measure](p-biased-juntas.md)

## Proof depends on

- [High-frequency Friedgut–Kalai–Naor theorem](high-frequency-fkn-theorem.md)
- [Small variation off a set gives a nearby function of that set](small-variation-off-a-set-gives-a-nearby-function-of-that-set.md)

## Background

- [$p$-biased Friedgut–Kalai–Naor theorem](p-biased-fkn-theorem.md): the case $k = 1$.
- [Majority Is Stablest](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md): Invariance-principle counterpart for low-influence functions in hardness of approximation.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Theorem 12.3 (Chapter 12), which "follows from Theorem 16.1, using the same proof as in Corollary 15.2" (Chapter 16): apply Theorem 16.1 to $f^{\le k}$, which is within $\varepsilon$ of the Boolean $f$, and then Proposition 13.8.
