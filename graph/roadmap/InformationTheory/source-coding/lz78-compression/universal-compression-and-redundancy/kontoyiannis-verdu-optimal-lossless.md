# Kontoyiannis–Verdú nonasymptotic optimal lossless compression

For memoryless sources, the best one-to-one lossless compression rate at blocklength n and excess-length probability epsilon is the entropy plus a Gaussian varentropy term, minus a (log n)/(2n) correction, with matching nonasymptotic bounds.

**Theorem (Kontoyiannis–Verdú, 2014).** Let $X_1, X_2, \ldots$ be i.i.d. on a finite alphabet with entropy $H$ and varentropy $V = \operatorname{Var}[\log_2 P_X(X_1)] > 0$ (logarithms base $2$). For $0 < \varepsilon < 1$ let $R^*(n, \varepsilon)$ be the minimal $R$ such that some injective (one-to-one, not necessarily prefix-free) code $f_n : \mathcal{X}^n \to \{0,1\}^*$ satisfies $P[\ell(f_n(X_1^n)) > nR] \le \varepsilon$. Then

$$
R^*(n, \varepsilon) = H + \sqrt{\frac{V}{n}}\, Q^{-1}(\varepsilon) - \frac{\log_2 n}{2n} + O\!\left(\frac{1}{n}\right),
$$

where $Q$ is the standard Gaussian complementary distribution function.

## Expansion

The optimal one-to-one code sorts sequences by decreasing probability and assigns the $i$-th one the $i$-th shortest binary string, so its length is $\lfloor \log_2 i \rfloor$. Nonasymptotic bounds sandwich $P[\ell > nR]$ between tail probabilities of the information density $\log_2(1/P_{X^n}(X^n))$ shifted by terms of order $\log_2 n$. The Berry–Esseen theorem for the i.i.d. information density then gives the Gaussian term, and a careful lattice/non-lattice analysis gives the $-\tfrac{1}{2n}\log_2 n$ correction.

Key unstated prerequisites needed before this node is ready for formalization:

- The optimal one-to-one code and its length function in terms of probability rank.
- Information spectrum (distribution of $\log_2(1/P(X^n))$) bounds for fixed-length compression.
- The Berry–Esseen theorem for sums of i.i.d. bounded random variables.

## Depends on

- [AEP and typical sets (finite iid)](../../remaining-clauses-of-aep-and-typical-sets.md)
- [Shannon source coding lower bound](../../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)

## Proof depends on

- [AEP and typical sets (finite iid)](../../remaining-clauses-of-aep-and-typical-sets.md)
- [Shannon source coding lower bound](../../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)
- [Kraft's inequality for prefix codes](../../kraft-mcmillan-lengths.md)

## Sources

- I. Kontoyiannis and S. Verdú, "Optimal lossless data compression: non-asymptotics and asymptotics", *IEEE Transactions on Information Theory* 60(2) (2014), 777–795, [doi:10.1109/TIT.2013.2291007](https://doi.org/10.1109/TIT.2013.2291007) (main nonasymptotic bounds and their Gaussian asymptotics).
