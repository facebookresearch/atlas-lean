# Euclidean isoperimetric inequality in n dimensions

Among all nonempty compact sets in $\mathbb{R}^n$ of given positive volume, outer Minkowski surface area satisfies $S(K) \ge n \omega_n^{1/n} \operatorname{vol}_n(K)^{(n-1)/n}$, and among compact convex bodies with nonempty interior Euclidean balls uniquely achieve equality.

Let $n \ge 2$ and let $K \subset \mathbb{R}^n$ be a nonempty compact set with $\operatorname{vol}_n(K) > 0$. Define the **outer Minkowski surface area** of $K$ by

$$S(K) = \liminf_{\varepsilon \to 0^+} \frac{\operatorname{vol}_n(K + \varepsilon B_2^n) - \operatorname{vol}_n(K)}{\varepsilon},$$

which for a compact convex body $K$ with nonempty interior ($\operatorname{vol}_n(K) > 0$) exists as a limit equal to $n V_1(K, B_2^n)$ and agrees with $\mathcal{H}^{n-1}(\partial K)$. Let $\omega_n = \operatorname{vol}_n(B_2^n) = \pi^{n/2}/\Gamma(n/2 + 1)$. Then

$$S(K) \ge n\,\omega_n^{1/n}\, \operatorname{vol}_n(K)^{(n-1)/n}.$$

For convex bodies $K$ with $\operatorname{vol}_n(K) > 0$, equality holds if and only if $K$ is a Euclidean ball $\overline{B}(x_0, r)$ ($r > 0$). In dimension $n = 2$ ($\omega_2 = \pi$), this recovers $L^2 \ge 4\pi A$.

## Depends on

- [Brunn–Minkowski inequality](../brunn-minkowski.md)
- [Minkowski's first and second inequalities for mixed volumes](minkowski-first-and-second-inequalities.md)
- [Isoperimetric inequality](../../extremal-volume-and-area-bounds/isoperimetric-inequality.md)

## Proof depends on

- [Brunn–Minkowski inequality](../brunn-minkowski.md)
- [Minkowski's first and second inequalities for mixed volumes](minkowski-first-and-second-inequalities.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 7, §7.2, Theorem 7.2.1 (isoperimetric case), p. 382.
- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), Bull. Amer. Math. Soc. 39 (2002), 355–405, §3, Theorem 3.1.
