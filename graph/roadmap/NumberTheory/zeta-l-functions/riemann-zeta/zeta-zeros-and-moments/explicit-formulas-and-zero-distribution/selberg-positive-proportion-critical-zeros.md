# Selberg's positive-proportion theorem for critical-line zeros

A positive proportion of all nontrivial zeros of the Riemann zeta function lie on the critical line $\operatorname{Re}(s) = \tfrac{1}{2}$, unconditionally.

There exist absolute constants $c > 0$ and $T_0 \ge 2$ such that for every real $T \ge T_0$,

$$
N_0(T) \ge c\, N(T),
$$

where $N(T)$ counts all nontrivial zeros of $\zeta(s)$ with $0 < \operatorname{Im}(\rho) \le T$ and $N_0(T)$ counts those with $\operatorname{Re}(\rho) = \tfrac{1}{2}$.

## Depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)

## Proof depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)

## Expansion

Break the proof into: (1) defining Hardy's real-valued function $Z(t) = e^{i\vartheta(t)}\zeta(\tfrac{1}{2} + it)$ and Selberg's mollifier $\psi(s) = \sum_{\nu \le X} \alpha_\nu \nu^{-s}$ with $X = T^\delta$ (for small $\delta > 0$) designed to dampen large fluctuations of $\zeta(\tfrac{1}{2} + it)$; (2) comparing the local integrals $I(t, H) = \int_t^{t+H} Z(u) |\psi(\tfrac{1}{2} + iu)|^2\,du$ and $J(t, H) = \int_t^{t+H} |Z(u)| |\psi(\tfrac{1}{2} + iu)|^2\,du$ on intervals of length $H = A / \log T$, where any strict inequality $|I(t, H)| < J(t, H)$ forces a sign change (hence an odd-order zero) of $Z$ in $(t, t+H)$; (3) bounding the mean square $\int_T^{2T} |I(t, H)|^2\,dt$ and $\int_T^{2T} J(t, H)^2\,dt$ using twisted mean-value estimates for $\zeta(\tfrac{1}{2} + it)\psi(\tfrac{1}{2} + it)^2$; and (4) applying Cauchy–Schwarz to show a positive proportion of intervals $[t, t+H] \subset [T, 2T]$ contain a sign change.

## Sources

- A. Selberg, *On the zeros of Riemann's zeta-function*, Skr. Norske Vid.-Akad. Oslo I (1942), no. 10, 1–59.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Section 14.3 Notes, p. 461.
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Chapter 10, pp. 262–278.
