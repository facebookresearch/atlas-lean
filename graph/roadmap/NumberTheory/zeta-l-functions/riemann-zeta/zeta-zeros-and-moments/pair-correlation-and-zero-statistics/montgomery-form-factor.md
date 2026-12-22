# Montgomery's pair-correlation form factor $F(\alpha, T)$

Montgomery's form factor $F(\alpha, T)$ is the normalized weighted Fourier transform of the pairwise differences $\gamma - \gamma'$ between nontrivial zeta-zero ordinates up to height $T$.

Let $w(u) := \frac{4}{4 + u^2}$ for $u \in \mathbb{R}$ (so $w(0) = 1$ and $w(u) > 0$ everywhere). For every real number $\alpha \in \mathbb{R}$ and every real $T \ge 2$, define Montgomery's pair-correlation form factor by

$$
F(\alpha, T) := \left(\frac{T}{2\pi} \log T\right)^{-1} \sum_{\substack{0 < \gamma \le T \\ 0 < \gamma' \le T}} T^{i\alpha(\gamma - \gamma')} w(\gamma - \gamma'),
$$

where $\gamma$ and $\gamma'$ independently run over the imaginary parts of the nontrivial zeros $\rho = \beta + i\gamma$ of $\zeta(s)$ with $0 < \gamma \le T$, each counted with its multiplicity as a zero of $\zeta(s)$.

Assuming the Riemann hypothesis, $F(\alpha, T)$ is real-valued and even in $\alpha$, that is, $F(-\alpha, T) = F(\alpha, T)$ for all $\alpha \in \mathbb{R}$ (Montgomery 1973, Section 1, p. 181; Goldston 2005, Section 4).

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [The open critical strip](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)

## Proof depends on

None.

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), equation (1), p. 181.
- D. A. Goldston, *Notes on pair correlation of zeros and prime numbers*, in *Recent Perspectives in Random Matrix Theory and Number Theory*, [LMS Lecture Note Series 322, Cambridge University Press (2005), 79–110](https://doi.org/10.1017/CBO9780511550492.005) ([arXiv:math/0412313](https://arxiv.org/abs/math/0412313)), Section 4.
