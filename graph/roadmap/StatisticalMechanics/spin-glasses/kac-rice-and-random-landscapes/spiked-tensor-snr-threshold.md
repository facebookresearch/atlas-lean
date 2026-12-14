# Spiked tensor SNR threshold and the equatorial band

Maximizing the critical-point complexity over the objective value gives an explicit function of the correlation alone, in two pieces across a critical correlation $m_c$. The informative piece is never positive and vanishes exactly at one correlation once the signal-to-noise ratio reaches $\lambda_c(p)$; below that threshold informative critical points are exponentially rare, while uninformative ones persist in a band about the equator at every $\lambda$.

Let $p \ge 3$ and $\lambda > 0$, and let $S_\star(m, x)$ be the critical-point complexity. Write $S_\star(m) := \max_x S_\star(m, x)$.

**Proposition (explicit projection).** With the critical correlation

$$
m_c(\lambda, p) := \Bigl(\frac{p - 2}{\lambda \sqrt{2p(p-1)}}\Bigr)^{1/p},
$$

one has, for $m \in [0, 1]$, $S_\star(m) = S_U(m)$ when $0 \le m < m_c$ and $S_\star(m) = S_G(m)$ when $m \ge m_c$, where

$$
S_U(m) = \tfrac{1}{2}\log(1 - m^2) - p \lambda^2 m^{2p-2}(1 - m^2) + \tfrac{p}{p-2}\lambda^2 m^{2p} + \tfrac{1}{2}\log(p - 1),
$$

$$
S_G(m) = \tfrac{1}{2}\log(1 - m^2) - p\lambda^2 m^{2p-2}(1 - m^2) - \Bigl(\sqrt{\tfrac{1}{2}p}\,\lambda m^p\Bigr)^2 + \sqrt{\tfrac{1}{2}p}\,\lambda m^p \sqrt{1 + \tfrac{1}{2}p \lambda^2 m^{2p}} + \sinh^{-1}\Bigl(\sqrt{\tfrac{1}{2}p}\,\lambda m^p\Bigr).
$$

For $\lambda < (p-2)/\sqrt{2p(p-1)}$ the critical correlation exceeds $1$, so $S_\star \equiv S_U$ on the hemisphere and the landscape looks as it does at $\lambda = 0$.

**Proposition (the threshold).** $S_G(m) \le 0$ for every $m \in [0, 1]$, with $S_G(m) = 0$ exactly when

$$
m^{2p-4}(1 - m^2) = \frac{1}{2 p \lambda^2}.
$$

Setting

$$
\lambda_c(p) := \sqrt{\frac{1}{2p}\, \frac{(p-1)^{p-1}}{(p-2)^{p-2}}},
$$

if $\lambda < \lambda_c(p)$ then $S_G < 0$ throughout, and if $\lambda \ge \lambda_c(p)$ then $S_G$ has a unique zero in $[m_c, 1]$.

So $\lambda_c(p)$ marks a qualitative change. Below it, critical points correlated with the signal are exponentially rare. At or above it, the unique zero is the only correlation above $m_c$ at which they are not, and it is the best correlation with the signal the landscape offers. Away from the informative region the picture is unchanged by the signal: uninformative local maxima stay exponentially numerous in expectation near the equator $m = 0$ for every fixed $\lambda$, and the width of that positive-complexity band shrinks only as $\lambda$ grows.

## Depends on

- [Spiked tensor complexity functions and their large deviation bounds](spiked-tensor-complexity-large-deviations.md): the complexity function $S_\star(m, x)$ whose projection this is

## Proof depends on

- [Spiked tensor complexity functions and their large deviation bounds](spiked-tensor-complexity-large-deviations.md): the closed form of $S_\star$, maximized over $x$ by elementary calculus, with the root analysis of $m^{2p-4}(1 - m^2) = (2p\lambda^2)^{-1}$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §2, Propositions 1 and 2, proved in its appendix, [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
