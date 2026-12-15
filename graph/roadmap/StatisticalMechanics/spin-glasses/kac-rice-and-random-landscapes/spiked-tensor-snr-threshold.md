# Spiked tensor signal-to-noise threshold

Maximizing the critical-point complexity over the objective value gives an explicit function of the correlation alone, in two pieces across a critical correlation $m_c$. The informative piece is never positive, and it vanishes at exactly one correlation once the signal-to-noise ratio reaches $\lambda_c(p)$.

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

For $\lambda < (p-2)/\sqrt{2p(p-1)}$ the critical correlation exceeds $1$, so $S_\star \equiv S_U$ on the hemisphere.

**Proposition (the threshold).** $S_G(m) \le 0$ for every $m \in [0, 1]$, and $S_G(0) = 0$. For $m \in (0, 1]$, $S_G(m) = 0$ exactly when

$$
m^{2p-4}(1 - m^2) = \frac{1}{2 p \lambda^2}.
$$

Setting

$$
\lambda_c(p) := \sqrt{\frac{1}{2p}\, \frac{(p-1)^{p-1}}{(p-2)^{p-2}}},
$$

if $\lambda < \lambda_c(p)$ then $S_G < 0$ on $(0, 1]$, and if $\lambda \ge \lambda_c(p)$ then $S_G$ has a unique zero in $[m_c, 1]$. Since $m_c > 0$, the uniqueness clause is unaffected by the value at the equator.

## Remarks

The source's claims beyond the statement above. It writes $k$ where this page writes $p$ for the order of the tensor.

Below $\lambda_c$ the source reads the landscape as unchanged by the signal: where $m_c > 1$, it describes the picture as "qualitatively similar to the case $\lambda = 0$".

Discussing Proposition 2.4 (p. 2292), it writes: "The critical point $\lambda_c$ identified in Proposition 2.4 represents a qualitative change in the energy landscape. When $\lambda < \lambda_c$, then $S_G < 0$ and 'good' critical points are exponentially rare. On the other hand, when $\lambda \ge \lambda_c$, then $S_G$ ... has a unique zero. This is the only location in the region $m > m_c$ where critical points are not exponentially rare, and this represents the best correlation with the signal $u$ that is achievable."

Its abstract (p. 2282) states, without proof there, that "(for $\lambda$ larger than a constant) critical points are either very close to the unknown vector $u$ or are confined in a band of width $\Theta(\lambda^{-1/(k-1)})$ around the maximum circle that is orthogonal to $u$. For local maxima, this band shrinks to be of size $\Theta(\lambda^{-1/(k-2)})$." Its introduction (pp. 2285–2286) adds that "[f]or $\lambda$ sufficiently large (in particular, for $\lambda > \lambda_c(k)$ ...), the complexity $S_0(m)$ reveals an interesting structure. It is positive in an interval $m \in (m_1(\lambda, k), m_2(\lambda, k))$, where $m_1(\lambda, k), m_2(\lambda, k) = \Theta(\lambda^{-1/(k-2)})$, and becomes nonpositive outside this interval", and concludes: "In other words, all the local maxima are either very close to the unknown vector $u$ (and to the global maximum) or they are on a narrow spherical annulus orthogonal to $u$."

The discussion of Proposition 2.4 and the first sentence of the abstract concern critical points; the rest concern the local-maximum complexity $S_0$, where the propositions above concern $S_\star$. None of these claims is among the cited propositions: the source gives them informally rather than as theorems, and they are recorded here as the source's words, not asserted.

## Depends on

- [Spiked tensor complexity functions and their large deviation bounds](spiked-tensor-complexity-large-deviations.md): the complexity function $S_\star(m, x)$ whose projection this is

## Proof depends on

- [Spiked tensor complexity functions and their large deviation bounds](spiked-tensor-complexity-large-deviations.md): the closed form of $S_\star$, maximized over $x$ by elementary calculus, with the root analysis of $m^{2p-4}(1 - m^2) = (2p\lambda^2)^{-1}$

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, Proposition 2.3 (p. 2289) and Proposition 2.4 (p. 2292), proved in Appendix B (p. 2326); the remarks quote its abstract (p. 2282) and introduction (pp. 2285–2286), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
