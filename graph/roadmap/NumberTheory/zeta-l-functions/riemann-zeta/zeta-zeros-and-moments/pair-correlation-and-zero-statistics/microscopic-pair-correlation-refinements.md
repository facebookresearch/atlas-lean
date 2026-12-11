# Extremal bandlimited refinements of pair correlation and small zero gaps

Under the Riemann hypothesis, reproducing-kernel Hilbert-space majorants and minorants of $\mathbf{1}_{[-\beta, \beta]}$ of exponential type $2\pi$ yield optimal bandlimited upper and lower bounds for the pair-correlation counting function $N(T, \beta)$ for every $\beta > 0$.

Assume the Riemann hypothesis. For real $\beta > 0$ and $T \ge 2$, define the normalized pair-correlation counting function

$$
N(T, \beta) := \#\left\{(0 < \gamma \le T,\; 0 < \gamma' \le T) : 0 < \gamma' - \gamma \le \frac{2\pi\beta}{\log T}\right\},
$$

counted with multiplicity, and let $\mathcal{A}$ denote the class of admissible entire functions $R$ of exponential type at most $2\pi$ whose restriction to $\mathbb{R}$ lies in $L^1(\mathbb{R})$ (equivalently, $\operatorname{supp}(\hat{R}) \subseteq [-1, 1]$). Writing $N^*(T) := \sum_{0 < \gamma \le T} m_\gamma \ge N(T)$ (where each zero with multiplicity $m_\gamma$ appears $m_\gamma$ times in the sum, so $\sum_{\text{distinct } \rho} m_\rho^2 = N^*(T)$), for every $R^-, R^+ \in \mathcal{A}$ satisfying $R^-(x) \le \mathbf{1}_{[-\beta, \beta]}(x) \le R^+(x)$ for all $x \in \mathbb{R}$,

$$
\limsup_{T \to \infty} \frac{2 N(T, \beta)}{N(T)} \le \int_{-\infty}^{\infty} R^+(x)\left(1 - \left(\frac{\sin(\pi x)}{\pi x}\right)^2\right) dx
$$

(since $R^+(0) \ge 1$ and $N^*(T) \ge N(T)$), and

$$
\liminf_{T \to \infty} \frac{2 N(T, \beta) + R^-(0) N^*(T)}{N(T)} \ge R^-(0) + \int_{-\infty}^{\infty} R^-(x)\left(1 - \left(\frac{\sin(\pi x)}{\pi x}\right)^2\right) dx.
$$

Carneiro, Chandee, Littmann, and Milinovich (2017, Theorems 1–3) explicitly construct extremal majorants $R_\beta^+ \in \mathcal{A}$ and minorants $R_\beta^- \in \mathcal{A}$ minimizing the $L^1\bigl(\mathbb{R}, \bigl(1 - (\frac{\sin \pi x}{\pi x})^2\bigr) dx\bigr)$-error for every $\beta > 0$, generalizing Gallagher's half-integer bounds ($\beta \in \tfrac{1}{2}\mathbb{N}$).

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](montgomery-pair-correlation-theorem.md)
- [Fourier duality and nonnegativity of the pair-correlation kernel and form factor](../pair-correlation-capstone/pair-correlation-kernel-fourier-duality.md)

## Expansion

Break the proof into: (1) extending Montgomery's pair-correlation formula from $\operatorname{supp}(\hat{R}) \subset (-1, 1)$ to all admissible entire functions $R \in \mathcal{A}$ with $\operatorname{supp}(\hat{R}) \subseteq [-1, 1]$ and removing the weight $w(\gamma' - \gamma) = 4/(4 + (\gamma' - \gamma)^2)$ at an error of $O_\beta((\log T)^{-2})$ (Gallagher 1985; Carneiro–Chandee–Littmann–Milinovich Section 2.1); (2) constructing the de Branges reproducing-kernel Hilbert space $\mathcal{H}(E)$ associated with the weight $1 - (\sin(\pi x)/(\pi x))^2$ via the Fejér–Riesz factorization; (3) solving the Beurling–Selberg extremal majorant/minorant problem for $\mathbf{1}_{[-\beta, \beta]}$ in $\mathcal{A}$ with respect to the weighted $L^1$ norm; and (4) evaluating the resulting sharp bandlimited upper and lower bounds for $N(T, \beta)/N(T)$ and their applications to small zero gaps $\liminf (\gamma_{n+1} - \gamma_n)\frac{\log \gamma_n}{2\pi}$ and simple-zero proportions.

## Sources

- E. Carneiro, V. Chandee, F. Littmann, and M. B. Milinovich, *Hilbert spaces and the pair correlation of zeros of the Riemann zeta-function*, [J. Reine Angew. Math. 725 (2017), 143–182](https://doi.org/10.1515/crelle-2014-0078), Theorems 1–3.
- P. X. Gallagher, *Pair correlation of zeros of the zeta function*, [J. Reine Angew. Math. 362 (1985), 72–86](https://doi.org/10.1515/crll.1985.362.72).
