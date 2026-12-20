# Paquette–Zeitouni convergence in law of the CUE and CbetaE maximum

Fix $\beta>0$. For each integer $n\geq 3$, let $(e^{i\omega_1},\ldots,e^{i\omega_n})$ have the circular $\beta$-ensemble law: the density of the angles on $[0,2\pi)^n$ is proportional to $\prod_{1\leq j<\ell\leq n}|e^{i\omega_j}-e^{i\omega_\ell}|^\beta$. At $\beta=2$ these are the eigenvalues of an $n\times n$ Haar unitary matrix. Set $X_n(z)=\prod_{j=1}^n(1-ze^{i\omega_j})$ for $z\in\mathbb C$, and let

$$
M_n=\max_{|z|=1}\log|X_n(z)|,\qquad m_n=\log n-\tfrac34\log\log n.
$$

Use $\log 0=-\infty$ at zeros of $X_n$. The maximum is finite since $X_n$ is a nonzero polynomial. Let $\mathscr B_\infty(\beta)$ be the total mass of the dyadic weak limit of the real OPUC derivative measures, with the normalization in the linked convergence theorem. This mass is almost surely finite and strictly positive. There is a deterministic $C_\beta\in\mathbb R$ such that

$$
M_n-\sqrt{2/\beta}\,m_n\xrightarrow{\mathrm{law}} C_\beta+G_\beta+\frac{\log\mathscr B_\infty(\beta)}{\sqrt{2\beta}},
$$

where $G_\beta$ is independent of $\mathscr B_\infty(\beta)$ and has distribution function $\mathbb P(G_\beta\leq x)=\exp(-e^{-\sqrt{2\beta}x})$ for $x\in\mathbb R$. In particular, the limit has distribution function

$$
x\longmapsto\mathbb E\!\left[\exp\!\left(-\mathscr B_\infty(\beta)e^{-\sqrt{2\beta}(x-C_\beta)}\right)\right].
$$

No joint coupling of the ensembles across different sizes is required. The theorem does not identify the law of the logarithmic shift itself.

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Dyadic convergence of the real OPUC derivative measures](opuc-real-derivative-measure-convergence.md)

## Proof depends on

- [Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial](cue-and-cbe-characteristic-polynomial-maximum-tightness.md)
- [Phase reconstruction of the circular characteristic-polynomial maximum](opuc-phase-reconstruction-of-circular-maximum.md)
- [Sequential Poisson comparison for marked OPUC maxima](opuc-marked-maxima-poisson-comparison.md)

## Proof outline

Work in the OPUC coupling at degree $n$ for the characteristic polynomial of size $n+1$; $m_{n+1}-m_n$ tends to zero. Tightness and the phase reconstruction bound allow the proof to compare clipped maxima using compact height windows. Conditional on the derivative measure, the probability of no Poisson point exceeding a phase-corrected threshold is the exponential of minus its exceedance intensity. Comparing the wider and narrower deficit windows gives the factor $e^{-\sqrt{2\beta}x}$ at threshold $x$. The proof uses tightness to obtain a deterministic intensity factor $A_\beta\in(0,\infty)$, giving $C_\beta=\log A_\beta/\sqrt{2\beta}$. Positivity of the derivative mass uses the extremal estimates and tightness, not dyadic convergence alone.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the C$\beta$E ensemble*, Forum of Mathematics, Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129), (1.1)–(1.4), Theorem 1.1, Remarks 1.2 and 1.7, and the proof of Theorem 1.1 in §1.3.
