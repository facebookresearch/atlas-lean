# Paquette–Zeitouni limit law for the circular beta-ensemble maximum

Fix $\beta>0$. Let $e^{i\theta_1},\ldots,e^{i\theta_n}$ have the circular $\beta$-ensemble law, and set

$$
X_n(z)=\prod_{j=1}^{n}(1-e^{i\theta_j}z),\qquad
M_n=\max_{|z|=1}\log|X_n(z)|,\qquad
m_n=\log n-\frac34\log\log n\quad(n\ge3).
$$

At a zero of $X_n$, the log-modulus is $-\infty$. For $\beta=2$ these are the eigenvalues of a Haar unitary matrix $U_n$, and $M_n$ is the maximum of $\log|\det(I-e^{-i\theta}U_n)|$ on the circle.

The sequence $M_n-\sqrt{2/\beta}\,m_n$ converges in distribution to a nondegenerate real random variable $R_\beta$. There is a deterministic constant $C_\beta\in\mathbb R$ such that

$$
R_\beta\ \stackrel{\mathrm{law}}{=}\ C_\beta+G_\beta+\frac{1}{\sqrt{2\beta}}\log\mathcal B_\infty(\beta).
$$

Here $\mathcal B_\infty(\beta)$ is the almost surely positive, finite total mass of the real-part OPUC derivative measure $\mathcal D_\infty$; $G_\beta$ is independent of that mass and is Gumbel with location zero and scale $1/\sqrt{2\beta}$. In the distribution-function form, for every $x\in\mathbb R$,

$$
\mathbb P(R_\beta\le x)
=\mathbb E\!\left[\exp\!\left(-e^{\sqrt{2\beta}C_\beta}\mathcal B_\infty(\beta)e^{-\sqrt{2\beta}x}\right)\right].
$$

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Dyadic convergence of the circular beta-ensemble derivative measure](cbe-derivative-measure-dyadic-convergence.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
- [Gumbel CDF](../../../distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

- [Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial](cue-and-cbe-characteristic-polynomial-maximum-tightness.md)
- [Sequential decorated Poisson approximation of circular beta-ensemble local maxima](cbe-local-maxima-decorated-poisson-approximation.md)
- [Shift regularity of the circular beta-ensemble decoration kernel](cbe-decoration-kernel/cbe-decoration-kernel-shift-regularity.md)
- [Poisson point process with finite intensity](../../../point-processes/poisson-point-processes/poisson-point-process.md)

## Expansion

State and link the almost-sure positivity of the real-part derivative mass, recorded in Remark 1.7, p. 5. The cited positivity argument uses the tightness and distributional limit of the centered reversed-OPUC maximum (Theorems 1.3 and 1.4, p. 4) and the dyadic derivative-measure limit (Theorem 1.6, p. 5). The auxiliary OPUC limit in that argument is distinct from the characteristic-polynomial limit stated here.

## Remarks

See the [Fyodorov–Hiary–Keating maximum conjecture](fyodorov-hiary-keating-maximum-conjecture.md) for the proposed identification of the limit in the unitary case and the [Wigner maximum theorem](gue-and-wigner-characteristic-polynomial-maximum.md) for the Hermitian setting.

The source's claims beyond the statement above. Paquette and Zeitouni, Remark 1.2, p. 3: “It is possible (and even anticipated, especially in light of [CN19]) but not proved that the distribution of $\mathcal B_\infty$ is also Gumbel. If true (even if only for $\beta = 2$), Theorem 1.1 would then yield a proof of the random matrix side of the Fyodorov-Hiary-Keating conjecture [FHK12b].”

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, 1–126, [DOI](https://doi.org/10.1017/fms.2024.129). Section 1, equations (1.1)–(1.4), pp. 2–3, state the ensemble, centering, convergence and Gumbel form (Theorem 1.1); p. 3, Remark 1.2, discusses the further identification. Theorem 1.6 and Remark 1.7, p. 5, identify the mass and its positivity. The proof in §1.3, pp. 8–11, gives the distribution function, the use of tightness, and the reduction from the decorated process and the kernel estimate.
