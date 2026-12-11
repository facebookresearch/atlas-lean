# Adaptive measurement attains the quantum Cramér–Rao bound asymptotically

For a regular full-rank model, an adaptive single-copy scheme that first localizes $\theta$ and then measures the SLD at the estimate is asymptotically normal with variance $1/F_Q(\rho_{\theta_0})$.

Let $\theta \mapsto \rho_\theta$ be a $C^2$ identifiable family of full-rank density operators on a positive finite-dimensional Hilbert space, over an open interval $I$, with continuous SLD $L_\theta$ and $F_Q(\rho_\theta) > 0$, and let $\theta_0 \in I$ be the true value.

**Theorem.** (Barndorff-Nielsen–Gill 2000; Fujiwara 2006) An adaptive two-stage or sequential single-copy measurement protocol (measuring a preliminary fraction of copies to localize $\tilde{\theta}$ and then measuring $L_{\tilde{\theta}}$ on the remaining copies) produces a strongly consistent, asymptotically normal estimator $\hat{\theta}_M$ satisfying $\sqrt{M}(\hat{\theta}_M - \theta_0) \xrightarrow{d} \mathcal{N}\bigl(0, 1/F_Q(\rho_{\theta_0})\bigr)$.

## Proof sketch

Asymptotic normality follows from strong consistency of the preliminary estimator $\tilde{\theta}_M \to \theta_0$ and continuity of the Fisher information along the eigenbasis of $L_{\tilde{\theta}_M}$ (Fujiwara 2006).

## Depends on

- [Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis](attainability-of-single-parameter-quantum-cramer-rao-bound.md)
- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)

## Proof depends on

- [Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis](attainability-of-single-parameter-quantum-cramer-rao-bound.md)
- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)

## Sources

- O. E. Barndorff-Nielsen and R. D. Gill, *Fisher information in quantum statistics*, J. Phys. A: Math. Gen. 33 (2000), 4481–4490, Section 4. <https://doi.org/10.1088/0305-4470/33/24/306>
- A. Fujiwara, *Strong consistency and asymptotic efficiency for adaptive quantum estimation problems*, J. Phys. A: Math. Gen. 39 (2006), 12489–12504, Theorem 2. <https://doi.org/10.1088/0305-4470/39/40/014>
