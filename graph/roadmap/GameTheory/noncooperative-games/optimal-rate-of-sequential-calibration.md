# Optimal rate of sequential calibration

Determine the minimax rate of cumulative calibration error in the forecaster-versus-adversary game. This connects prediction, learning, and equilibrium concepts.

## What would settle it

Fix the forecast grid/randomization and the adversary's information, especially whether the realized forecast is observed. Prove matching upper and lower bounds for expected L1 calibration error after T rounds. Do not assume a pure power law exists before proving it.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Dagan, Daskalakis, Fishelson and Golowich give a forecaster with calibration error O(T^{2/3−ε}) for some ε > 0 and a lower bound Ω(T^{0.54389}); Dai and Fishelson (preprint) make the improvement explicit. The two exponents remain apart in these works.

This page records the cited research question and asserts no theorem or present-status certification.

## Expansion

- Define $\mathrm{opt}(n,s)$ as the value of the $s$-round sign-preservation game with reuse on $n$ cells: in each round Player-P may stop or point at an empty cell $j$; Player-L may then remove any $-$ signs left of $j$ and any $+$ signs right of $j$, and places $+$ or $-$ in cell $j$; Player-P maximizes and Player-L minimizes the expected number of signs left at the end (Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor, 2026, arXiv:2406.13668v4, §2.2).
- Prove that if $\mathrm{opt}(n,n)=O(n^{1-\varepsilon})$ for some $\varepsilon>0$, then in the simultaneous binary game with a randomized forecaster, a horizon-dependent forecast grid and an adversary using only past moves, some forecaster guarantees expected cumulative $L^1$ calibration error $O(T^{2/3-\varepsilon/18})$ (Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor, 2026, arXiv:2406.13668v4, Theorem 1.2).
- Prove that if $\mathrm{opt}(n,n^\alpha)=\Omega(n^\beta)$ for constants $\alpha,\beta>0$, then in the same simultaneous binary game some adversary forces expected cumulative $L^1$ calibration error $\tilde\Omega(T^{(\beta+1)/(\alpha+2)})$ (Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor, 2026, arXiv:2406.13668v4, Theorem 1.2).
- Prove that $\mathrm{opt}(n,n)=O(n^{1-\varepsilon})$ for some $\varepsilon>0$ (Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor, 2026, arXiv:2406.13668v4, Theorem 1.3).
- Prove that in the same simultaneous binary game some oblivious adversary forces every forecaster to incur expected cumulative $L^1$ calibration error $\Omega(T^{0.54389})$ (Dagan, Daskalakis, Fishelson, Golowich, Kleinberg and Okoroafor, 2026, arXiv:2406.13668v4, Theorem 1.4).

## Sources

- Yuval Dagan et al., *Breaking the T^(2/3) Barrier for Sequential Calibration*, arXiv:2406.13668v4 (2026), abstract and §1. <https://arxiv.org/abs/2406.13668v4>
- Eric Dai and Maxwell Fishelson, *Explicit Asymptotic Bounds for Sequential Calibration Beyond T^(2/3)*, arXiv:2610.07623v2 (2026), abstract. <https://arxiv.org/abs/2610.07623v2>
- Y. Dagan, C. Daskalakis, M. Fishelson, N. Golowich, R. Kleinberg and P. Okoroafor, *Breaking the T^(2/3) Barrier for Sequential Calibration*, arXiv:2406.13668v4 (2026), §1 Theorems 1.2–1.4 and §2.2. <https://arxiv.org/abs/2406.13668v4>
