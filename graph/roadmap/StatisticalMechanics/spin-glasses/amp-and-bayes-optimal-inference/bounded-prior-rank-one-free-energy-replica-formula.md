# Replica-symmetric free-energy formula for bounded rank-one priors

For symmetric rank-one matrix estimation with a bounded prior, discrete adaptive interpolation gives the exact limit of the normalized free energy as the minimum of the replica-symmetric scalar potential.

Let $P_0$ be supported on a bounded subset of $\mathbb R$, let $S_1,\ldots,S_n$ be i.i.d. with law $P_0$, fix $\Delta>0$, and observe

$$
W_{ij}=\frac{S_iS_j}{\sqrt n}+\sqrt\Delta\,Z_{ij},
\qquad 1\le i\le j\le n,
$$

with independent standard Gaussian $Z_{ij}$. Define

$$
H_n(x;S,Z)
 :=\frac1\Delta\sum_{i\le j}
 \left(\frac{x_i^2x_j^2}{2n}-\frac{x_ix_jS_iS_j}{n}
       -\frac{\sqrt\Delta\,x_ix_jZ_{ij}}{\sqrt n}\right),
$$

$$
Z_n(S,Z):=\int e^{-H_n(x;S,Z)}\,dP_0^{\otimes n}(x),
\qquad
f_n:=-\frac1n\mathbb E\log Z_n(S,Z).
$$

For $\Sigma>0$, let the scalar Gaussian-denoising free energy be

$$
f_{\mathrm{den}}(\Sigma)
 :=-\mathbb E_{S,\widetilde Z}\log\int
 \exp\!\left[-\frac1{\Sigma^2}
 \left(\frac{x^2}{2}-xS-x\widetilde Z\Sigma\right)\right]dP_0(x),
$$

where $S\sim P_0$ and $\widetilde Z\sim\mathcal N(0,1)$ are independent. For $m>0$, set

$$
f_{\mathrm{RS}}(m;\Delta)
 :=\frac{m^2}{4\Delta}
   +f_{\mathrm{den}}\!\left(\sqrt{\frac\Delta m}\right),
$$

and define $f_{\mathrm{RS}}(0;\Delta)$ by the $m\downarrow0$ limit, which is $0$.

**Theorem (Barbier–Macris, 2019, Theorem 1).** The thermodynamic free-energy limit exists and satisfies

$$
\lim_{n\to\infty}f_n=\min_{m\ge0}f_{\mathrm{RS}}(m;\Delta).
$$

## Depends on

- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): the rank-one Gaussian observation model
- [Fundamental discrete adaptive-interpolation sum rule](fundamental-discrete-adaptive-interpolation-sum-rule.md): the exact endpoint and overlap-remainder identity
- [Averaged overlap concentration along adaptive interpolation](adaptive-interpolation-overlap-concentration.md): vanishing averaged overlap variance under the side-channel perturbation
- [Weak local-time dependence of the adaptive overlap](weak-local-time-dependence-of-the-adaptive-overlap.md): replacement of the overlap mean by its step-starting value
- [Adaptive trial parameters match the step-starting overlaps](adaptive-interpolation-trial-parameter-selection.md): adaptive path for the matching lower bound

## Proof depends on

- [Fundamental discrete adaptive-interpolation sum rule](fundamental-discrete-adaptive-interpolation-sum-rule.md): a constant path gives the replica-symmetric upper bound and controls removal of the side channel
- [Averaged overlap concentration along adaptive interpolation](adaptive-interpolation-overlap-concentration.md): controls the fluctuation remainder in the lower bound
- [Weak local-time dependence of the adaptive overlap](weak-local-time-dependence-of-the-adaptive-overlap.md): reduces the averaged mean-overlap remainder to $t=0$
- [Adaptive trial parameters match the step-starting overlaps](adaptive-interpolation-trial-parameter-selection.md): cancels that step-starting mean-overlap remainder

## Idea

A constant trial path at a minimizer of $f_{\mathrm{RS}}$ and nonnegativity of the squared remainder give the upper bound. For the lower bound, average over a vanishing side-channel interval, take $K_n$ much larger than $n$, use weak local-time dependence and overlap concentration, choose the adaptive parameters from the step-starting posterior overlaps, and finally remove the perturbation with the endpoint estimate.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, equations (1), (5)–(11), Theorem 1, Propositions 1–2, and §§2.5–2.7; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
