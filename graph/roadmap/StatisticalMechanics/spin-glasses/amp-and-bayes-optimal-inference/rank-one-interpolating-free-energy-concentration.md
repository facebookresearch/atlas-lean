# Concentration of the interpolating free energy for rank-one estimation

For a bounded prior and bounded trial parameters, the normalized random free energy along the discrete Barbier–Macris interpolation has sub-Gaussian fluctuations, uniformly in the interpolation step, local time, and side-channel strength.

Fix a noise variance $\Delta>0$, a prior $P_0$ supported on $[-M,M]$, a number of steps $K\ge1$, and trial parameters $0\le m_1,\ldots,m_K\le M^2$. For $k\in\{1,\ldots,K\}$, $t\in[0,1]$, and $\varepsilon\in[0,1]$, let $F_{k,t;\varepsilon}(\Theta)$ and $f_{k,t;\varepsilon}:=\mathbb E F_{k,t;\varepsilon}(\Theta)$ be the random and averaged free energies of the perturbed discrete interpolation.

**Proposition (Barbier–Macris, 2019, Proposition 6).** There is a constant $c=c(M,\Delta)>0$ such that, for every choice above and every $u>0$,

$$
\mathbb P\!\left(
 \left|F_{k,t;\varepsilon}(\Theta)-f_{k,t;\varepsilon}\right|>u
\right)
\le 3\exp(-cnu^2).
$$

The constant is independent of $n,K,k,t$, the bounded trial parameters, and $\varepsilon$.

## Depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): the perturbed Hamiltonian, quenched variables, and free energies

## Proof depends on

- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): controls the Gaussian disorder conditional on the planted signal
- [McDiarmid's inequality, upper tail](../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md): controls replacement of one bounded signal coordinate

## Idea

Condition first on the planted signal and apply Gaussian concentration to all Gaussian disorder variables. Then average over the signal and use its product structure and bounded support to control the change caused by replacing one coordinate. Combining the two tails gives an exponent proportional to $nu^2$ uniformly along the interpolation.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Proposition 6 and §7; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
