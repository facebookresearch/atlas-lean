# Fundamental discrete adaptive-interpolation sum rule

The discrete Barbier–Macris path has a telescoping free-energy identity whose only extensive remainder is the squared distance between the signal–replica overlap and the trial parameter.

Let $P_0$ have finite fourth moment, let $S_1,\ldots,S_n$ be i.i.d. with law $P_0$, and let $Z_{ij}$ be independent standard Gaussians for $i\le j$. Define

$$
H_n(x;S,Z)
 :=\frac1\Delta\sum_{i\le j}
 \left(\frac{x_i^2x_j^2}{2n}-\frac{x_ix_jS_iS_j}{n}
       -\frac{\sqrt\Delta\,x_ix_jZ_{ij}}{\sqrt n}\right),
$$

$$
f_n:=-\frac1n\mathbb E\log\int
 e^{-H_n(x;S,Z)}\,dP_0^{\otimes n}(x).
$$

For independent $S\sim P_0$ and $\widetilde Z\sim\mathcal N(0,1)$, define

$$
f_{\mathrm{den}}(\Sigma)
 :=-\mathbb E\log\int
 \exp\!\left[-\frac1{\Sigma^2}
 \left(\frac{x^2}{2}-xS-x\widetilde Z\Sigma\right)\right]dP_0(x).
$$

Use the perturbed discrete interpolation with

$$
Q_n:=\frac1n\sum_{i=1}^nX_iS_i,
\qquad
m_{\mathrm{mf}}^{(K)}:=\frac1K\sum_{k=1}^Km_k,
$$

and

$$
V_K(m_1,\ldots,m_K)
 :=\frac1K\sum_{k=1}^Km_k^2
   -\left(\frac1K\sum_{k=1}^Km_k\right)^2.
$$

Set

$$
f_{\mathrm{RS}}(m;\Delta)
 :=\frac{m^2}{4\Delta}
   +f_{\mathrm{den}}\!\left(\sqrt{\frac\Delta m}\right),
$$

with the scalar term understood by continuity at $m=0$.

**Lemma (Barbier–Macris, 2019, Lemma 1 and equations (34)–(36)).** The endpoint free energies satisfy

$$
f_{1,0;0}=f_n,
\qquad
f_{K,1;0}
 =f_{\mathrm{den}}\!\left(\sqrt{\frac{\Delta}{m_{\mathrm{mf}}^{(K)}}}\right),
$$

and the side-channel perturbation obeys

$$
|f_{1,0;\varepsilon}-f_{1,0;0}|
 \le\frac\varepsilon2\mathbb E[S^2],
\qquad
|f_{K,1;\varepsilon}-f_{K,1;0}|
 \le\frac\varepsilon2\mathbb E[S^2].
$$

Moreover,

$$
\begin{aligned}
f_{1,0;\varepsilon}
={}&f_{K,1;\varepsilon}-f_{K,1;0}
  +f_{\mathrm{RS}}(m_{\mathrm{mf}}^{(K)};\Delta)
  +\frac{V_K(m_1,\ldots,m_K)}{4\Delta}\\
 &-\frac1{4\Delta K}\sum_{k=1}^K\int_0^1
   \mathbb E\left\langle(Q_n-m_k)^2\right\rangle_{k,t;\varepsilon}
   \,dt+R_{n,K}.
\end{aligned}
$$

The remainder is uniform in $K$, $\varepsilon\in[0,1]$, and the trial parameters, with

$$
-\frac{\mathbb E[S^4]}{4\Delta n}\le R_{n,K}\le0.
$$

## Depends on

- [Discrete adaptive interpolation for rank-one matrix estimation](discrete-adaptive-interpolation-for-rank-one-matrix-estimation.md): the coherent endpoints, perturbed Gibbs measures, and free energies
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): replaces signal factors by posterior replicas in the derivative

## Proof depends on

- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): Gaussian integration by parts in the interpolation derivative
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): turns the derivative into the squared-overlap remainder

## Idea

Differentiate the free energy in the local interpolation time, use Gaussian integration by parts and Nishimori to obtain the quadratic overlap term, and sum over the coherent endpoints. The perturbation estimate follows by differentiating in the side-channel strength and bounding the posterior second moment.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Lemma 1, equations (25), (28), (33)–(36), §2.7, and Appendix A; numbering and passages checked in [arXiv:1705.02780v6](https://arxiv.org/abs/1705.02780v6), [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
