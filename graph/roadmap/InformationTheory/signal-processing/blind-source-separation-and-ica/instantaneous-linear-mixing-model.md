# Instantaneous linear mixing model and ICA equivalence

An instantaneous noiseless linear mixing model expresses a $d$-dimensional observation vector $X = A S$ as an invertible linear transformation of $d$ mutually independent zero-mean unit-variance latent sources, defining blind source separation up to permutation and scaling.

**Definition.** Let $d \ge 2$ be an integer, let $(\Omega, \mathcal{F}, \mathbb{P})$ be a probability space, and let $S = (S_1, \dots, S_d)^{\mathsf{T}} : \Omega \to \mathbb{R}^d$ be a random vector whose coordinates satisfy:

1. $S_1, \dots, S_d$ are mutually independent real-valued random variables;
2. each coordinate is square-integrable with $\mathbb{E}[S_j] = 0$ and $\operatorname{Var}(S_j) = 1$, so $\operatorname{Cov}(S) = I_d$.

Given an invertible mixing matrix $A \in \mathrm{GL}(d, \mathbb{R})$, the **instantaneous linear mixing model** defines the observed vector

$$
X = A S,
$$

with true demixing matrix $W = A^{-1} \in \mathrm{GL}(d, \mathbb{R})$. Two invertible mixing matrices $A, B \in \mathrm{GL}(d, \mathbb{R})$ are **ICA-equivalent** if $B = A P \Lambda$ for some $d \times d$ permutation matrix $P$ and invertible diagonal matrix $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$ ($\lambda_j \ne 0$). If also $X = B S'$ with $S'$ satisfying conditions (1)–(2) (unit-variance normalization $\operatorname{Cov}(S') = I_d$), then the diagonal factors satisfy $|\lambda_j| = 1$, so recovery up to permutation and scaling specializes to recovery up to a signed permutation matrix $P D$ with $D = \operatorname{diag}(\pm 1, \dots, \pm 1)$.

The permutation and scaling ambiguities are intrinsic: for every permutation matrix $P$ and invertible diagonal $\Lambda$, writing $X = (A P \Lambda)(\Lambda^{-1} P^{\mathsf{T}} S)$ preserves mutual independence of the rescaled, permuted sources.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 1, Equation (1.1a), and Section 1.5, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Sections 7.1–7.2, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
