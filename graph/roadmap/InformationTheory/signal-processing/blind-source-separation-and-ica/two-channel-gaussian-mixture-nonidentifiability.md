# Hypothesis-removal counterexample: linear mixtures of Gaussian sources are unidentifiable by ICA

When both independent sources in a two-channel linear mixture are standard Gaussian, every orthogonal rotation $Q \in O(2)$ leaves the whitened law $\mathcal{N}(0, I_2)$ invariant and renders the kurtosis objective identically zero, proving non-Gaussianity is necessary for ICA identifiability.

**Theorem (Gaussian non-identifiability counterexample).** Let $A \in \mathrm{GL}(2, \mathbb{R})$ be any invertible $2 \times 2$ mixing matrix and let $S = (S_1, S_2)^{\mathsf{T}}$ have independent standard normal coordinates $S_1, S_2 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, so $S \sim \mathcal{N}(0, I_2)$ and $X = A S$. Let $V = (A A^{\mathsf{T}})^{-1/2}$ be the symmetric whitening matrix and $Z = V X = Q S$ ($Q = V A \in O(2)$) be the whitened observation vector. Then:

1. **Orthogonal invariance of the whitened law:** For every orthogonal matrix $Q \in O(2)$, the characteristic function of $Q S$ satisfies

$$
\varphi_{Q S}(t) = \mathbb{E}\bigl[e^{i\,t^{\mathsf{T}} Q S}\bigr] = \varphi_S(Q^{\mathsf{T}} t) = \exp\!\left(-\frac{1}{2}\|Q^{\mathsf{T}} t\|_2^2\right) = \exp\!\left(-\frac{1}{2}\|t\|_2^2\right) = \varphi_S(t)
$$

for all $t \in \mathbb{R}^2$, and therefore $Q S \sim \mathcal{N}(0, I_2)$ has the identical distribution for every $Q \in O(2)$.

2. **Identical vanishing of the kurtosis contrast:** For every unit vector $w \in S^1$, $w^{\mathsf{T}} Z \sim \mathcal{N}(0, 1)$, so $J(w) = |\mathbb{E}[(w^{\mathsf{T}} Z)^4] - 3| = 0$ identically on $S^1$.

3. **Unidentifiability of $A$:** For every orthogonal matrix $R \in O(2)$ that is not a signed permutation matrix, the distinct mixing matrix $A' = A R$ is not ICA-equivalent to $A$, yet $A' S$ and $A S$ have the exact same observation distribution $\mathcal{N}(0, A A^{\mathsf{T}})$. Hence no statistical functional of the distribution of $X$ can identify $A$ up to permutation and scaling.

**Proof sketch.** Part 1 follows from the characteristic function of independent standard Gaussians, orthogonal preservation of Euclidean norm $\|Q^{\mathsf{T}} t\|_2 = \|t\|_2$, and uniqueness of characteristic functions on $\mathbb{R}^2$. Part 2 follows immediately from $\kappa_4(S_1) = \kappa_4(S_2) = 0$ and quartic additivity of $\kappa_4$. For part 3, $A' S = A (R S) \stackrel{d}{=} A S$ by part 1, while $A^{-1} A' = R$ is not a signed permutation matrix and thus cannot equal $P \Lambda$ with unit-variance sources.

## Depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Fourth-order cumulant and excess kurtosis](fourth-order-cumulant-and-excess-kurtosis.md)

## Proof depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Fourth-order cumulant and excess kurtosis](fourth-order-cumulant-and-excess-kurtosis.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 1.5, Relation (1.2) and following remark, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 7.5, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
