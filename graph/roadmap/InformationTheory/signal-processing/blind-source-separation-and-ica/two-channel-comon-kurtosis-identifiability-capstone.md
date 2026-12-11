# Two-channel kurtosis contrast: its maximizers are the signed mixing columns

On a two-channel instantaneous mixture $X = A S$ of independent zero-mean unit-variance non-Gaussian sources with nonzero excess kurtosis, whitening yields $Z = Q S$ whose kurtosis objective $|\mathbb{E}[(w^{\mathsf{T}} Z)^4] - 3|$ attains its strict local maxima solely at $\pm q_1, \pm q_2$, recovering $A$ up to signed column permutation.

**Theorem (Two-channel kurtosis contrast).** Let $A \in \mathrm{GL}(2, \mathbb{R})$ be an invertible $2 \times 2$ mixing matrix and let $S = (S_1, S_2)^{\mathsf{T}}$ have independent zero-mean unit-variance coordinates with finite fourth moments and nonzero excess kurtoses $\kappa_1 = \kappa_4(S_1) \ne 0$, $\kappa_2 = \kappa_4(S_2) \ne 0$. Let $V = \Sigma_X^{-1/2}$ be the symmetric whitening matrix for $\Sigma_X = A A^{\mathsf{T}}$, so $Z = V X = Q S$ with orthogonal $Q = [q_1, q_2] = V A \in O(2)$, and set

$$
J(w) = \bigl|\mathbb{E}\bigl[(w^{\mathsf{T}} Z)^4\bigr] - 3\bigr|, \qquad \|w\|_2 = 1.
$$

1. **Exact trigonometric formula:** Parameterizing $u = Q^{\mathsf{T}} w = (\cos\theta, \sin\theta)^{\mathsf{T}}$ yields

$$
J(w) = \bigl|\kappa_1 \cos^4\theta + \kappa_2 \sin^4\theta\bigr|.
$$

2. **Strict maxima and recovery:** The strict local maximizers of $J$ on the unit circle $\|w\|_2 = 1$ are **precisely** the four signed columns $\{\pm q_1, \pm q_2\}$, with values $J(\pm q_1) = |\kappa_1|$ and $J(\pm q_2) = |\kappa_2|$, uniquely determining $Q$ and hence $A = \Sigma_X^{1/2} Q$ up to column permutation and sign.

**Proof sketch.** Setting $g(\theta) = \kappa_1\cos^4\theta + \kappa_2\sin^4\theta$ gives $g'(\theta) = -4\cos\theta\sin\theta(\kappa_1\cos^2\theta - \kappa_2\sin^2\theta)$ with $g''(0) = -4\kappa_1$ and $g''(\pi/2) = -4\kappa_2$. Thus $\theta \in \{0, \pi\}$ and $\theta \in \{\pi/2, 3\pi/2\}$ are always strict local maximizers of $|g|$. Interior critical points of $g$ exist only when $\kappa_1\kappa_2 > 0$, at $\tan^2\theta^* = \kappa_1 / \kappa_2$, where $|g(\theta^*)| = |\kappa_1\kappa_2|/(|\kappa_1| + |\kappa_2|) < \min(|\kappa_1|, |\kappa_2|)$ is a strict local minimum; when $\kappa_1\kappa_2 < 0$, the only other non-smooth critical points of $|g|$ are its zeros, which are global minima.

## Depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)

## Proof depends on

- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)
- [Additivity and quartic homogeneity of the fourth-order cumulant](kurtosis-additivity-and-homogeneity.md)
- [Spherical local maxima of the absolute kurtosis contrast](kurtosis-contrast-local-extrema-theorem.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Sections 2 and 3.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, "Fast and robust fixed-point algorithms for independent component analysis", *IEEE Transactions on Neural Networks* 10(3) (1999), 626–634, Theorem 1 (with $G(u) = u^4$), [doi:10.1109/72.761722](https://doi.org/10.1109/72.761722).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Sections 7.4 and 8.2, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
