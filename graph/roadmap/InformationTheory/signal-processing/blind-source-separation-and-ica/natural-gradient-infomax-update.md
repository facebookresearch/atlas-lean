# Natural-gradient Infomax update and equivariance

Right-multiplying the Euclidean gradient of the Infomax log-likelihood by $W^{\mathsf{T}} W$ yields Amari's natural (relative) gradient update, which eliminates matrix inversion and produces trajectories in source space that are equivariant under invertible mixing changes.

**Theorem (Amari–Cichocki–Yang 1996; Cardoso–Laheld 1996).** Under the setting of Infomax maximum-likelihood ICA with smooth strictly positive postulated source densities $p_i : \mathbb{R} \to (0, \infty)$, define the componentwise score function $\psi_i(y_i) = -p_i'(y_i) / p_i(y_i)$ and vector $\psi(y) = (\psi_1(y_1), \dots, \psi_d(y_d))^{\mathsf{T}}$. For $W \in \mathrm{GL}(d, \mathbb{R})$ and $Y = W X$, assume differentiation under the expectation is justified for $\mathcal{L}(W) = \log|\det W| + \sum_{i=1}^d \mathbb{E}[\log p_i(Y_i)]$. Then:

1. **Natural gradient identity:** The Euclidean gradient is $\nabla_W \mathcal{L}(W) = W^{-\mathsf{T}} - \mathbb{E}[\psi(Y) X^{\mathsf{T}}]$, and right-multiplying by the positive-definite metric factor $W^{\mathsf{T}} W$ yields the natural (relative) gradient

$$
\widetilde{\nabla}_W \mathcal{L}(W) = \bigl(\nabla_W \mathcal{L}(W)\bigr) W^{\mathsf{T}} W = \Bigl(I_d - \mathbb{E}\bigl[\psi(Y) Y^{\mathsf{T}}\bigr]\Bigr) W.
$$

2. **Equivariance:** For any step size $\eta > 0$, the natural-gradient update $W_{k+1} = W_k + \eta\bigl(I_d - \mathbb{E}[\psi(W_k X)(W_k X)^{\mathsf{T}}]\bigr) W_k$ induces on the combined system matrix $C_k = W_k A$ the closed recursion

$$
C_{k+1} = \Bigl(I_d + \eta\bigl(I_d - \mathbb{E}[\psi(C_k S)(C_k S)^{\mathsf{T}}]\bigr)\Bigr) C_k,
$$

which depends on the initialization and mixing matrix solely through $C_0 = W_0 A$, and is therefore invariant under invertible changes $A \mapsto M A$ with matched $W_0 \mapsto W_0 M^{-1}$.

**Proof sketch.** Using $\nabla_W \log|\det W| = W^{-\mathsf{T}}$ and $\nabla_W \log p_i((W x)_i) = -\psi_i((W x)_i) e_i x^{\mathsf{T}}$ yields $\nabla_W \mathcal{L}(W) = W^{-\mathsf{T}} - \mathbb{E}[\psi(Y) X^{\mathsf{T}}]$. Right-multiplying by $W^{\mathsf{T}} W$ simplifies $W^{-\mathsf{T}} W^{\mathsf{T}} W = W$ and $X^{\mathsf{T}} W^{\mathsf{T}} W = Y^{\mathsf{T}} W$. Right-multiplying the discrete update by $A$ and substituting $W_k X = C_k S$ yields part 2.

## Depends on

- [Equivalence of Bell–Sejnowski Infomax, independent component analysis, and redundancy reduction](../../../Biology/mathematical-neuroscience/neural-coding-information-and-decisions/neural-coding/efficient-coding-and-redundancy-reduction/infomax-ica-and-sparse-coding-redundancy-frontier.md)

## Proof depends on

- [Equivalence of Bell–Sejnowski Infomax, independent component analysis, and redundancy reduction](../../../Biology/mathematical-neuroscience/neural-coding-information-and-decisions/neural-coding/efficient-coding-and-redundancy-reduction/infomax-ica-and-sparse-coding-redundancy-frontier.md)

## Sources

- S.-I. Amari, A. Cichocki and H. H. Yang, "A new learning algorithm for blind signal separation", *Advances in Neural Information Processing Systems* 8 (1996), 757–763.
- J.-F. Cardoso and B. H. Laheld, "Equivariant adaptive source separation", *IEEE Transactions on Signal Processing* 44(12) (1996), 3017–3030, [doi:10.1109/78.553476](https://doi.org/10.1109/78.553476).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 9.3, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
