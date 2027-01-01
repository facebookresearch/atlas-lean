# Comon's identifiability theorem for linear ICA

Under the instantaneous linear mixing model $X = A S$, if at most one source component is Gaussian and every component is non-degenerate, any invertible demixing matrix $B$ producing mutually independent outputs recovers $A^{-1}$ uniquely up to row permutation and nonzero scaling.

**Theorem (Comon 1994).** Let $d \ge 2$ and let $X = A S$ follow the instantaneous linear mixing model with $A \in \mathrm{GL}(d, \mathbb{R})$ and mutually independent zero-mean unit-variance sources $S_1, \dots, S_d$ such that **at most one** component $S_j$ has a Gaussian distribution. Suppose $B \in \mathrm{GL}(d, \mathbb{R})$ is an invertible matrix such that the components of $Y = B X = (B A) S$ are mutually independent. Then:

$$
B A = P \Lambda
$$

for a $d \times d$ permutation matrix $P$ and an invertible diagonal matrix $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$ ($\lambda_j \ne 0$). In particular, $B^{-1} = A \Lambda^{-1} P^{\mathsf{T}}$ is ICA-equivalent to $A$, and if additionally $\operatorname{Cov}(Y) = I_d$, then $\lambda_j \in \{-1, 1\}$ for every $j$.

**Proof sketch.** Set $C = B A \in \mathrm{GL}(d, \mathbb{R})$, so $Y_i = \sum_{j=1}^d C_{ij} S_j$. For any two distinct indices $i \ne k$, $Y_i$ and $Y_k$ are independent; by the Darmois–Skitovich theorem, every $j$ with $C_{ij} C_{kj} \ne 0$ must correspond to a Gaussian source $S_j$. Because at most one source is Gaussian, every non-Gaussian column $j$ of $C$ has at most one nonzero entry; since $C$ is invertible, no column is zero and no two single-entry columns can share the same row (otherwise those two columns would be linearly dependent), so the non-Gaussian columns each have exactly one nonzero entry occupying distinct rows. If no source is Gaussian, all $d$ columns occupy distinct rows and $C = P \Lambda$ immediately. If one Gaussian source $S_{j_0}$ exists, the remaining row $i_0$ cannot be zero (as $C$ is invertible), so $C_{i_0 j_0} \ne 0$; moreover, for any other row $i \ne i_0$ with unique non-Gaussian column $j(i)$, $\operatorname{Cov}(Y_i, Y_{i_0}) = C_{i j_0} C_{i_0 j_0} = 0$ (by independence of $Y_i$ and $Y_{i_0}$), forcing $C_{i j_0} = 0$. Hence every column and every row of $C$ has exactly one nonzero entry, giving $C = P \Lambda$.

## Depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)

## Proof depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Darmois–Skitovich theorem for independent linear forms](../../../Probability/causal-inference/heavy-tailed-and-max-linear-causal-discovery/darmois-skitovich-theorem.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Theorem 10, Theorem 11, Corollary 12, and Corollary 13, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- J. Eriksson and V. Koivunen, "Identifiability, separability, and uniqueness of linear ICA models", *IEEE Signal Processing Letters* 11(7) (2004), 601–604, Theorem 1, [doi:10.1109/LSP.2004.830118](https://doi.org/10.1109/LSP.2004.830118).
