# Ishwaran-James truncation bound for stick-breaking priors

Truncating the stick-breaking representation of a Dirichlet process with concentration alpha at N atoms changes the marginal density of n observations from a mixture model by at most 4n(alpha/(1+alpha))^(N-1) in L1 distance, which is twice the total-variation distance.

**Theorem (Ishwaran–James).** Let $V_1,V_2,\dots$ be i.i.d. $\mathrm{Beta}(1,\alpha)$ with $\alpha>0$, let $Z_1,Z_2,\dots$ be i.i.d. from $G_0$ and independent of $(V_k)$, set $W_k=V_k\prod_{j<k}(1-V_j)$, so that $P=\sum_{k\ge1}W_k\delta_{Z_k}$ is $\mathrm{DP}(\alpha G_0)$. For $N\ge2$ let $P_N$ be obtained by replacing $V_N$ by $1$, so $P_N=\sum_{k\le N}W_k^{(N)}\delta_{Z_k}$ with $W_k^{(N)}=W_k$ for $k<N$. For a measurable kernel density $k(x\mid z)$ let $m_n$ and $m_{n,N}$ be the marginal densities of $X_1,\dots,X_n$ under $X_i\mid P\overset{iid}{\sim}\int k(\cdot\mid z)P(dz)$ and the same with $P_N$. Then

$$
\int|m_{n,N}-m_n|\le4\Bigl[1-E\Bigl(\sum_{k=1}^{N-1}W_k\Bigr)^n\Bigr]\le4n\Bigl(\frac{\alpha}{1+\alpha}\Bigr)^{N-1}.
$$

The left side is the $L^1$ distance between densities, twice the total-variation distance. The second inequality uses $1-(1-R)^n\le nR$ with $R=\prod_{j<N}(1-V_j)$ and $E R=(\alpha/(1+\alpha))^{N-1}$, so the bound decays geometrically in $N$ with ratio $\alpha/(1+\alpha)$.

## Expansion

Couple $P$ and $P_N$ through the same breaks and atoms and represent the observations through latent labels $K_i$ with $\Pr(K_i=k\mid (V_j,Z_j)_{j\ge1})=W_k$. Show that the joint laws of labels and observations coincide on the event that all labels are below $N$, and bound the $L^1$ distance between the two marginal laws of the data by twice the probability of the complement under each model, which equals $2[1-E(\sum_{k<N}W_k)^n]$. Compute $E\prod_{j<N}(1-V_j)=(\alpha/(1+\alpha))^{N-1}$ and use $1-(1-R)^n\le nR$.

## Depends on

- [Stick-breaking process](../dirichlet-process/stick-breaking-process.md)
- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Proof depends on

- [Stick-breaking process](../dirichlet-process/stick-breaking-process.md)
- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Sources

- H. Ishwaran and L. F. James, *Gibbs sampling methods for stick-breaking priors*, Journal of the American Statistical Association 96(453) (2001), 161–173, Section 3, <https://doi.org/10.1198/016214501750332758>.
