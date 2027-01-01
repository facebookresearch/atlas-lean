# Gaussian equilibrium fluctuation–force identity

**Lemma (Onsager, §2, Eqs. (2.8a)–(2.8b), quadratic specialization).** Let $\alpha\in\mathbb{R}^m$ be the vector of equilibrium deviations, let $g$ be a real symmetric positive-definite $m\times m$ matrix, and let $k_B>0$ be Boltzmann's constant. Set $\Delta S(\alpha)=-\tfrac12\alpha^\mathsf{T}g\alpha$. Suppose $\alpha$ has density $p(\alpha)=Z^{-1}\exp(\Delta S(\alpha)/k_B)$, where $Z$ normalizes the density. For the conjugate entropy forces $X_j(\alpha)=\partial\Delta S/\partial\alpha_j$ and indices $1\le i,j\le m$,

$$
\mathbb{E}[\alpha_i X_j]=-k_B\delta_{ij},
$$

where $\delta_{ij}$ is the Kronecker delta and the expectation is taken with respect to $p$.

## Proof

The entropy–density relation gives $pX_j=k_B\,\partial p/\partial\alpha_j$. Integrate $\alpha_i\,\partial p/\partial\alpha_j$ by parts in $\alpha_j$. The boundary term vanishes by Gaussian decay, and differentiating $\alpha_i$ gives $\delta_{ij}$. The normalization of $p$ leaves $-k_B\delta_{ij}$.

## Depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)

## Sources

- L. Onsager, “Reciprocal Relations in Irreversible Processes. II,” *Physical Review* 38, 2265–2279 (1931), §2, pp. 2272–2273: Eq. (2.5) for the entropy–density relation, Eqs. (2.6)–(2.8b) for integration by parts and the mixed moments, and Eqs. (2.9)–(2.12) for the quadratic entropy specialization. [doi.org](https://doi.org/10.1103/PhysRev.38.2265).
