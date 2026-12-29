# Range criterion for separability

Let $m,n\ge1$. Call a positive semidefinite matrix $\sigma\in M_m(\mathbb C)\otimes M_n(\mathbb C)$ separable if it is a finite sum of matrices $A_k\otimes B_k$ with positive semidefinite $A_k\in M_m(\mathbb C)$ and $B_k\in M_n(\mathbb C)$. For matrices of trace one these are the [separable states](separable-states.md). Let $T$ be the transposition on $M_n(\mathbb C)$, and let $\overline v$ be the entrywise complex conjugate of $v\in\mathbb C^n$.

1. If $\sigma$ is separable, there are finitely many vectors $u_j\in\mathbb C^m$ and $v_j\in\mathbb C^n$ with $\sigma=\sum_j(u_j\otimes v_j)(u_j\otimes v_j)^*$. For every such family, the vectors $u_j\otimes v_j$ span the range of $\sigma$, and the vectors $u_j\otimes\overline{v_j}$ span the range of $(\mathrm{id}\otimes T)(\sigma)$.
2. So a nonzero positive semidefinite matrix whose range contains no nonzero vector of the form $u\otimes v$ is not separable.
3. Let $\Phi:M_m(\mathbb C)\to M_n(\mathbb C)$ be complex linear, and let $C_\Phi=\sum_{i,j}e_{ij}\otimes\Phi(e_{ij})$ be its Choi matrix, with the matrix units $e_{ij}$. If $C_\Phi$ is nonzero and positive semidefinite and its range contains no nonzero vector of the form $u\otimes v$, then $\Phi$ is not entanglement breaking: there is a positive semidefinite $X\in M_m(\mathbb C)\otimes M_m(\mathbb C)$ for which $(\mathrm{id}\otimes\Phi)(X)$ is not separable.

The condition in item 1 is necessary for separability; it is not claimed to be sufficient.

## Depends on

- [Separable states](separable-states.md)

## Proof depends on

None.

## Expansion

First find the place of item 1 in P. Horodecki, *Separability criterion and inseparable mixed states with positive partial transposition* (Physics Letters A 232, 1997) (not read; unverified). A good expansion separates the fact that the range of a sum $\sum_jw_jw_j^*$ is the span of the vectors $w_j$ from its use for the two matrices of item 1.

## Related topics

- [Peres PPT necessary condition](peres-ppt-necessary-condition.md): for a separable $\sigma$ the matrix $(\mathrm{id}\otimes T)(\sigma)$ is positive semidefinite.
- [Entanglement-breaking channels, measure-and-prepare form and Holevo additivity](../quantum-shannon-theory/quantum-channel-capacities/entanglement-breaking-channels-and-holevo-additivity.md)

## Sources

- The criterion is known; the proof given with this page is derived here.
