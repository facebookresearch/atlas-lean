# Local cost functions are trainable at logarithmic depth

In an alternating layered ansatz of local $2$-design blocks, a local cost function whose relevant purities are $\Omega(1/\operatorname{poly}(n))$ keeps gradient variance $\Omega(1/\operatorname{poly}(n))$ for depths $L = O(\log n)$.

Consider an $n$-qubit *alternating layered ansatz* $U(\boldsymbol{\theta})$ of depth $L \ge 1$ built from alternating brick-wall layers of independent $m$-qubit blocks ($m \ge 2$ fixed, dividing $n$) where each block is drawn from a local unitary $2$-design on $U(2^m)$. Consider a *local cost* $O_L = c_0 I + \sum_{i=1}^{S} c_i \hat{O}_i$ where each $\hat{O}_i$ acts nontrivially on at most $m$ qubits within a single block. For any density operator $\rho_B = \operatorname{Tr}_{\bar{B}}(\rho_0)$ reduced onto an $m$-qubit block $B$, write $D_{\mathrm{HS}}(\rho_B, I_B / 2^m) = \operatorname{Tr}(\rho_B^2) - 2^{-m}$ for its squared Hilbert–Schmidt distance to the maximally mixed state $I_B / 2^m$, and similarly $D_{\mathrm{HS}}(\hat{O}_i, \operatorname{Tr}(\hat{O}_i) I_B / 2^m) = \operatorname{Tr}(\hat{O}_i^2) - 2^{-m}(\operatorname{Tr} \hat{O}_i)^2$ for an $m$-qubit local observable $\hat{O}_i$.

(Cerezo–Sone–Volkoff–Cincio–Coles 2021, Theorem 2) Suppose $\theta_\nu$ lies in the backward light cone of a local term $c_i \hat{O}_i$ whose coefficient and local Hilbert–Schmidt distances satisfy $c_i^2\,\varepsilon(\rho_0)\,\varepsilon(\hat{O}_i) = \Omega(1/\operatorname{poly}(n))$, where $\varepsilon(\rho_0)$ is the minimum over all $m$-qubit blocks $B$ in the backward light cone of $D_{\mathrm{HS}}(\operatorname{Tr}_{\bar{B}}(\rho_0), I_B / 2^m) = \operatorname{Tr}(\rho_B^2) - 2^{-m}$ and $\varepsilon(\hat{O}_i) = D_{\mathrm{HS}}(\hat{O}_i, \operatorname{Tr}(\hat{O}_i) I_B / 2^m)$. Then

$$
\operatorname{Var}_{\boldsymbol{\theta}}\!\left[\frac{\partial C_L(\boldsymbol{\theta})}{\partial \theta_\nu}\right] \ge G_n(L) = \Omega\!\left(\frac{1}{\operatorname{poly}(n)}\right) \qquad \text{whenever } L = O(\log n).
$$

## Proof sketch

For a local $m$-qubit observable, the backward light cone at depth $L$ contains at most $O(L)$ blocks, so the per-block contraction factors multiply to $1/\operatorname{poly}(n)$ when $L = O(\log n)$; multiplied by the prefactor $c_i^2\,\varepsilon(\rho_0)\,\varepsilon(\hat{O}_i)$, the variance stays inverse-polynomial.

## Depends on

- [Parameterized quantum circuit cost landscape and parameter-shift rule](parameterized-quantum-circuit-and-parameter-shift-rule.md)
- [Unitary t-designs](unitary-t-designs-and-weingarten-integration.md)

## Proof depends on

- [Second-moment Weingarten formula for unitary 2-designs](second-moment-weingarten-formula-for-unitary-2-designs.md)

## Sources

- M. Cerezo, A. Sone, T. Volkoff, L. Cincio and P. J. Coles, *Cost function dependent barren plateaus in shallow parametrized quantum circuits*, Nature Commun. 12 (2021), 1791, Theorem 2. <https://doi.org/10.1038/s41467-021-21728-w>
