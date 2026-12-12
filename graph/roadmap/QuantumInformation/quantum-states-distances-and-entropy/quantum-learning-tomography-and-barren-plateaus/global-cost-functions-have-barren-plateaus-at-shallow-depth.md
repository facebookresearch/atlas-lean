# Global cost functions have barren plateaus at shallow depth

In a shallow alternating layered ansatz of local $2$-design blocks, the gradient variance of a global cost function is $O(2^{-\Omega(n)})$ already at depth $L \in O(\operatorname{poly}(\log n))$.

Consider an $n$-qubit *alternating layered ansatz* $U(\boldsymbol{\theta})$ of depth $L \ge 1$ built from alternating brick-wall layers of independent $m$-qubit blocks ($m \ge 2$ fixed, dividing $n$) where each block is drawn from a local unitary $2$-design on $U(2^m)$. Compare a *global cost* $O_G = c_0 I + c_1 \bigotimes_{k=1}^{n/m} O_k$ (such as $I - |0^n\rangle\langle 0^n|$) against a *local cost* $O_L = c_0 I + \sum_{i=1}^{S} c_i \hat{O}_i$ where each $\hat{O}_i$ acts nontrivially on at most $m$ qubits within a single block. For any density operator $\rho_B = \operatorname{Tr}_{\bar{B}}(\rho_0)$ reduced onto an $m$-qubit block $B$, write $D_{\mathrm{HS}}(\rho_B, I_B / 2^m) = \operatorname{Tr}(\rho_B^2) - 2^{-m}$ for its squared Hilbert–Schmidt distance to the maximally mixed state $I_B / 2^m$, and similarly $D_{\mathrm{HS}}(\hat{O}_i, \operatorname{Tr}(\hat{O}_i) I_B / 2^m) = \operatorname{Tr}(\hat{O}_i^2) - 2^{-m}(\operatorname{Tr} \hat{O}_i)^2$ for an $m$-qubit local observable $\hat{O}_i$.

(Cerezo–Sone–Volkoff–Cincio–Coles 2021, Theorem 1) For a global observable $O_G = c_0 I + c_1 \bigotimes_{k=1}^{n/m} O_k$ with $\operatorname{Tr}(O_k^2) \le 2^m$ and initial state $\rho_0 = |0^n\rangle\langle 0^n|$, the variance of $\partial_{\theta_\nu} C_G(\boldsymbol{\theta})$ satisfies

$$
\operatorname{Var}_{\boldsymbol{\theta}}\!\left[\frac{\partial C_G(\boldsymbol{\theta})}{\partial \theta_\nu}\right] \le F_n(L) = O\!\left(2^{-\Omega(n)}\right)
$$

for every depth $L \in O(\operatorname{poly}(\log n))$ (at depth $L = 1$, each independent $m$-qubit block contributes a contraction factor proportional to $2^m / (2^m + 1)$ or $(2^m + 1)^{-1}$ depending on the observable's trace structure, producing exponential decay in $n/m$).

## Proof sketch

Evaluate the second moment layer by layer with the $2$-design Weingarten formula on each $m$-qubit block; each block contracts the traceless weight of its input by a constant factor, and for the global projector all $n/m$ blocks contract at once, giving $2^{-\Omega(n)}$.

## Depends on

- [Barren-plateau exponential gradient concentration on unitary 2-design circuits](barren-plateau-variance-concentration-for-2-design-circuits.md)

## Proof depends on

- [Second-moment Weingarten formula for unitary 2-designs](second-moment-weingarten-formula-for-unitary-2-designs.md)
- [Barren-plateau exponential gradient concentration on unitary 2-design circuits](barren-plateau-variance-concentration-for-2-design-circuits.md)

## Sources

- M. Cerezo, A. Sone, T. Volkoff, L. Cincio and P. J. Coles, *Cost function dependent barren plateaus in shallow parametrized quantum circuits*, Nature Commun. 12 (2021), 1791, Theorem 1. <https://doi.org/10.1038/s41467-021-21728-w>
