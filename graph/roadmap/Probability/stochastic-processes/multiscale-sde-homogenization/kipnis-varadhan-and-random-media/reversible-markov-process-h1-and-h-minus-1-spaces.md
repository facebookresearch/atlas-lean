# Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process

For a stationary ergodic reversible Markov process with self-adjoint generator $\mathcal{L} \le 0$ on $L^2(E, \mu)$, the Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ measure Dirichlet energy and the asymptotic variance of additive functionals.

Let $(E, \mathcal{B}(E), \mu)$ be a Polish probability space and let $(X_t)_{t \ge 0}$ be a stationary, ergodic, reversible Markov process with strongly continuous contraction semigroup $(P_t)_{t \ge 0}$ and self-adjoint nonpositive infinitesimal generator $(\mathcal{L}, \mathcal{D}(\mathcal{L}))$ on $L^2(\mu)$. Let $\mathcal{E}(f, g) := \langle f, (-\mathcal{L}) g \rangle_\mu$ be the associated symmetric Dirichlet form on $\mathcal{D}(\mathcal{L})$, and let $L^2_0(\mu) := \{f \in L^2(\mu) : \int_E f\,d\mu = 0\}$.

1. The **energy seminorm** on $\mathcal{D}(\mathcal{L})$ is $\|f\|_1 := \mathcal{E}(f, f)^{1/2} = \langle f, (-\mathcal{L}) f \rangle_\mu^{1/2}$. The Hilbert space $\mathcal{H}_1$ is the completion of $\mathcal{D}(\mathcal{L}) / \{f : \|f\|_1 = 0\}$ under $\|\cdot\|_1$.
2. For $V \in L^2(\mu)$, the **dual $\mathcal{H}_{-1}$ norm** is defined by the variational formula

$$
\|V\|_{-1}^2 := \sup_{g \in \mathcal{D}(\mathcal{L})} \Bigl\{ 2 \langle V, g \rangle_\mu - \langle g, (-\mathcal{L}) g \rangle_\mu \Bigr\} \in [0, \infty].
$$

If $\int_E V\,d\mu \neq 0$, then taking constant test functions $g \equiv c$ gives $\|V\|_{-1} = \infty$. Applying the bounded self-adjoint spectral theorem to the bounded resolvent $(1 - \mathcal{L})^{-1} \in \mathcal{L}(L^2(\mu))$ yields the scalar spectral measure $e_V(d\lambda)$ of $-\mathcal{L}$ on $[0, \infty)$ (pushed forward via $s \mapsto s^{-1} - 1$), and for $V \in L^2_0(\mu)$ with $\|V\|_{-1} < \infty$,

$$
\|V\|_{-1}^2 = \int_{(0, \infty)} \lambda^{-1}\, e_V(d\lambda) = \lim_{\lambda \downarrow 0} \bigl\langle V, (\lambda - \mathcal{L})^{-1} V \bigr\rangle_\mu,
$$

and $\mathcal{H}_{-1}$ is the completion of $\{V \in L^2_0(\mu) : \|V\|_{-1} < \infty\}$ under $\|\cdot\|_{-1}$, canonically isometric to the dual $\mathcal{H}_1^*$.

## Depends on

- [Dirichlet form](../../../markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Beurling–Deny: the unit contraction operates on a closed form iff its resolvent is Markovian](../../../markov-chains/dirichlet-forms/unit-contraction-operates-iff-resolvent.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Proof depends on

- [Dirichlet form](../../../markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Beurling–Deny: the unit contraction operates on a closed form iff its resolvent is Markovian](../../../markov-chains/dirichlet-forms/unit-contraction-operates-iff-resolvent.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- C. Kipnis and S. R. S. Varadhan, *Central limit theorem for additive functionals of reversible Markov processes and applications to simple exclusions*, Comm. Math. Phys. 104 (1986), 1–19, Section 1, [Springer](https://doi.org/10.1007/BF01210789).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Section 2.2, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
