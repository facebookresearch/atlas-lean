# Fukushima's theorem: regular Dirichlet forms generate Hunt processes

A regular Dirichlet form on a locally compact space is the Dirichlet form of a symmetric Hunt process, unique up to sets of zero capacity.

**Theorem (Fukushima).** Let $E$ be a locally compact separable metric space, $m$ a positive Radon measure on $E$ with full support, and $(\mathcal E,\mathcal F)$ a regular Dirichlet form on $L^2(E;m)$, i.e. a closed symmetric Markovian form such that $\mathcal F\cap C_c(E)$ is dense both in $\mathcal F$ for the norm $(\mathcal E(u,u)+\|u\|_{L^2}^2)^{1/2}$ and in $C_c(E)$ for the uniform norm. Let $(T_t)_{t\ge0}$ be the strongly continuous symmetric Markovian semigroup on $L^2(E;m)$ associated with $(\mathcal E,\mathcal F)$. Then there exists an $m$-symmetric Hunt process $M=(\Omega,X_t,\mathbb P_x)$ on $E$ whose transition function $p_t$ satisfies: for every $f\in L^2(E;m)$ and $t>0$, $p_tf$ is a quasi-continuous $m$-version of $T_tf$. Any two $m$-symmetric Hunt processes with this property coincide outside a properly exceptional set.

## Expansion

Introduce capacity, nests, quasi-continuity and exceptional sets for the form. Construct a Ray resolvent from quasi-continuous versions of the L^2 resolvent on a countable dense algebra and compactify the state space. Build the Ray process and show it lives, outside an exceptional set, on E with cadlag quasi-left-continuous paths. Uniqueness comes from the fact that quasi-continuous versions agree quasi-everywhere.

## Depends on

- [Regular symmetric form](../../markov-chains/dirichlet-forms/is-regular.md)
- [Dirichlet form](../../markov-chains/dirichlet-forms/is-dirichlet-form.md)

## Proof depends on

- [Regular forms are quasi-regular](../../markov-chains/dirichlet-forms/is-quasi-regular-of-is-regular.md)
- [Quasi-continuous functions](../../markov-chains/dirichlet-forms/is-quasi-continuous.md)
- [Exceptional sets of a symmetric form](../../markov-chains/dirichlet-forms/is-exceptional.md)

## Sources

- M. Fukushima, Y. Oshima and M. Takeda, Dirichlet Forms and Symmetric Markov Processes, 2nd ed., de Gruyter (2011), Chapter 7, Theorem 7.2.1, <https://doi.org/10.1515/9783110218091>.
- M. Fukushima, Dirichlet spaces and strong Markov processes, Transactions of the American Mathematical Society 162 (1971), 185-224, <https://doi.org/10.1090/S0002-9947-1971-0295435-0>.
