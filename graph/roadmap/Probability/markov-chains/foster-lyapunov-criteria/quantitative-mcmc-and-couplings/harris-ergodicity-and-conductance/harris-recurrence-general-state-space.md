# Harris recurrence on a general state space

A $\psi$-irreducible Markov chain on a general measurable space is Harris recurrent if it hits every $\psi$-positive measurable set with probability one from every starting state, ruling out null sets of transient initial conditions.

Let $(\mathcal{X}, \mathcal{B})$ be a measurable space with countably generated $\mathcal{B}$, let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$, and let $(X_n)_{n \ge 0}$ be the canonical Markov chain with law $\mathbb{P}_x$ when $X_0 = x$. The chain is **$\varphi$-irreducible** for a nontrivial $\sigma$-finite measure $\varphi$ on $(\mathcal{X}, \mathcal{B})$ if whenever $\varphi(A) > 0$, every $x \in \mathcal{X}$ admits an integer $n \ge 1$ with $P^n(x, A) > 0$; a maximal irreducibility measure $\psi$ dominates every such $\varphi$.

For $A \in \mathcal{B}$, let $\tau_A = \inf\{n \ge 1 : X_n \in A\}$ and $\eta_A = \sum_{n=1}^\infty \mathbf{1}_A(X_n)$. A $\psi$-irreducible chain is **Harris recurrent** if for every $A \in \mathcal{B}$ with $\psi(A) > 0$ and every $x \in \mathcal{X}$,

$$
\mathbb{P}_x(\eta_A = \infty) = 1 \qquad \text{(equivalently, } \mathbb{P}_x(\tau_A < \infty) = 1 \text{ for all } x \in \mathcal{X}\text{)}.
$$

A Harris recurrent chain admits a unique (up to positive scalar multiplication) $\sigma$-finite invariant measure $\pi$; it is **positive Harris recurrent** if $\pi(\mathcal{X}) < \infty$, in which case $\pi$ normalizes to a unique invariant probability measure.

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Markov property](../../../markov-and-strong-markov-properties/markov-property-full.md)
- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Markov property](../../../markov-and-strong-markov-properties/markov-property-full.md)
- [Strong Markov property for a.s.-finite stopping times](../../../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 4 (§4.2), Chapter 9 (§9.1, Theorem 9.1.4), and Chapter 10 (§10.4), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Chapter 10, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
