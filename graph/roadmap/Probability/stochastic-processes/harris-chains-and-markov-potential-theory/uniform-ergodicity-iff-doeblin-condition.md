# Uniform ergodicity is equivalent to Doeblin's condition

A Markov chain converges to equilibrium uniformly over starting points exactly when the whole state space is small, and then the convergence is automatically geometric.

**Theorem (uniform ergodicity).** Let $P$ be a $\psi$-irreducible aperiodic Markov kernel on a countably generated measurable space $(\mathsf X,\mathcal B)$ with invariant probability measure $\pi$. The following are equivalent:

1. $\sup_{x\in\mathsf X}\|P^n(x,\cdot)-\pi\|_{\mathrm{TV}}\to0$ as $n\to\infty$;
2. there exist $R<\infty$ and $\rho\in(0,1)$ with $\sup_{x\in\mathsf X}\|P^n(x,\cdot)-\pi\|_{\mathrm{TV}}\le R\rho^n$ for all $n\ge1$;
3. Doeblin's condition holds: there are $m\ge1$, $\varepsilon>0$ and a probability measure $\nu$ such that $P^m(x,A)\ge\varepsilon\,\nu(A)$ for all $x\in\mathsf X$ and $A\in\mathcal B$ (the whole space is small);
4. there is a petite set $C\in\mathcal B$ with $\sup_{x\in\mathsf X}\mathbb E_x[\tau_C]<\infty$, where $\tau_C=\inf\{n\ge1:X_n\in C\}$.

## Expansion

Prove 3 implies 2 by the coupling argument behind Doeblin's bound, applied to the m-skeleton and interpolated between multiples of m. The implication 2 implies 1 is immediate; for 1 implies 3, choose n with uniform distance at most one quarter, deduce from the lower bound P^n(x, A) >= pi(A) - 1/4 that the whole state space is petite, and use that petite sets of an aperiodic chain are small, which gives Doeblin's minorization at a possibly larger time m. Show the equivalence with 4 through the drift characterization: a bounded solution of the drift inequality toward a petite set is the same as uniformly bounded mean return times.

## Depends on

- [Irreducibility, petite sets and aperiodicity](../../markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/irreducibility-petite-sets-and-aperiodicity.md)
- [Small sets and minorization conditions](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)

## Proof depends on

- [Small sets and minorization conditions](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)
- [Doeblin's argument](../../markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [The geometric ergodic theorem](../../markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/the-geometric-ergodic-theorem.md)

## Sources

- S. P. Meyn and R. L. Tweedie, Markov Chains and Stochastic Stability, 2nd ed., Cambridge University Press (2009), Chapter 16, Theorem 16.0.2, <https://doi.org/10.1017/CBO9780511626630>.
- W. Doeblin, Elements d'une theorie generale des chaines simples constantes de Markoff, Annales scientifiques de l'Ecole Normale Superieure 57 (1940), 61-111, <https://doi.org/10.24033/asens.883>.
