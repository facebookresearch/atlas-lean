# Orey's total-variation ergodic theorem for Harris recurrent chains

For an aperiodic positive Harris recurrent chain, the law at time $n$ converges in total variation to the invariant probability from every initial distribution.

**Theorem (Orey's aperiodic ergodic theorem).** Let $(\mathsf X,\mathcal B)$ be a measurable space with countably generated $\sigma$-algebra $\mathcal B$, and let $P$ be a Markov transition kernel on it. Suppose that $P$ is $\psi$-irreducible, aperiodic and positive Harris recurrent, with (unique) invariant probability measure $\pi$. For a probability measure $\lambda$ on $\mathcal B$ write $\lambda P^n(A)=\int_{\mathsf X}P^n(x,A)\,\lambda(dx)$ and $\|\mu\|_{\mathrm{TV}}=\sup_{A\in\mathcal B}|\mu(A)|$ for a finite signed measure $\mu$. Then for every probability measure $\lambda$ on $\mathcal B$,

$$\lim_{n\to\infty}\|\lambda P^n-\pi\|_{\mathrm{TV}}=0 .$$

If instead $P$ is $\psi$-irreducible, aperiodic and Harris recurrent but its invariant measure has infinite mass (null recurrence), then $\lim_{n\to\infty}\|\lambda P^n-\mu P^n\|_{\mathrm{TV}}=0$ for every pair of probability measures $\lambda,\mu$ on $\mathcal B$.

## Expansion

Define total variation for signed measures and the split chain built from a small set. Prove the result first for chains with an accessible atom, using the renewal sequence of return times to the atom and the aperiodic renewal theorem. Transfer it to general Harris chains through the Nummelin splitting, and extend from the atom-started chain to arbitrary initial laws by a coupling of the regeneration times. The null-recurrent statement follows from the same coupling once the renewal sequence tends to zero.

## Depends on

- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Irreducibility, petite sets and aperiodicity](../../markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/irreducibility-petite-sets-and-aperiodicity.md)

## Proof depends on

- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Irreducibility, petite sets and aperiodicity](../../markov-chains/foster-lyapunov-criteria/geometric-ergodicity-of-irreducible-chains/irreducibility-petite-sets-and-aperiodicity.md)
- [Nummelin splitting and regeneration of Harris chains](nummelin-splitting-and-regeneration.md)

## Sources

- S. P. Meyn and R. L. Tweedie, Markov Chains and Stochastic Stability, 2nd ed., Cambridge University Press (2009), Chapter 13, Theorem 13.0.1, <https://doi.org/10.1017/CBO9780511626630>.
- S. Orey, Recurrent Markov chains, Pacific Journal of Mathematics 9 (1959), 805-827, <https://doi.org/10.2140/pjm.1959.9.805>.
