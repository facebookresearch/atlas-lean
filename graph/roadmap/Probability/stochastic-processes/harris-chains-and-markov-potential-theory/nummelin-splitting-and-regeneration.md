# Nummelin splitting and regeneration of Harris chains

A minorization on a small set lets one enlarge a Harris chain so that it has an atom; the excursions between successive departures from the atom are independent and identically distributed.

**Theorem (Nummelin splitting).** Let $P$ be a $\psi$-irreducible Markov kernel on a countably generated measurable space $(\mathsf X,\mathcal B)$, and suppose that $C\in\mathcal B$ with $\psi(C)>0$ satisfies the minorization $P(x,A)\ge\varepsilon\,\nu(A)$ for all $x\in C$ and $A\in\mathcal B$, where $\varepsilon\in(0,1)$ and $\nu$ is a probability measure on $\mathcal B$ (a minorization with $\varepsilon=1$ also holds with any smaller $\varepsilon$). For a probability measure $\lambda$ on $\mathsf X$ let $\lambda^*$ be the law on $\check{\mathsf X}=\mathsf X\times\{0,1\}$ obtained by drawing $x\sim\lambda$ and then setting the mark $i=1$ with probability $\varepsilon\mathbf 1_C(x)$ and $i=0$ otherwise. Define the split kernel $\check P$ on $\check{\mathsf X}$: from $(x,i)$, draw $y$ from

$$\nu\ \text{ if }x\in C,\ i=1;\qquad \frac{P(x,\cdot)-\varepsilon\nu}{1-\varepsilon}\ \text{ if }x\in C,\ i=0;\qquad P(x,\cdot)\ \text{ if }x\notin C,$$

and then mark $y$ as above, so that $\check P((x,i),\cdot)=\mu_{x,i}^*$ for the displayed law $\mu_{x,i}$. Then:

1. if $(\check X_n)=(X_n,I_n)$ is a Markov chain with kernel $\check P$ and initial law $\lambda^*$, then $(X_n)$ is a Markov chain with kernel $P$ and initial law $\lambda$;
2. the set $\alpha=C\times\{1\}$ is an atom: $\check P(z,\cdot)=\nu^*$ for every $z\in\alpha$, and $\alpha$ is accessible;
3. if $P$ is Harris recurrent, then the successive hitting times $\tau_1<\tau_2<\cdots$ of $\alpha$, with $\tau_1=\inf\{n\ge1:\check X_n\in\alpha\}$, are almost surely finite from every initial state, the blocks $(\check X_{\tau_k+1},\dots,\check X_{\tau_{k+1}})$, $k\ge1$, are independent and identically distributed with the law of $(\check X_1,\dots,\check X_{\tau_1})$ under a start in $\alpha$, and the measure

$$\pi(A)=\mathbb E_\alpha\Bigl[\sum_{n=1}^{\tau_1}\mathbf 1_A(X_n)\Bigr]\qquad(A\in\mathcal B),$$

where $\mathbb E_\alpha$ denotes expectation for the split chain started at any point of $\alpha$, is a $\sigma$-finite invariant measure for $P$ (unique up to a positive multiple).

## Expansion

Construct the split kernel on the product space and verify, by integrating out the mark, that its first coordinate evolves with kernel P when the chain starts from a lifted law $\lambda^*$ as in the theorem. (From an arbitrary mark this can fail: started at a point of the atom, the next law is $\nu$, which need not be $P(x,\cdot)$.) Show that every point of the marked small set has the same outgoing law, the marked version of nu, so the set is an atom, and that it is accessible under psi-irreducibility. Under Harris recurrence, apply the strong Markov property at the hitting times of the atom: since the law after each visit is the same, the excursions from departure to departure are i.i.d., and summing occupations over one such excursion gives an invariant measure. General small sets for an m-step kernel reduce to this case through the m-skeleton when the m-skeleton is itself irreducible and Harris recurrent (for a chain that alternates between two states the 2-skeleton is not irreducible).

## Depends on

- [Small sets and minorization conditions](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)
- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)

## Proof depends on

- [Small sets and minorization conditions](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/small-sets-and-minorization-condition.md)
- [Harris recurrence on a general state space](../../markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/harris-recurrence-general-state-space.md)
- [Strong Markov property for a.s.-finite stopping times](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Sources

- E. Nummelin, A splitting technique for Harris recurrent Markov chains, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 43 (1978), 309-318, <https://doi.org/10.1007/BF00534764>.
- K. B. Athreya and P. Ney, A new approach to the limit theory of recurrent Markov chains, Transactions of the American Mathematical Society 245 (1978), 493-501, <https://doi.org/10.1090/S0002-9947-1978-0511425-0>.
- S. P. Meyn and R. L. Tweedie, Markov Chains and Stochastic Stability, 2nd ed., Cambridge University Press (2009), Chapter 5, Section 5.1, <https://doi.org/10.1017/CBO9780511626630>.
