# Positive recurrence and stationary probability on a countable state space

Let $P$ be the transition matrix of an irreducible discrete-time Markov chain $(X_n)_{n\ge0}$ on a nonempty countable state space $S$. Irreducibility means that for each $x,y\in S$ some $n\ge0$ has $P^n(x,y)>0$. For a state $x$, let $\tau_x^+=\inf\{n\ge1:X_n=x\}$, taking the infimum of the empty set as $\infty$, and write $E_x$ for expectation with $X_0=x$.

The following are equivalent: $E_x[\tau_x^+]<\infty$ for some $x$; $E_x[\tau_x^+]<\infty$ for every $x$; and there exists a probability mass function $\pi$ on $S$ satisfying $\sum_{y\in S}\pi(y)P(y,x)=\pi(x)$ for all $x\in S$. When it exists, this stationary probability is unique and satisfies $\pi(x)=1/E_x[\tau_x^+]$ for every $x\in S$. Aperiodicity is not needed.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Strong Markov property at an almost surely finite stopping time](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Expansion

State three intermediate results of the cited proofs, each with its source page. Theorem 5.5.7 (Durrett, p. 302): for a recurrent state $x$ and $T=\inf\{n\ge1:X_n=x\}$, the excursion measure $\mu_x(y)=\sum_{n\ge0}P_x(X_n=y,\,T>n)$ is a stationary measure. Theorem 5.5.9 (p. 304): an irreducible recurrent chain has a stationary measure that is unique up to constant multiples. Theorem 5.5.10 (p. 305): if a stationary distribution $\pi$ exists, every state $y$ with $\pi(y)>0$ is recurrent; its proof (pp. 305–306) uses Theorem 5.3.1 (p. 282).

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), §5.5, Theorems 5.5.11–5.5.12, pp. 306–307, for the return-time formula and equivalence; Theorem 5.5.15, p. 308, for uniqueness.
