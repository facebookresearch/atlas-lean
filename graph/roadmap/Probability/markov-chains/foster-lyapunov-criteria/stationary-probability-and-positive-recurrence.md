# Positive recurrence and stationary probability on a countable state space

Let $P$ be the transition matrix of an irreducible discrete-time Markov chain $(X_n)_{n\ge0}$ on a nonempty countable state space $S$. Irreducibility means that for each $x,y\in S$ some $n\ge0$ has $P^n(x,y)>0$. For a state $x$, let $\tau_x^+=\inf\{n\ge1:X_n=x\}$, taking the infimum of the empty set as $\infty$, and write $E_x$ for expectation with $X_0=x$.

The following are equivalent: $E_x[\tau_x^+]<\infty$ for some $x$; $E_x[\tau_x^+]<\infty$ for every $x$; and there exists a probability mass function $\pi$ on $S$ satisfying $\sum_{y\in S}\pi(y)P(y,x)=\pi(x)$ for all $x\in S$. When it exists, this stationary probability is unique and satisfies $\pi(x)=1/E_x[\tau_x^+]$ for every $x\in S$. Aperiodicity is not needed.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Strong Markov property at an almost surely finite stopping time](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)

## Expansion

- Prove that if $P_x(T_x<\infty)=1$, where $T_z=\inf\{n\ge1:X_n=z\}$ for each state $z$, then $\mu_x(y)=\sum_{n\ge0}P_x(X_n=y,\,T_x>n)$ satisfies $\sum_{y\in S}\mu_x(y)P(y,z)=\mu_x(z)$ for every $z\in S$ (Durrett, 2019, Theorem 5.5.7, pp. 302–303).
- Prove that if $P_x(T_x<\infty)=1$, then $\mu_x(y)<\infty$ for every $y\in S$ (Durrett, 2019, technical note after the proof of Theorem 5.5.7, pp. 303–304).
- Prove that if the chain is irreducible and $P_z(T_z<\infty)=1$ for every state $z$, then any two functions $\nu_1,\nu_2:S\to[0,\infty)$ with $\sum_{y\in S}\nu_i(y)P(y,z)=\nu_i(z)$ for all $z$ and $\nu_2\ne0$ satisfy $\nu_1=c\,\nu_2$ for some constant $c\ge0$ (Durrett, 2019, Theorem 5.5.9, p. 304).
- Prove that if $\pi$ is a stationary probability, then $P_y(T_y<\infty)=1$ for every state $y$ with $\pi(y)>0$ (Durrett, 2019, Theorem 5.5.10, pp. 305–306).

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), §5.5, Theorems 5.5.11–5.5.12, pp. 306–307, for the return-time formula and equivalence; Theorem 5.5.15, p. 308, for uniqueness.
