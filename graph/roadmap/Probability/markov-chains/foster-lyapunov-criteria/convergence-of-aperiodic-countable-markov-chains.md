# Convergence of an aperiodic countable Markov chain to stationarity

Let $P$ be the transition matrix of a discrete-time Markov chain on a nonempty countable state space $S$. Write $P^n(x,y)$ for the $n$-step transition probability, with $P^0(x,y)=\mathbf 1_{\{x=y\}}$. Assume the chain is irreducible: for each $x,y\in S$ some $n\ge 0$ has $P^n(x,y)>0$. Assume it is aperiodic: for each $x\in S$ the positive integers $n$ with $P^n(x,x)>0$ have greatest common divisor one. Let $\pi$ be a stationary probability on $S$, meaning $\sum_{x\in S}\pi(x)P(x,y)=\pi(y)$ for every $y$.

For every starting state $x\in S$, the $n$-step law converges in total variation to $\pi$:

$$
\lim_{n\to\infty}\frac12\sum_{y\in S}|P^n(x,y)-\pi(y)|=0.
$$

In particular $P^n(x,y)\to\pi(y)$ for each $x,y$. The conclusion concerns laws at individual times, not convergence of sample paths or a rate of convergence.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Positive recurrence and stationary probability on a countable state space](stationary-probability-and-positive-recurrence.md): use recurrence of the irreducible product chain with stationary probability $\pi\otimes\pi$.
- [Strong Markov property at an almost surely finite stopping time](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md): apply it to the meeting time of the two coordinates of the product chain.

## Expansion

State two inputs of the cited proof that have no page yet. Lemma 5.6.5 (Durrett, p. 313): if a state $x$ has period one, then $P^m(x,x)>0$ for all large $m$, which rests on a fact about sets of positive integers closed under addition with greatest common divisor one; it makes the product chain irreducible and is the only place the proof uses aperiodicity. The hitting step (p. 314): the irreducible recurrent product chain started from $\delta_x\otimes\pi$ reaches the pair $(x,x)$ almost surely, which is Theorem 5.3.2 (p. 282): if $x$ is recurrent and $\rho_{xy}>0$, then $y$ is recurrent and $\rho_{yx}=1$. Recurrence of the product chain itself follows from the stationary-probability page listed above.

- Prove that if a state $x$ has period one, meaning that the positive integers $n$ with $P^n(x,x)>0$ have greatest common divisor one, then there is an $m_0$ with $P^m(x,x)>0$ for every $m\ge m_0$ (Durrett, 2019, Lemma 5.6.5, p. 313).
- Prove that if a set $I$ of positive integers has greatest common divisor one, then there are $i_1,\ldots,i_k\in I$ and integers $c_1,\ldots,c_k$ with $c_1i_1+\cdots+c_ki_k=1$ (used without proof in Durrett, 2019, proof of Lemma 5.6.5, p. 313).
- Prove that if $P_x(T_x<\infty)=1$ and $P_x(T_y<\infty)>0$, where $T_z=\inf\{n\ge1:X_n=z\}$ for each state $z$, then $P_y(T_x<\infty)=1$ (Durrett, 2019, Theorem 5.3.2, p. 282).
- Prove that if $P_x(T_x<\infty)=1$ and $P_x(T_y<\infty)>0$, then $P_y(T_y<\infty)=1$ (Durrett, 2019, Theorem 5.3.2, p. 282).

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), §5.6, Lemmas 5.6.4–5.6.5 and Theorem 5.6.6, pp. 312–314, including the total-variation conclusion at the end of the proof.
