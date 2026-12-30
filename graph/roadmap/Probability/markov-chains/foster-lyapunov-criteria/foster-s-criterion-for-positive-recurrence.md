# Foster's criterion for positive recurrence

Let $X=(X_n)_{n\ge 0}$ be an irreducible discrete-time [Markov chain](../construction-of-markov-chains/markov-chain-construction.md) on a nonempty countable state space $S$ with transition matrix $P$. Thus for each $x,y\in S$ some $n\ge 0$ has $P^n(x,y)>0$. Write $E_x$ for expectation starting from $x$ and $\tau_{x^*}=\inf\{n\ge 1:X_n=x^*\}$ for the first visit to $x^*\in S$ after time zero. If there is no such visit, the time is infinite.

Suppose there are a function $V:S\to[0,\infty)$, a finite set $F\subseteq S$ and a real constant $b$ such that

$$
PV(x) - V(x) \le -1 + b\,\mathbf 1_F(x) \qquad \text{for all } x \in S ,
$$

where $PV(x)=\sum_{y\in S}P(x,y)V(y)$ and $\mathbf 1_F$ is the indicator of $F$.

Then $X$ has an invariant probability distribution $\pi$ ($\pi P=\pi$) and is positive recurrent, meaning $E_x[\tau_x]<\infty$ for every $x\in S$. For each $x^*\in S$ there is a finite constant $b_{x^*}$ such that $E_x[\tau_{x^*}]\le V(x)+b_{x^*}$ for all $x\in S$. Conversely, a positive recurrent irreducible chain admits such a $V$, $F$ and $b$.

For example, the length of a queue observed at departure epochs, $L_{k+1} = L_k - \mathbf 1\{L_k > 0\} + A_{k+1}$ with i.i.d. arrival counts of mean $\rho < 1$, satisfies the drift condition with $V(n) = n/(1 - \rho)$ and $F = \{0\}$.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md): path law.
- [Step mean](step-mean.md): one-step expectation.
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): first visit after time zero.

## Proof depends on

- [Positive recurrence and stationary probability on a countable state space](stationary-probability-and-positive-recurrence.md): finite mean return times and invariance.
- [Drift comparison up to a stopping time](drift-comparison-up-to-a-stopping-time.md): bound on $E_x[\tau_{x^*}]$.
- [Strong Markov property for a.s.-finite stopping times](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md): successive visits to $F$.
- [Markov property](../markov-and-strong-markov-properties/markov-property-full.md): first-step decomposition for the converse.

## Sources

- S. Meyn, *Representations and Foster–Lyapunov criteria for stability*, lecture notes, ECE 555, University of Florida, 2008, <https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Courses/ECE555-2011/555media/Sept10-Representations.pdf>, Section 3.1, condition (V2) and Theorem 3.1 (Foster's criterion), stated there for $x^*$-irreducible chains with a small set, with the proof of the direction from the drift condition to an invariant probability measure; the converse is cited there to S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993, Chapter 11.
- F. G. Foster, "On the stochastic matrices associated with certain queuing processes", *Annals of Mathematical Statistics* 24:355–360, 1953.
