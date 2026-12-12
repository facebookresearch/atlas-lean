# Positive recurrence and invariant laws for countable chains

Let $P$ be a transition matrix on a nonempty countable set $S$. Assume $P$ is *irreducible*: for every $i,j\in S$ there is an integer $n\geq0$ with $(P^n)_{ij}>0$. For each state $i$, let $T_i^+=\inf\{n\geq1:X_n=i\}$, with $\inf\varnothing=\infty$, and put $m_i=\mathbb E_i T_i^+\in[1,\infty]$, with $X_0=i$. The following are equivalent:

- $m_i<\infty$ for every state $i$;
- $m_i<\infty$ for at least one state $i$;
- $P$ admits an invariant probability distribution $\pi$, so that $\pi P=\pi$.

When these hold the chain is called *positive recurrent*. Every invariant probability distribution satisfies $\pi_i=1/m_i$ at each state; in particular it is unique. There is no aperiodicity assumption.

## Depends on

- [Markov chain construction](../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

- [Strong Markov property for a.s.-finite stopping times](../markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Monotone convergence for nonnegative integrals](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Proof idea

If $m_i<\infty$, let $\gamma_i(j)=\mathbb E_i\sum_{n<T_i^+}\mathbf 1_{\{X_n=j\}}$. Its total mass is $m_i$. Conditioning on the current state shifts the visit sum by one step when computing $\gamma_iP$, and the shift replaces the initial state $i$ by the terminal state $i$. Hence $\gamma_i$ is invariant and $\gamma_i/m_i$ is an invariant probability distribution.

Conversely, let $\pi$ be invariant. Irreducibility and $\pi P^n=\pi$ imply $\pi_i>0$ for every $i$. Start the chain with law $\pi$ and partition the event $\{X_N=j\}$ according to its last visit to $i$ in $\{0,\ldots,N\}$, with a separate event for no visit. The most recent visit at time $N-k$ contributes $\pi_i\mathbb P_i(X_k=j,T_i^+>k)$. Thus $\pi_j\geq\pi_i\gamma_i(j)$ by monotone convergence, and $m_i\leq1/\pi_i<\infty$. From any other state, successive return cycles at that state have finite mean length and each has positive probability of visiting $i$ before the next return, by irreducibility and the strong Markov property. Therefore $i$ is reached almost surely, so the no-visit term tends to zero. This gives equality and $m_i=1/\pi_i$.

## Sources

- *Markov Chains*, University of Cambridge course notes, [§§2.4–2.6 and §9.1, Theorem 9.1](http://www.statslab.cam.ac.uk/~rrw1/markov/Mdraft1.pdf), reachability and irreducibility, then the equivalence of positive recurrence and an invariant distribution with the mean-return formula.
