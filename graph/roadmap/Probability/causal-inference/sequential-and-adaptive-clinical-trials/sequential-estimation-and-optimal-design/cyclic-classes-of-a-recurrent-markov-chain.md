# Cyclic classes of a recurrent Markov chain

Let $P$ be the transition matrix of a time-homogeneous Markov chain on a nonempty countable set $S$.
Write $P^n(u,v)$ for the probability of being at $v$ after $n$ steps from $u$. Assume the chain is
irreducible (each state can reach every other) and recurrent (from each state it returns there at
some positive time almost surely). Suppose every state $u$ has the same period $d\ge 1$, where the
period is the greatest common divisor of the positive integers $n$ with $P^n(u,u)>0$.

Fix $x\in S$. For each $y\in S$, all positive integers $n$ with $P^n(x,y)>0$ have a common
residue $r_y$ modulo $d$. The sets $S_i=\{y\in S:r_y=i\}$ for $0\le i<d$ partition $S$, with
$x\in S_0$. For $u\in S_i$ and $v\in S_j$,

$$
P^n(u,v)>0 \quad\Longrightarrow\quad n\equiv j-i\pmod d.
$$

The $S_i$ are the irreducible classes of $P^d$. On each class this $d$-step chain is aperiodic:
every state has period one for $P^d$.

## Depends on

- [Markov chain with respect to a filtration](../../../markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Recurrence of a Markov kernel](../../../markov-chains/foster-lyapunov-criteria/is-recurrent.md)

## Proof depends on

- [Chapman–Kolmogorov equations, conditional form](../../../markov-chains/chapman-kolmogorov-equations/cond-exp-indicator-eq.md)

## Sources

- R. Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), version 5 of January 11, 2019, §5.6, p. 312 (period), and §5.7, Lemma 5.7.1, p. 317 (cyclic decomposition).
