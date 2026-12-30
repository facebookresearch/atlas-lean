# First passage down successive levels of the offspring walk

**Lemma (Pitman, §6.1, p. 124, immediately before (6.6)).** Let $(X_j)_{j\ge1}$ be independent and identically distributed nonnegative integer-valued random variables. Set $W_0=0$ and $W_n=\sum_{j=1}^n(X_j-1)$ for $n\ge1$. For each integer $a\ge1$, let $T_a=\inf\{n\ge1:W_n=-a\}$, with $\inf\varnothing=\infty$. Then for every integer $k\ge1$, $T_k$ has the law of a sum of $k$ independent copies of $T_1$, where the sum is infinite if any summand is infinite.

For $k\ge2$, the walk cannot reach $-k$ without first visiting $-1$, because no step decreases its position by more than one. If the first visit to $-1$ occurs at a finite time $t$, the increments after $t$ are independent of the increments through $t$, which determine the event $\{T_1=t\}$. Measured from level $-1$, the remaining passage has the law of $T_{k-1}$, regardless of $t$. If the walk never reaches $-1$, it never reaches $-k$. Thus $T_k$ has the law of the sum of independent variables with laws $T_1$ and $T_{k-1}$; induction gives the result.

## Sources

- J. Pitman, [*Combinatorial Stochastic Processes*](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf), Lecture Notes in Mathematics 1875, Springer, 2006, §6.1, p. 124, (6.5) and the passage-time decomposition immediately before (6.6).
- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.5, p. 98, the paragraph deriving Eq. (3.5.2) from Theorem 3.14, after the conditional-probability remark, for the Markov-property argument in the equivalent formulation with the walk starting at $k$.
