# Geometric tail and finite mean of the absorption time

Let $P$ be a [stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) on the finite state space $S=\{0,1,\dots,M\}$, and let
$\mathbb P_x$ be the [law on path space](../construction-of-markov-chains/markov-chain-measure.md) of its Markov chain started at $x$. Let $A\subseteq S$ be a set of states, and write
$T=\inf\{n\ge 0:X_n\in A\}$, with $\inf\varnothing=\infty$.
Suppose that $\mathbb P_x(T<\infty)>0$ for every $x\notin A$. There
are an integer $N\ge 1$ and a real $0<\delta<1$, independent of $x$,
such that for every $x\in S$ and every integer $m\ge 0$,

$$\mathbb P_x(T>mN)\le (1-\delta)^m.$$

The mean $\mathbb E_x T$ is finite for every $x$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.6, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288), states the geometric tail estimate when the complement of the target is finite. Its positive-time convention agrees with $T$ outside $A$. [Exercise 5.2.11(ii)–(iii), p. 281](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=289), uses the time-zero convention and asks for the mean entry time as the solution of the exit-time equation, zero on $A$. This is the source for finiteness; the quantitative bound above is a deduction from the tail estimate.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Lemma 1.13, pp. 10–11, equations (1.17)–(1.18)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26). Its proof gives the uniform block estimate and tail-sum bound for a positive-time visit to a single state of a finite irreducible chain. The statement above, for any set $A$ and the first entry time at time $0$, is derived here.
