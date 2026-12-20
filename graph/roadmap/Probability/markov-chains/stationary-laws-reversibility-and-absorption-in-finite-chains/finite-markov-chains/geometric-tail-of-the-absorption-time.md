# Geometric tail and finite mean of the absorption time

Let $P$ be a stochastic matrix on a finite nonempty set $S$, and let
$\mathbb P_x$ be the law of its Markov chain started at $x$. Let $A$ be
closed: $P(a,y)=0$ for $a\in A$ and $y\notin A$. Write
$T=\inf\{n\ge 0:X_n\in A\}$, with $\inf\varnothing=\infty$.
Suppose that $\mathbb P_x(T<\infty)>0$ for every $x\notin A$. There
are an integer $N\ge 1$ and a real $0<\delta<1$, independent of $x$,
such that for every $x\in S$ and every integer $m\ge 0$,

$$\mathbb P_x(T>mN)\le (1-\delta)^m.$$

The mean $\mathbb E_x T$ is finite for every $x$. For a start in $A$,
$T=0$ by definition, regardless of later transitions within $A$.

## Depends on

- [Finite-state Markov chain with a given transition matrix](is-finite-markov-chain.md)
- [Canonical Markov chain measure](../../construction-of-markov-chains/markov-chain-measure.md)

## Proof depends on

- [Markov property of the path law](../../markov-and-strong-markov-properties/markov-property-full.md)

## Informally uses

- [Geometric return tail for a finite irreducible Markov chain](../../mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/geometric-return-tail-for-a-finite-irreducible-markov-chain.md): the proof below applies its argument to the modified chain.

## Proof

The entry hypothesis rules out $A=\varnothing$. If $A=S$, take $N=1$
and $\delta=1/2$. Otherwise replace each row of $P$ indexed by $A$
by the uniform law on $S$, leaving the outside rows unchanged. The
resulting chain is irreducible: each outside state has a
positive-probability path to a first point of $A$ (entry is a
countable union of finite path events), and from any point of $A$ one
more step can reach any prescribed state. The probability of each path
through its first entry is unchanged: its transition product uses only
rows indexed outside $A$. Thus the first-entry time has the same law in
both chains, including the immediate entry from a boundary start.

Fix $a\in A$. In the modified chain, $T$ is at most the positive-time
visit $\tau_a^+=\inf\{n\ge 1:X_n=a\}$. The proof of Lemma 1.13 below
gives a block length $N$ and a uniform chance at least $\delta$ of
visiting $a$ in the next $N$ steps. Conditioning at the ends of blocks
bounds the chance of missing $a$ for $m$ blocks by $(1-\delta)^m$.
Domination by $\tau_a^+$ gives the same bound for $T$, hence also for
the original chain.

Two consequences follow from this tail estimate. Letting $m\to\infty$
gives $\mathbb P_x(T=\infty)=0$ for every $x$. Thus positive entry
probability from every outside state implies almost-sure entry from every
state; the converse is immediate. Also, $T=\sum_{n\ge 0}\mathbf 1_{\{T>n\}}$.
Taking expectations and grouping the nonnegative terms in blocks of $N$ gives
$\mathbb E_x T\le N\sum_{m\ge 0}(1-\delta)^m=N/\delta$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Exercise 5.2.6, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288), states the geometric tail estimate when the complement of the target is finite. Its positive-time convention agrees with $T$ outside $A$. [Exercise 5.2.11(ii)–(iii), p. 281](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=289), uses the time-zero convention and asks for the mean entry time as the solution of the exit-time equation, zero on $A$. This is the source for finiteness; the quantitative bound above is a deduction from the tail estimate.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Lemma 1.13, pp. 10–11, equations (1.17)–(1.18)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26). Its proof gives the uniform block estimate and tail-sum bound for a positive-time visit to a single state of a finite irreducible chain. Here it is applied to the modified chain, not to the original matrix.
