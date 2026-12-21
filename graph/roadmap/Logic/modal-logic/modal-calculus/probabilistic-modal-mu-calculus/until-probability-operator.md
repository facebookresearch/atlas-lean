# The until probability operator

Let $M$ be a countable [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) on $S$ with finitely many positive-probability successors $R(s)=\{t:P(s,t)>0\}$ at each $s$. For sets $A,B\subseteq S$, write $\chi_C$ for the $0$–$1$ indicator of a set $C$. Define $F_{A,B}:[0,1]^S\to[0,1]^S$ on the pointwise order by

$$(F_{A,B}f)(s)=\chi_B(s)+\chi_{A\setminus B}(s)\sum_{t\in R(s)}P(s,t)f(t).$$

The operator is monotone. It gives $1$ on $B$ (including $A\cap B$), $0$ off $A\cup B$, and a one-step expectation on $A\setminus B$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)

## Sources

- I. Tkachev and A. Abate, “Characterization and computation of infinite-horizon specifications over Markov processes”, *Theoretical Computer Science* 515 (2014), pp. 1–18, [doi:10.1016/j.tcs.2013.09.032](https://doi.org/10.1016/j.tcs.2013.09.032). In the [authors’ copy](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf): §2.1, p. 3 (stochastic kernel); §3.1, pp. 6–7, the operator $\mathcal{I}_{A\setminus B}$ and equations (3.2)–(3.3) (with the transition integral written as a sum on the discrete space).
- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, p. 212 (countable states and finite successor sets); §3, p. 214, and §3.2, p. 215 (the denotation of the fixed-point body in the until and weak-until translations).
