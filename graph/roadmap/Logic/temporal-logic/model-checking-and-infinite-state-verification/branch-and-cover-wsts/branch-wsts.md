# Branch-well-structured transition systems

An ordered labelled transition system $(X,\Sigma,\to,\le,x_0)$ has states $X$, labels $\Sigma$, transitions $x\xrightarrow{a}y$ for $a\in\Sigma$, a quasi-order $\le$ on $X$ and an initial state $x_0\in X$. Write $x\xrightarrow{\sigma}y$ for a finite run with label word $\sigma\in\Sigma^*$, allowing the empty run, and $x\to^* y$ for reachability by some such run.

A *branch-WSTS* is a [finitely branching](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md), branch-monotone, branch-wqo system. The two branch conditions are:

- *Branch-wqo:* on every run from $x_0$, the set of states visited is finite or well-quasi-ordered by $\le$.
- *Branch-monotony:* for all $x,x'\in X$ and $\sigma\in\Sigma^*$, if $x\xrightarrow{\sigma}x'$ and $x\le x'$, then $x'\xrightarrow{\sigma}y$ and $x'\le y$ for some $y\in X$. The quantifier over $x$ is not restricted to reachable states.

The system is *branch-effective* if the order and the transition relation are decidable and the finite set of successors of each state is computable. *Strong monotony* means that whenever $x\le y$ and $x\xrightarrow{a}x'$, there is a step $y\xrightarrow{a}y'$ with $x'\le y'$.

A state $t$ is *coverable from* $s$ if $s\to^* u$ for some $u\ge t$. In $x_0$-coverability the start is $x_0$. The system is *bounded* if $\{u\in X:x_0\to^*u\}$ is finite.

## Depends on

- [Well-structured transition systems](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)
- [Strong compatibility of a step relation](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/strongly-compatible.md)
- [Finite branching](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md)
- [Covering](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/can-cover.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Definitions 2.5, 3.1, 3.5, 3.8, 3.12 and 5.8, Proposition 3.16 and Theorem 5.2.
