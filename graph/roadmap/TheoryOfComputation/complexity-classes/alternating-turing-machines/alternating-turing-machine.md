# Alternating Turing machine and acceptance

An *alternating Turing machine* (ATM) is a tuple $\mathcal M = (Q, \Sigma, \Gamma, \delta, q_0)$ consisting of a finite set of states $Q$ partitioned into disjoint sets of *existential states* $Q_\exists$ and *universal states* $Q_\forall$, a finite input alphabet $\Sigma$, a finite tape alphabet $\Gamma$, an initial state $q_0 \in Q$, and a nondeterministic transition function $\delta : Q \times \Gamma \to \mathcal P(Q \times \Gamma \times \{L, R\})$, where $\mathcal P$ denotes the power set.

Configurations consist of the tape contents, control state, and head position, with possible one-step transitions between configurations defined as for nondeterministic Turing machines. A configuration is *existential* or *universal* according to whether its state lies in $Q_\exists$ or $Q_\forall$.

The set of *accepting configurations* of $\mathcal M$ is the least set of configurations $C$ satisfying either of the following conditions:

- $C$ is existential and at least one successor configuration of $C$ is accepting;
- $C$ is universal and every successor configuration of $C$ is accepting.

In particular, an existential configuration with no successor configurations is rejecting, a universal configuration with no successor configurations is accepting, and infinite runs alone never make a configuration accepting. The machine $\mathcal M$ *accepts* a word $w \in \Sigma^*$ when the start configuration on $w$ is accepting.

## Depends on

None.

## Proof depends on

None.

## Sources

- Markus Krötzsch, *Complexity Theory*, Lecture 16: Alternation, TU Dresden, lecture slides of 9 December 2019, <https://iccl.inf.tu-dresden.de/w/images/c/cb/CT2019-Lecture-16-print.pdf>: Definition 16.1 (slide 6) and Definition 16.2 with Notes 1–2 (slide 7).
