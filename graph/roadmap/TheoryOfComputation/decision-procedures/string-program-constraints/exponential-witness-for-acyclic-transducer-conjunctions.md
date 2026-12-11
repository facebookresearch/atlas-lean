# Exponential witness bound for acyclic transducer conjunctions

There is a polynomial $p$ such that if an acyclic conjunction $\varphi$ of regular-membership and binary transducer atoms has a solution, it has one assignment $\iota$ with

$$
|\iota(x)|\leq 2^{p(|\varphi|)}\qquad\text{for every variable }x\text{ of }\varphi.
$$

The size $|\varphi|$ includes the given automata and transducers. The bound concerns a single simultaneous solution, not a separately chosen word for each membership.

## Depends on

- [Acyclic conjunctions of binary transducer constraints](acyclic-binary-transducer-conjunctions.md)

## Proof depends on

- [Synchronizing solution tuples along a forest](synchronizing-multiple-tapes-along-a-forest.md)

## Sources

- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §3.2, Proposition 2, second sentence; §4.2.2, use of the bounded model property.
- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), Definition 3.1 (the acyclicity convention for positive conjunctive inputs).
