# Acyclic parenthesized conjunctions of binary transducer atoms

Fix a finite alphabet $\Sigma$. The atoms are $P(x)$, with $P$ given by a nondeterministic finite automaton, and $R(x,y)$, with $R$ given by a finite transducer. An assignment $\iota$ maps the variables to words in $\Sigma^*$; it satisfies the first atom if $\iota(x)\in P$ and the second if $(\iota(x),\iota(y))\in R$. A solution satisfies every atom.

Consider the positive, conjunctive, binary fragment of Holík et al.'s acyclic formulas. There are no word equations. The two variables in each rational atom must be distinct. At every conjunction $\psi\wedge\theta$ in the parenthesized formula, the sets of variables occurring in $\psi$ and $\theta$ must have at most one element in common. This condition tests the variables of the two whole subformulas, not just those of individual atoms.

## Depends on

- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)
- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §3.1 and Definition 3.1 (restricted here to conjunctions with binary rational atoms).
- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §3.1, Definitions 1–2 and the satisfaction clauses; §3.2, the conjunctions preceding Proposition 2.
