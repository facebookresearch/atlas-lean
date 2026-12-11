# Forest conjunctions of binary transducer atoms

Let $\Sigma$ be a finite alphabet. Give each vertex $x$ of a finite undirected forest a variable ranging over $\Sigma^*$. For each edge choose an order $(x,y)$ of its endpoints and one finite transducer defining a binary rational relation $R$; the edge contributes the atom $R(x,y)$. Also allow unary atoms $P(x)$ with $P$ given by a nondeterministic finite automaton, including multiple memberships on the same variable. The input is the conjunction of these atoms, with the automata and transducers given explicitly. A solution assigns a word to each variable so that all the membership and relation tests hold.

This is the forest case of the conjunctions in Lin and Barceló, §3.2: a binary atom is counted as an edge occurrence. There are no loops and there is at most one binary atom on any unordered pair, regardless of its orientation. The order and parentheses of the conjuncts are not part of the forest condition.

## Depends on

- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)
- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §§3.1–3.2, the atoms, their semantics and the variable graph preceding Proposition 2 (restricted here to one binary atom per forest edge).
- P. Barceló, D. Figueira and L. Libkin, [“Graph logics with rational relations”](https://doi.org/10.2168/LMCS-9(3:1)2013), *Logical Methods in Computer Science* 9(3:1), 2013, [full text](https://arxiv.org/abs/1304.4150v2), §6.2, the acyclic coordinate pattern preceding Theorem 6.7.
