# Word equations with visibly pushdown constraints are undecidable

A *pushdown alphabet* is a triple $\widetilde\Sigma = (\Sigma_c, \Sigma_i, \Sigma_r)$ of pairwise disjoint finite sets of call, internal and return letters. A visibly pushdown automaton over $\widetilde\Sigma$ pushes a stack symbol on every call, pops on every return (reading an empty stack without popping), and leaves the stack unchanged on every internal letter; acceptance is by final state, with no condition on the final stack.

There is no algorithm that decides the following problem. An instance gives a finite pushdown alphabet $\widetilde\Sigma$, one word equation $E$ over its underlying alphabet $\Sigma$, and, for every variable $x$ occurring in $E$, one visibly pushdown automaton over the same $\widetilde\Sigma$ accepting a language $L_x$. The question is whether $E$ has a solution $h$, mapping variables to possibly empty words in $\Sigma^*$, such that $h(x) \in L_x$ for every variable $x$.

The pushdown alphabet is part of the input instance; the theorem does not assert undecidability for every fixed partition. When every letter is internal, the visibly pushdown constraints are ordinary regular constraints and the corresponding satisfiability problem is decidable.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Visibly pushdown automata and visibly pushdown languages](../../context-free-languages/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Recursively enumerable languages are exactly those expressible with visibly pushdown constraints](recursively-enumerable-languages-expressible-with-visibly-pushdown-constraints.md)
- [Closure properties of visibly pushdown languages](../../context-free-languages/visibly-pushdown-languages/closure-properties-of-visibly-pushdown-languages.md)
- [Systems of word equations over at least two letters reduce to one equation](../word-equation-algorithms/satisfiability/system-of-word-equations-to-one-equation.md)
- [The halting problem is recognizable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2.3 and Definition 8 (pushdown alphabets and visibly pushdown automata), Lemma 3 (reducing a system to one equation), Theorem 5 (expressibility of recursively enumerable languages), Corollary 6 (the undecidability statement, including the one-equation and one-constraint-per-variable form), Remark 6 (only conjunctions are needed), and Section 1 (decidability with regular constraints).
