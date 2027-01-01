# Word equations with visibly pushdown constraints are undecidable

Visibly pushdown constraints subsume regular and length constraints, yet have decidable emptiness and are closed under intersection.

A *pushdown alphabet* is a triple $\widetilde\Sigma = (\Sigma_c, \Sigma_i, \Sigma_r)$ of pairwise disjoint finite sets of call, internal and return letters, with $\Sigma = \Sigma_c \cup \Sigma_i \cup \Sigma_r$. A visibly pushdown automaton over $\widetilde\Sigma$ pushes a stack symbol on every call, pops on every return (reading an empty stack without popping), and leaves the stack unchanged on every internal letter; acceptance is by final state, with no condition on the final stack.

There is no algorithm that decides the following problem. An instance gives a finite pushdown alphabet $\widetilde\Sigma$, one word equation $E$ over its underlying alphabet $\Sigma$, and, for every variable $x$ occurring in $E$, one visibly pushdown automaton over the same $\widetilde\Sigma$ accepting a language $L_x$. The question is whether $E$ has a solution $h$, mapping variables to possibly empty words in $\Sigma^*$, such that $h(x) \in L_x$ for every variable $x$.

The pushdown alphabet is part of the input instance; the theorem does not assert undecidability for every fixed partition. When every letter is internal, the visibly pushdown constraints are ordinary regular constraints and the corresponding satisfiability problem is decidable.

## Depends on

- [Word equations with length and regular constraints](length-and-regular-constraints.md)
- [Visibly pushdown automata and visibly pushdown languages](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/visibly-pushdown-automata.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [The halting problem is recognizable by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [Recursively enumerable languages are exactly those expressible with visibly pushdown constraints](recursively-enumerable-languages-expressible-with-visibly-pushdown-constraints.md)
- [Systems of word equations over at least two letters reduce to one equation](../word-equation-algorithms/satisfiability/system-of-word-equations-to-one-equation.md)
- [Closure properties of visibly pushdown languages](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/closure-properties-of-visibly-pushdown-languages.md)
- [The halting problem is undecidable by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Expansion

Fix an input for the halting problem and take the language of codes whose computations halt on that input. It is recognizable but not decidable. By the expressibility theorem above, a conjunction $\psi$ of word equations and visibly pushdown constraints has a distinguished variable $x$ whose possible values are exactly that language. For a code word $w$, satisfiability of $\psi \land x = w$ therefore decides membership, so satisfiability is undecidable. Replace the system of word equations by one equation over the extended alphabet, and combine all constraints on each variable by intersection of visibly pushdown languages over their common pushdown alphabet. This yields one word equation and one visibly pushdown constraint per variable, as in the statement.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Section 2.3 (pushdown alphabets, visibly pushdown automata and the common partition), Definition 5 (expressibility), Definition 8 (WE + VPL syntax), Lemma 3 (reducing a system to one equation), Lemma 9 (regular and length constraints as visibly pushdown constraints, pp. 349–350), Theorem 5 (expressibility of recursively enumerable languages), Corollary 6 (the undecidability statement, including the one-equation and one-constraint-per-variable form), and Section 1 (decidability with regular constraints).
