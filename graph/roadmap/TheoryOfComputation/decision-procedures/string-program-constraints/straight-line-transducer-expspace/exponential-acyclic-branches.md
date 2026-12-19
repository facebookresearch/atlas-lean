# Exponentially sized acyclic branches for full straight-line constraints

A straight-line constraint with concatenation, rational transducers and Boolean regular tests can be reduced to a choice of an acyclic conjunction. One choice has at most singly exponential written size, and the projection back to the original variables by concatenating the copies preserves exactly the satisfying assignments.

Let $\varphi=\chi\wedge\psi$ be an explicitly written straight-line constraint over a finite alphabet $\Sigma$, with relational assignments $\chi$ and a Boolean combination $\psi$ of memberships $P(x)$ given by NFAs. There is an implicitly specified family of acyclic conjunctions on the copy variables, each with only positive regular memberships and binary transducer atoms. For every assignment $\iota$ of words to the variables of $\varphi$, $\iota$ satisfies $\varphi$ if and only if some conjunction in the family has a satisfying copy assignment $\eta$ whose reassembly is $\iota$: for each original variable $x$, $\iota(x)=\eta(x(1))\cdots\eta(x(d_x))$. The family can be empty. There is a fixed polynomial $p$ such that each selected conjunction has written size at most $2^{p(|\varphi|)}$ and can be generated in nondeterministic exponential time in $|\varphi|$.

First choose a truth valuation of the distinct atoms of $\psi$ making it true. The signed literals of one valuation form a list of polynomial written size before expanding the automata. Keep $\chi$ unchanged and normalize that list to one positive test per original variable: determinize each negative NFA by subsets, including the empty subset, then take the [complement language](../../encoded-finite-automata/mem-language-compl.md); simply flipping final states in an NFA does not complement its language. Intersect multiple tests on the same variable by the coordinatewise product, as in the [DFA product construction](../../decision-procedures-for-finite-automata/symm-diff.md), using acceptance in all coordinates for intersection. For a variable without tests, use $\Sigma^*$. This normalization of a single list takes exponential time and its expanded automata have at most exponential size. Satisfaction of one list by a word assignment means that each of its actual membership truth values agrees with the chosen valuation.

Then apply the assignment-preserving copy translation and choose one compatible state chain per local disjunction. Each resulting conjunction is a forest of binary atom occurrences. Its size is at most the copy dimension times a polynomial in the normalized input size, so exponential normalization and exponential copy dimension still give singly exponential size. The two choices are existential: neither the disjunction of all Boolean valuations nor the disjunction of all state chains has to be materialized. The size estimate is for a selected conjunction, not for the entire family written out.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)

## Proof depends on

- [The complement DFA accepts the complement language](../../encoded-finite-automata/mem-language-compl.md)
- [The copy translation preserves assignments after reassembly](assignment-preserving-copy-translation.md)
- [Each chosen copy branch is an acyclic conjunction](acyclic-copy-branches.md)
- [Exponential bound on the copy dimension](exponential-copy-dimension-bound.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Step 1 (the signed lists, formula (1), and the universal language for an unconstrained variable), Step 2 and Lemma 8 (preserving assignments under reassembly), Step 3 and Lemma 9 (choosing a forest conjunction), Section 4.2.2 (the size bound), and Section 5.1.1 (the nondeterministic exponential-time translation of the same string part).
