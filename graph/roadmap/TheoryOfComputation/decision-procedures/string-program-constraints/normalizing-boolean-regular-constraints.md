# Normalizing Boolean regular constraints

This node covers Step 1 of Lin and Barceló’s decision procedure. Its input is a Boolean combination $\psi$ of memberships $P(x)$ given by nondeterministic finite automata. The target is an equivalent disjunction of conjunctions of positive memberships, with one automaton per variable in each disjunct. For a fixed order of the variables, each such conjunction describes a product of languages; the disjunction describes their union.

## Expansion

Track the two costs separately. Step 1 enumerates satisfying Boolean assignments to the membership atoms in polynomial space and exponential time; each resulting conjunction of signed literals has length linear in $|\psi|$ before expanding its automata. Determinize the NFA of each negative literal before complementing it: an $n$-state NFA gives at most $2^n$ subset states. Use a product for intersections of tests on the same variable. The source gives exponential time for this automata construction; it does not bound the expanded automata by the length of the literal list. A variable not otherwise constrained in a disjunct can be assigned the universal language.

## Depends on

- [String constraints with concatenation and transducers](string-constraints-with-concatenation-and-transducers.md)
- [Encoded NFA](../encoded-finite-automata/encoded-nfa.md)

## Proof depends on

- [Synchronizing two finite transducers on at most one shared variable](synchronizing-two-finite-transducers.md)
- [Determinizing the automata of negative membership tests](determinizing-the-automata-of-negative-membership-tests.md)
- [The complement DFA accepts the complement language](../encoded-finite-automata/mem-language-compl.md)

## Sources

- M. Y. Vardi, “An automata-theoretic approach to linear temporal logic”, LNCS 1043, Springer, 1996, [author’s version](https://www.cs.rice.edu/~vardi/papers/banff94rj.pdf), §2.1, Propositions 3–4 and the following paragraph (determinization before complementation and the state bound).
- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), §4.2.1, Step 1, “simplification of regular constraints”, formula (1) and the paragraph following it.
