# Splitting an accepting automaton run along word pieces

A regular membership test on a concatenation is a disjunction over boundary states of conjunctions of tests on the pieces. Each disjunct uses just one initial-to-final chain of states.

Let $P$ be a nondeterministic finite automaton over a finite alphabet $\Sigma$, with a designated initial state, a set of final states, and letter-labelled transitions. For states $a,b$ write $P_{[a,b]}$ for the same transitions with initial state $a$ and sole final state $b$. Fix words $w_1,\ldots,w_k\in\Sigma^*$ with $k\ge 1$. The word $w_1\cdots w_k$ belongs to $L(P)$ if and only if there exist states $q_0,\ldots,q_k$, with $q_0$ initial and $q_k$ final, such that $w_i\in L(P_{[q_{i-1},q_i]})$ for every $i$. Cut an accepting path after each cumulative piece length; conversely concatenate the subpaths. The pieces need not be nonempty: $w_i=\varepsilon$ requires $q_i=q_{i-1}$ and a length-zero path in this letter-labelled model. One may omit state sequences with an unreachable consecutive pair; reachability here includes length-zero paths.

For the copy variables of $y$, substitute their assigned values for the pieces. A constraint with an unavailable state sequence (for example, no final state) has no successful branch; it is not treated as a vacuous conjunction.

## Depends on

- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 2 (NFA runs and the changed start and final states); Section 4.2.1, Step 2, definition of the split regular constraint; appendix proof of Lemma 8.
