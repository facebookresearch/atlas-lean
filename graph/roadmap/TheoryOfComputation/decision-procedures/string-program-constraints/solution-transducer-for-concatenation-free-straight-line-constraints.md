# The solution transducer for concatenation-free straight-line constraints

Let $\varphi$ be a concatenation-free straight-line string constraint ($\mathrm{SL}_r$): its assignments apply binary transducers, each output is assigned only once, and each input is a source variable or an earlier output. The regular constraint is a Boolean combination of regular-membership atoms. Fix an ordering $x_1,\ldots,x_m$ of its string variables.

An exponential-time algorithm constructs an $m$-track transducer $A=(\Gamma,Q,\delta,q_0,F)$ recognizing exactly the solution tuples in that order. Here $A$ is a nondeterministic finite automaton over $\Gamma=(\Sigma\cup\{\varepsilon\})^m$; the tuple of a run is obtained by concatenating its letters on each track, with $\varepsilon$ contributing the empty word. Each state has a description of polynomial size in $|\varphi|$. In polynomial space one can compute $q_0$, decide whether a string describes a state of $Q$, test membership in $F$ for a given state, and test $(q,\bar a,q')\in\delta$ for given states and a letter $\bar a\in\Gamma$.

## Depends on

- [Straight-line string constraints](straight-line-string-constraints.md)
- [Rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Normalizing Boolean regular constraints](normalizing-boolean-regular-constraints.md)
- [Synchronizing solution tuples along a forest](synchronizing-multiple-tapes-along-a-forest.md)

## Sources

- A. W. Lin and P. Barceló, [“String solving with word equations and transducers: towards a logic for analysing mutation XSS”](https://doi.org/10.1145/2837614.2837641), POPL 2016, pp. 123–136, [full version](https://arxiv.org/abs/1511.01633v1), Definition 4, §4.2.1 (the fragment $\mathrm{SL}_r$ and Step 1, simplification of regular constraints), and §5.1.3, Proposition 14 and the preceding definition of an $m$-track transducer.
