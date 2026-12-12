# Transferring complexity bounds to controller-free timed networks

For networks of identical processes **without** a controller, the finite-word and infinite-word verification questions have different bounds. For finite RB-templates the finite-word problem is PSPACE-complete for either nondeterministic finite-word automata or finite-trace LTL; Theorem 3.7 gives this for combined, program and specification complexity. Theorem 3.9 gives an exponential-time upper bound for Büchi or LTL specifications of infinite words.

Theorem 4.5 concerns transferring bounds in both directions between these RB problems and the discrete timed problems. An expansion should account for the encoding of each template and of the specification, including the number of clocks, the unary clock constants, and the size of the finite representation used in the reduction. Distinguish a decision procedure on an effectively finite template from a bound in the size of the original timed input. In program complexity the specification is fixed; in specification complexity the template is fixed.

## Depends on

- [Discrete timed networks with rendezvous](timed-network.md)
- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Parameterized model checking of local executions](local-model-checking.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Clipping clock values preserves local executions](clipping-clock-values.md)
- [Guard coverage for clock clipping](guard-coverage-for-clock-clipping.md)
- [Word projection in the one-clock broadcast encoding](one-clock-broadcast-encoding.md)
- [Specifications on the marked positions of an execution](marker-specifications.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §3.4 (complexity measures), Theorems 3.7 and 3.9, Definition 4.1 and footnote 4, Lemmas 4.3–4.4 and Theorem 4.5; §§5–6 (the RB decision procedures).
