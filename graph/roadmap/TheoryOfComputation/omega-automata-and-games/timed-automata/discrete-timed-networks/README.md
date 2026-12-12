# Discrete timed networks

A fixed network has finitely many processes; the parameterized problem asks about every finite population. The observed word belongs to one ordinary process, even when a distinguished controller participates in the network. Only steps involving that process are visible.

Aminof, Rubin, Spegni and Zuleger distinguish finite from infinite observations. With a controller, their Corollary 4.7 gives decidability for finite-word automata or finite-trace LTL, and undecidability for Büchi automata or LTL on infinite words. The proof passes through rendezvous networks with symmetric broadcast and, via marked local words, systems with an asymmetric sender. The marked-position specification problem below tracks the infinite-LTL part of this argument separately from Büchi acceptance.

The authors state polynomial-time reductions **in both directions** between timed and symmetric-broadcast model checking: Theorem 4.5 without a controller, and Theorem 4.6 with one controller on each side. These are claims about verification problems with specifications, not equality of the unfiltered execution languages.

Without a controller, the authors report PSPACE-completeness for finite words and an exponential-time upper bound for infinite words under their unary clock-constant convention. The last page separates the bounds for explicit broadcast templates from the size analysis needed to transfer them to timed inputs.

## Models and observations

- [Discrete timed networks with rendezvous](timed-network.md)
- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Rendezvous networks with asymmetric broadcast](asymmetric-broadcast.md)
- [Local execution words of network processes](local-execution-words.md)
- [Parameterized model checking of local executions](local-model-checking.md)

## Comparing broadcasts and clocks

- [Mutual simulation preserves local execution words](simulation-and-local-executions.md)
- [Clipping clock values preserves local executions](clipping-clock-values.md)
- [Guard coverage for clock clipping](guard-coverage-for-clock-clipping.md)
- [Local execution preservation for infinite-state templates](local-executions-of-infinite-state-templates.md)
- [Word projection in the one-clock broadcast encoding](one-clock-broadcast-encoding.md)
- [Specifications on the marked positions of an execution](marker-specifications.md)
- [Verification through asymmetric broadcast](broadcast-model-checking-transfer.md)

## Decision problems

- [Finite-word model checking with a timed controller is decidable](finite-words-with-a-controller.md)
- [Büchi model checking with a timed controller is undecidable](buchi-words-with-a-controller.md)
- [Transferring complexity bounds to controller-free timed networks](controller-free-complexity.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §§3–6, particularly Theorems 3.7, 3.9–3.11, 4.5–4.6 and Corollary 4.7.
- J. Esparza, A. Finkel and R. Mayr, “On the Verification of Broadcast Protocols”, *LICS 1999*, pp. 352–359, [DOI](https://doi.org/10.1109/LICS.1999.782630); broadcast safety and liveness, as cited in §3.5 of Aminof et al.
