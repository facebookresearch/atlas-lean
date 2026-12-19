# Total deterministic two-counter deciders

Consider a [deterministic two-register program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) $M$ with finite control $Q$, start state $q_0$ and distinct accepting and rejecting states $q_{\mathrm{acc}},q_{\mathrm{rej}}$. These two states have no instruction. Every other state has exactly one instruction, operating on one of the two natural-number counters. It either increments that counter and jumps, or decrements it and jumps if it is positive and takes a zero branch without changing it otherwise. The other counter stays unchanged.

On input $k\in\mathbb N$ the run starts at $(q_0,k,0)$. Acceptance means reaching $(q_{\mathrm{acc}},0,0)$ and rejection means reaching $(q_{\mathrm{rej}},0,0)$ in finitely many steps. Merely reaching a halting state with a nonzero counter does not count. The machine is **total** if it accepts or rejects every $k\in\mathbb N$. Write $L(M)$ for the set of accepted inputs.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §7, p. 20:23 (deterministic two-counter machines and totality).
