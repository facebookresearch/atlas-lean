# Rendezvous networks with asymmetric broadcast

A rendezvous network with asymmetric broadcast (RBA-system) uses $n\geq1$ copies of the same finite-state process template. Each process starts in an initial state, and its state is labeled by a subset of a finite set $AP$ of atomic propositions. A rendezvous on $a$ still needs distinct processes taking the roles $a_1,\ldots,a_k$; only those processes move.

Instead of a single symmetric broadcast letter, the template has a finite set of broadcast actions disjoint from its rendezvous actions. Each broadcast action $h$ has a send label and a receive label. Every state must enable **reception** of every $h$; it need not enable sending. In a broadcast on $h$, exactly one process takes an $h$-send edge, and every other process takes an $h$-receive edge in that same step. For $n=1$ the sole process is the sender. The number of copies is fixed on a run and ranges over all positive integers in the parameterized system.

## Depends on

- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §3.5, pp. 27:13–14 (RBA-templates and their global transitions).
