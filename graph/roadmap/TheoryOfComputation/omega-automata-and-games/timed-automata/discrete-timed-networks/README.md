# Parameterized model checking of discrete timed networks

Discrete timed networks run arbitrarily many identical finite-state processes, each with clocks that take values in $\mathbb N$ and guard its transitions; processes synchronize by rendezvous, and a time step advances every clock at once. Aminof, Rubin, Spegni and Zuleger view a time step as a broadcast that all processes take together and so model timed networks by rendezvous–broadcast systems (RB-systems), finite processes that synchronize by rendezvous and by such symmetric broadcasts. With a distinguished controller process, RB-systems and systems with an asymmetric broadcast, which one process sends and all others receive, can simulate each other. With a controller, parameterized model checking of timed networks is undecidable for specifications of infinite executions (Corollary 4.7, p. 27:24).

- [Rendezvous–broadcast systems](rb-systems.md)
- [The parameterized model-checking problem for rendezvous–broadcast systems](parameterized-model-checking-problem.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)
- [Electing a controller by an asymmetric broadcast](electing-a-controller-by-an-asymmetric-broadcast.md)
- [A controller and asymmetric broadcast are equally powerful](controller-and-asymmetric-broadcast-are-equivalent.md)
- [Parameterized model checking of asymmetric-broadcast systems](asymmetric-broadcast-model-checking.md)
- [Parameterized model checking of rendezvous–broadcast systems with a controller](controller-model-checking.md)
- [Discrete timed networks](discrete-timed-networks.md)
- [Timed networks with a controller reduce to rendezvous–broadcast systems with a controller, and back](timed-networks-and-rb-systems-with-a-controller.md)
- [Parameterized model checking of discrete timed networks with a controller is undecidable](controller-model-checking-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. Without a controller, the [PMCP](parameterized-model-checking-problem.md) for RB-systems, and for timed networks with the constants of clock predicates written in unary, is PSPACE-complete for specifications of finite executions and decidable in exponential time for specifications of infinite executions (Theorems 3.7 and 3.9, p. 27:13, and Theorem 4.5, p. 27:24, with Definition 4.1 and its footnote, p. 27:19). Without a controller the inter-reducibility with asymmetric broadcast fails (§1, p. 27:3). The infinite executions of an RB-system need not form an ω-regular set (Lemma 3.8, p. 27:13), and Büchi automata with one counter whose runs must also keep the counter bounded recognize them (Theorem 6.6, announced on p. 27:13; §2.2, pp. 27:7–27:8). A controller adds no power to asymmetric-broadcast systems (§3.5, p. 27:14).

## Related topics

- [Parameterized verification](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/parameterized-verification/README.md): other systems of arbitrarily many copies of one finite-state process, among them rendez-vous protocols with non-blocking semantics.
- [Broadcast networks](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/broadcast-networks/README.md): broadcast protocols, in which one process sends and every process able to receive does, and the undecidability of their liveness questions.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers. The source leaves the complexity with binary constants open (p. 27:21).
