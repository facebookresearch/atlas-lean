# Finite-word model checking with a timed controller is decidable

The input consists of a finite discrete timed controller template $T_C$, a finite worker template $T$, and a specification $W$ of finite words over the worker's state and clock predicates. The specification may be given by a nondeterministic finite-word automaton or by a linear temporal formula interpreted on finite traces. There is an algorithm deciding whether every **finite worker execution word** belongs to $W$, for one controller and every finite number $n\geq1$ of workers. A worker word records just its own rendezvous and the global time steps; it is not a trace of the controller.

Aminof et al. transfer the finite-word decision procedure for controlled symmetric broadcast to timed networks. In the direction from timed networks to broadcast systems, the clocks are represented by finite clipped values. The reduction needs a threshold that accounts for the guard tests and preserves the given observations in both templates. It also needs preservation of local words from the possibly infinite clock-state templates to their finite clipped versions. Only an effective reduction, not a polynomial bound, is needed here.

## Depends on

- [Parameterized model checking of local executions](local-model-checking.md)
- [Discrete timed networks with rendezvous](timed-network.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Clipping clock values preserves local executions](clipping-clock-values.md)
- [Guard coverage for clock clipping](guard-coverage-for-clock-clipping.md)
- [Local execution preservation for infinite-state templates](local-executions-of-infinite-state-templates.md)
- [Verification through asymmetric broadcast](broadcast-model-checking-transfer.md)

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), Theorem 3.11(2), Definition 4.1, §4 footnote 6, Lemma 4.3, §4 (“Timed Networks with a Controller”), Theorem 4.6 and Corollary 4.7(2); §2.3 and Theorem 2.2 for finite-trace temporal specifications.
