# Two-counter stability from zero counters is undecidable

There is no algorithm that takes a deterministic two-counter machine with a finite zero-test table and a designated starting control state $s$, and always decides whether its computation from $(s,0,0)$ is stable. Here stability means that each of the two counter values has a finite bound over that computation.

## Depends on

- [Stability of a two-counter computation](two-counter-stability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal (undecidability of halting)](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [From two-counter halting to bounded counters](halting-to-counter-boundedness.md)

## Sources

- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §3.2, the undecidability statement for $(s_1,0,0)$ immediately before Definition 2; see §3.1, Theorem 2 for halting.
