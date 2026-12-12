# Two-counter stability from zero counters is undecidable

An instance consists of a deterministic two-counter machine with finite control set $S$ and zero-test table, a starting state $s\in S$, and a designated halting configuration $h=(s^*,z_1^*,z_2^*)\in S\times\mathbb N^2$. The run starts at $(s,0,0)$ and stops the first time an update reaches $h$ (a return if $h=(s,0,0)$).

There is no algorithm that always decides whether both counters stay bounded on this run. If the run halts after $T$ updates, the bounds range over times $0,\ldots,T$, including the initial and halting configurations. If the run never halts, the bounds range over all $t\in\mathbb N$.

## Depends on

- [Stability of a two-counter computation](two-counter-stability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal (undecidability of halting)](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [From two-counter halting to bounded counters](halting-to-counter-boundedness.md)

## Sources

- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §3.2, the undecidability statement for $(s_1,0,0)$ immediately before Definition 2; see §3.1, p. 9, for the designated halting configuration and Theorem 2.
- D. Gamarnik, [*Mathematics of Operations Research* 32 (2007), 257–265](https://doi.org/10.1287/moor.1060.0247), read in [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §5, p. 8, for the return convention when the start and target coincide.
