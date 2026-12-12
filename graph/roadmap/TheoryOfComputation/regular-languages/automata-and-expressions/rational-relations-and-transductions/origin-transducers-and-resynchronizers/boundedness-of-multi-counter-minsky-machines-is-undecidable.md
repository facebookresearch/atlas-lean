# Boundedness of multi-counter Minsky machines is undecidable

A multi-counter Minsky machine has finite control and finitely many counters over $\mathbb N$, all initially $0$, which its instructions may increment, decrement and test for zero. The machine is *bounded* if there is $k\in\mathbb N$ such that every counter in every finite computation from the initial configuration stays at most $k$. No algorithm decides whether a given multi-counter Minsky machine is bounded.

## Depends on

- [Counter-machine instructions](../../../../equivalence-of-models/counter-machines/counter-instr.md)
- [Counter-machine states](../../../../equivalence-of-models/counter-machines/counter-state.md)
- [Initial state of a counter machine](../../../../equivalence-of-models/counter-machines/counter-init.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): p. 69:11, the paragraph before Theorem 10, which identifies the boundedness problem for Minsky machines as undecidable. The precise problem is stated at the start of the proof of Theorem 13 in the extended version, arXiv:1906.08688v2.
