# Global satisfiability over Γ₂ is decidable

**Lemma (Michaliszyn, Otop and Witkowski).** Let $\Gamma_2$ be the [universal frame sentence Γ₂](gamma-two-frame-condition.md). The [global satisfiability problem](../global-satisfiability-over-elementary-frames.md) $\mathcal K_{\Gamma_2}$-SAT for unimodal formulas, allowing infinite as well as finite nonempty models and with $\Gamma_2$ fixed, is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global satisfiability over Γ₂ is in APSPACE](gamma-two-sat-in-apspace.md)
- [Alternating space is contained in exponential deterministic time](../../../../TheoryOfComputation/complexity-classes/alternating-turing-machines/aspace-subset-dtime-exp.md)
- [Decidability by multi-tape machines](../../../../TheoryOfComputation/equivalence-of-models/multi-tape-machines-decide-only-recursive-predic/multi-tape-decidable.md)
- [Multi-tape machines decide no more than multi-stack machines](../../../../TheoryOfComputation/equivalence-of-models/multi-tape-machines-decide-only-recursive-predic/multi-tape-decidable-implies-tm2-decidab.md)

## Expansion

Link a settled machine-model conversion from a language decided by a deterministic Turing machine in $\mathrm{ExpTime}$ (under Krötzsch's left-bounded single-tape model with accepting and rejecting states over a binary encoding of unimodal formulas) to a Boolean multi-tape decider in the sense of [decidability by multi-tape machines](../../../../TheoryOfComputation/equivalence-of-models/multi-tape-machines-decide-only-recursive-predic/multi-tape-decidable.md) on the least-significant-bit-first binary encoding of a primcodable type (or directly to a single-tape decider via [equivalence with multi-stack decidability](../../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-tm2-decidable.md)).

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in arXiv:1210.2481v1, <https://arxiv.org/abs/1210.2481v1>, with the same pagination: §5.3, Lemma 11 (pp. 152–153).
