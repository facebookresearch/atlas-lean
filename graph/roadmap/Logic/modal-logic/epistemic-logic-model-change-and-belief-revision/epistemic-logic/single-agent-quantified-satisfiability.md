# Single-agent quantified announcement satisfiability is decidable

**Theorem (Ågotnes, van Ditmarsch and French).** Fix a single agent and a countably infinite, effectively indexed stock of atoms. For each of the [logics APAL, GAL and CAL](quantified-public-announcement-logics.md), there is an algorithm deciding, given a formula of that language, whether it holds at some world of some S5 epistemic model. Here S5 means that the sole accessibility relation is an equivalence, and models are not restricted to finite world sets.

**Proof.** For APAL this is [single-agent APAL satisfiability is decidable](single-agent-quantified-satisfiability-proof/single-agent-apal-satisfiability-is-decidable.md). For GAL and CAL it is [single-agent GAL and CAL satisfiability is decidable](single-agent-quantified-satisfiability-proof/single-agent-gal-and-cal-satisfiability-is-decidable.md).

## Depends on

- [Arbitrary, group and coalition announcement logics](quantified-public-announcement-logics.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Single-agent APAL satisfiability is decidable](single-agent-quantified-satisfiability-proof/single-agent-apal-satisfiability-is-decidable.md)
- [Single-agent GAL and CAL satisfiability is decidable](single-agent-quantified-satisfiability-proof/single-agent-gal-and-cal-satisfiability-is-decidable.md)

## Remarks

The source states the single-agent case as the last sentence of its Theorem 6.4 and proves it only for APAL, by citing Balbiani et al.'s Proposition 18; for GAL and CAL it says the single-agent fragments are handled in the same way, without a proof. The [steps of the proof](single-agent-quantified-satisfiability-proof/README.md) follow that split.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §2, pp. 8–12 (the announcement semantics), and Theorem 6.4 and its proof, pp. 40–41 (the single-agent case).
- P. Balbiani et al., *'Knowable' as 'known after an announcement'*, Review of Symbolic Logic 1(3), 305–334 (2008), <https://doi.org/10.1017/S1755020308080210>; [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), §3.2, pp. 12–13, Proposition 18 (single-agent APAL eliminates to epistemic logic).
