# Single-agent quantified announcement satisfiability is decidable

**Theorem (Ågotnes, van Ditmarsch and French).** Fix a single agent and a countably infinite, effectively indexed stock of atoms. For each of the [logics APAL, GAL and CAL](quantified-public-announcement-logics.md), there is an algorithm deciding, given a formula of that language, whether it holds at some world of some S5 epistemic model. Here S5 means that the sole accessibility relation is an equivalence, and models are not restricted to finite world sets.

## Depends on

- [Arbitrary, group and coalition announcement logics](quantified-public-announcement-logics.md)
- [Epistemic models](model.md)
- [Is S5](is-s5.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Announcement elimination](public-announcement-logic/announcement-elimination.md)

## Expansion

The proof eliminates the quantified modalities and uses decidability of ordinary single-agent S5 satisfiability. For APAL, Balbiani et al. put the scope of each innermost quantifier into a single-agent S5 normal form, then eliminate the quantifier clause by clause. For GAL, any true knowledge announcement by the sole agent leaves the entire equivalence class of the current world unchanged. For CAL the only coalitions are the singleton and the empty coalition, so a truthful joint announcement of the agents' knowledge also leaves that class unchanged. False announcement guards impose no condition; true ones evaluate the postcondition on an unchanged class. An expansion should give an effective elimination valid under nesting, and link the base S5 decision procedure.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §2, pp. 8–12 (the announcement semantics), and Theorem 6.4 and its proof, pp. 40–41 (the single-agent case).
- P. Balbiani et al., *'Knowable' as 'known after an announcement'*, Review of Symbolic Logic 1(3), 305–334 (2008), <https://doi.org/10.1017/S1755020308080210>; [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), §3.2, pp. 12–13, Proposition 18 (single-agent APAL eliminates to epistemic logic).
