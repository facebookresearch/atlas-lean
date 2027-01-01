# Single-agent GAL and CAL satisfiability is decidable

**Theorem (Ågotnes, van Ditmarsch and French).** Fix a single agent and a countably infinite, effectively indexed stock of atoms. For each of [GAL and CAL](../quantified-public-announcement-logics.md), there is an algorithm deciding, given a formula of that language, whether it holds at some world of some S5 epistemic model.

## Depends on

- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

The source asserts this case in Theorem 6.4 and says only that the single-agent fragments of GAL and CAL are handled in the same way as APAL, without giving a proof. An expansion needs a source that eliminates the group and coalition operators for one agent, effectively and under nesting, and then uses [single-agent S5 satisfiability](../single-agent-s5-satisfiability-is-decidable.md).

The likely argument is as follows. For GAL, any true knowledge announcement by the sole agent leaves the equivalence class of the current world unchanged. For CAL the only coalitions are the singleton and the empty coalition, so a truthful joint announcement of the agents' knowledge also leaves that class unchanged. False announcement guards impose no condition, and true ones evaluate the postcondition on an unchanged class. The group and coalition operators should therefore reduce to public announcement logic and then, by [announcement elimination](../public-announcement-logic/announcement-elimination.md), to epistemic logic.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), doi:10.1007/s11225-016-9657-0; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Theorem 6.4 and its proof, pp. 40–41 (the single-agent GAL and CAL cases, asserted without proof).
