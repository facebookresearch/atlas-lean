# Single-agent APAL satisfiability is decidable

**Theorem (Ågotnes, van Ditmarsch and French; Balbiani et al.).** Fix a single agent and a countably infinite, effectively indexed stock of atoms. There is an algorithm deciding, given a formula of [APAL](../quantified-public-announcement-logics.md), whether it holds at some world of some S5 epistemic model.

**Proof.** Given $\varphi$, compute the epistemic formula $\varphi^\ast$ of [the reduction to epistemic logic](single-agent-apal-reduces-to-epistemic-logic.md). It holds at the same worlds of every S5 model as $\varphi$, so $\varphi$ is satisfiable exactly when $\varphi^\ast$ is. Then decide satisfiability of $\varphi^\ast$ with [the decision procedure for single-agent S5](../single-agent-s5-satisfiability-is-decidable.md).

## Depends on

- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Single-agent APAL reduces to epistemic logic](single-agent-apal-reduces-to-epistemic-logic.md)
- [Single-agent S5 satisfiability is decidable](../single-agent-s5-satisfiability-is-decidable.md)

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), doi:10.1007/s11225-016-9657-0; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), Theorem 6.4 and its proof, pp. 40–41: the single-agent case of APAL, obtained from the reduction to epistemic logic.
- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), §3.2, Proposition 18 (authors' copy p. 13).
