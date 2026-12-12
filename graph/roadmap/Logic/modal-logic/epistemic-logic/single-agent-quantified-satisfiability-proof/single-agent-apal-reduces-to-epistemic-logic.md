# Single-agent APAL reduces to epistemic logic

With one agent, the arbitrary announcement operator can be eliminated: every APAL formula is equivalent to an epistemic formula, and the equivalent formula is computed by a recursive procedure.

**Theorem (Balbiani et al.).** Let the set of agents be $\{a\}$. For every formula $\varphi$ of [APAL](../quantified-public-announcement-logics.md) one can compute an epistemic formula $\varphi^\ast$, built from atoms, $\neg$, $\wedge$ and $K_a$ only, such that $\varphi$ and $\varphi^\ast$ hold at the same worlds of every S5 epistemic model.

**Proof.** By induction on the number of occurrences of $\Box$.

- First remove the public announcements inside an innermost $\Box\psi$: $\psi$ contains no $\Box$, so by [announcement elimination](../public-announcement-logic/announcement-elimination.md) it is equivalent to an epistemic formula.
- Put that epistemic formula in the [single-agent S5 normal form](../single-agent-s5-normal-form.md): a conjunction of disjunctions $\chi \vee \hat K_a\chi_0 \vee K_a\chi_1 \vee \dots \vee K_a\chi_n$ with propositional $\chi, \chi_0, \dots, \chi_n$.
- [$\Box$ distributes over the conjunction](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-distributes-over-conjunction.md).
- Each conjunct $\Box(\chi \vee \hat K_a\chi_0 \vee K_a\chi_1 \vee \dots \vee K_a\chi_n)$ becomes $\chi \vee \Box(\hat K_a\chi_0 \vee K_a\chi_1 \vee \dots \vee K_a\chi_n)$ by [the boolean-disjunct law](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-over-a-boolean-disjunct.md), and then $(\chi \vee \chi_0) \vee K_a(\chi_0 \vee \chi_1) \vee \dots \vee K_a(\chi_0 \vee \chi_n)$ by [the normal-form-disjunct law](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-of-a-normal-form-disjunct.md).

This removes one occurrence of $\Box$, and replacing a subformula by an equivalent one preserves equivalence. Each step is a syntactic transformation, so the procedure is effective.

## Depends on

- [Arbitrary, group and coalition announcement logics](../quantified-public-announcement-logics.md)
- [Epistemic models](../model.md)
- [Is S5](../is-s5.md)

## Proof depends on

- [Announcement elimination](../public-announcement-logic/announcement-elimination.md)
- [Single-agent S5 normal form](../single-agent-s5-normal-form.md)
- [The arbitrary box distributes over conjunction](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-distributes-over-conjunction.md)
- [The arbitrary box over a boolean disjunct](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-over-a-boolean-disjunct.md)
- [The arbitrary box of a normal-form disjunct](../public-announcement-logic/arbitrary-announcement-validities/arbitrary-box-of-a-normal-form-disjunct.md)

## Remarks

The source states this as an expressivity result, that single-agent APAL is equally expressive as epistemic logic, and proves it by the induction above. The induction is what makes the translation computable. With two or more agents the result fails: the source shows that APAL is then strictly more expressive than epistemic logic (Proposition 19).

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; read in the [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf) of the journal version, whose locators these are: §3.2, Proposition 18 and its proof (authors' copy p. 13), with the normal form stated just before it (pp. 12–13) and Proposition 19 (p. 13).
