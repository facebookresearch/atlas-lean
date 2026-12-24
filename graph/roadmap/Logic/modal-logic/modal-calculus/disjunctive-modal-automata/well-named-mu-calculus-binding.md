# Well-named formulas and their binding function

Use finite modal μ-calculus formulas with separate propositional letters and fixed-point variables. The syntax includes the truth constants $\top$ and $\bot$, negation of propositional letters, conjunction, disjunction, action-indexed diamonds and boxes, the cover modality, and the least and greatest fixed-point binders $\mu X.\varphi$ and $\nu X.\varphi$. A variable occurrence belongs to the nearest enclosing binder for its name, if there is one, and is free otherwise. A formula $\gamma$ is well named when each variable name is used by at most one binder and no name used by a binder occurs free in $\gamma$. For such a formula, the binding function $D_\gamma$ has as its domain the names used by binders, including vacuous binders. It sends each name $X$ to the unique subformula $\sigma X.\varphi$ that binds it, where $\sigma$ is $\mu$ or $\nu$.

## Depends on

- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Proof depends on

None.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, pp. 552–562; extended version BRICS RS-95-27, doi:10.7146/brics.v2i27.19929, Section 2, Definition 2.1 and Remark 2.6.
