# CK birelational models

A CK frame is a tuple $F=(W,e,\le,R)$, where $W$ is a set of worlds, $\le$ is a preorder on $W$, and $R$ is a binary relation on $W$. The distinguished world $e\in W$ has no world strictly or equivalently above it other than itself: $e\le v$ implies $v=e$. Its only $R$-successor is itself: $eRv$ iff $v=e$. The frame puts no further condition on $R$; in particular, other worlds may access $e$.

A CK model $M=(F,V)$ assigns to each propositional letter $p$ an upset $V(p)$ of $\le$ containing $e$; an upset contains every $v\ge w$ whenever it contains $w$. Write $M,w\Vdash\varphi$ for forcing. Atoms use $w\in V(p)$, and $\wedge$, $\vee$ and $\to$ use the [intuitionistic forcing clauses](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/kripke-models-for-ipc.md), with the preorder $\le$ in the implication clause. The other clauses are

$$
\begin{aligned}
M,w\Vdash\bot &\iff w=e,\\
M,w\Vdash\Box\varphi &\iff \forall u,v\ (w\le u\ \text{and}\ uRv\ \Longrightarrow\ M,v\Vdash\varphi),\\
M,w\Vdash\Diamond\varphi &\iff \forall u\ (w\le u\ \Longrightarrow\ \exists v\ (uRv\ \text{and}\ M,v\Vdash\varphi)).
\end{aligned}
$$

In particular, $e$ is an exploding world, but need not lie above every world. Both modal clauses quantify over every intuitionistic extension $u$ of $w$; the witness $v$ for the diamond may depend on $u$.

For a set $\Gamma$ of formulas, a model validates $\Gamma\Rightarrow\varphi$ if at every world, forcing every member of $\Gamma$ implies forcing $\varphi$ there. A frame validates it if every valuation on the frame gives a model that validates it. Validity of a formula means validity with $\Gamma=\varnothing$; validity of a schema means validity of every instance.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Kripke models for intuitionistic propositional logic, for the propositional forcing clauses](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/kripke-models-for-ipc.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Definition IV.1 and the following model, forcing and validity definitions; [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF p. 4.
