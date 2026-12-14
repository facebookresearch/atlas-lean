# Arrow update logic and arbitrary arrow update logic

Arrow update logic models information change by deleting, in a Kripke model, every arrow of an agent that matches none of the clauses of an update; arbitrary arrow update logic adds a modality quantifying over updates whose guards do not themselves use that modality.

**Syntax.** Let $P$ be a set of propositional variables and $A$ a set of agents. Formulas and updates are built together:

$$
\begin{aligned}
\varphi &::= p \mid \bot \mid \neg\varphi \mid \varphi\wedge\varphi \mid \Box_a\varphi \mid [U]\varphi \mid C\varphi \mid [\Uparrow]\varphi,\\
U &::= (\varphi,a,\psi) \mid U,U'.
\end{aligned}
$$

Here $p\in P$ and $a\in A$. An update combines one or more clauses; nesting and repetitions are allowed, and a single matching clause suffices. The languages differ in which constructors are available, including inside update guards: AUL has neither $C$ nor $[\Uparrow]$, AAUL has only $[\Uparrow]$ of those two, AULC has only $C$, and AAULC has both. The sources use countably many variables and finitely many agents; the definitions do not require either cardinality restriction.

**Semantics.** Formulas are evaluated on arbitrary [Kripke models](../kripke-semantics/kripke-model.md) $M = (W, R, V)$ with an accessibility relation $R(a) \subseteq W \times W$ for each agent. The clauses for $p$, $\bot$, $\neg$, $\wedge$ and $\Box_a$ are the usual ones ([satisfaction in an epistemic model](../epistemic-logic/sat.md)): atoms use $V$, $\bot$ is false, negation and conjunction are classical, and $\Box_a$ requires its argument at every $R(a)$-successor. The other clauses are:

- $M,w\models[U]\varphi$ iff $M*U,w\models\varphi$. The update preserves $W$ and $V$. An arrow $(v,v')\in R(a)$ is kept precisely when some clause $(\psi,a,\chi)$ of $U$ has $M,v\models\psi$ and $M,v'\models\chi$. Both guards are evaluated in the old model.
- $M,w\models C\varphi$ iff $\varphi$ holds at every world reached from $w$ by a path along the union of the agents' relations, including paths of length zero.
- $M, w \models [\Uparrow]\varphi$ iff $M, w \models [U]\varphi$ for every arrow update $U$ of AUL (in AAULC, of AULC).

For satisfiability and validity, consider models whose world sets lie in the larger of the two universes of atoms and agents. A formula is satisfiable if it holds at some world in some such model, and valid if it holds at every world in every such model.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; locators follow arXiv:1609.05686v1, <https://arxiv.org/abs/1609.05686v1>: Section 2 (Definitions 1, 2 and 3 and the explanation following them).
- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; locators follow arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>: Section 2 (Definitions 1 to 3 and Remark 1, the language with common knowledge).
