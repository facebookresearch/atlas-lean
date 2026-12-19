# Satisfaction in public announcement logic

Fix a nonempty set $P$ of propositional letters and a finite nonempty set $A$ of agents. Work in the [PAL grammar](../pal-formulas.md), where negation and conjunction are primitive, implication, equivalence and falsity are abbreviations, and there is no common-knowledge constructor.

An [epistemic model](../../model.md) over $P$ and $A$ is a triple $M = (W, R, V)$ consisting of a nonempty set $W$ of worlds, an arbitrary binary accessibility relation $R_a \subseteq W \times W$ for each agent $a \in A$, and a valuation $V : P \to \mathcal{P}(W)$ mapping each propositional letter to the set of worlds at which it holds.

For a world $w \in W$ and a formula of the PAL grammar, the satisfaction relation $M, w \models G$ is defined by recursion on $G$:

- $M, w \models p$ if and only if $w \in V(p)$, for each $p \in P$;
- $M, w \models \neg F$ if and only if $M, w \not\models F$;
- $M, w \models F \land G$ if and only if $M, w \models F$ and $M, w \models G$;
- $M, w \models K_a F$ if and only if $M, v \models F$ for every $v \in W$ with $w \mathrel{R_a} v$, for each $a \in A$;
- $M, w \models [F!]G$ if and only if $M, w \not\models F$ or $M[F!], w \models G$, where $M[F!] = (W[F!], R[F!], V[F!])$ is the restricted model with world set $W[F!] = \{v \in W : M, v \models F\}$, relations $(R[F!])_a = R_a \cap (W[F!] \times W[F!])$ for each $a \in A$, and valuation $(V[F!])(p) = V(p) \cap W[F!]$ for each $p \in P$.

Because $M[F!], w \models G$ is evaluated only when $M, w \models F$, the world $w$ belongs to $W[F!]$ and the restricted model $M[F!]$ is nonempty whenever it is used. A formula $G$ is *valid*, written $\models G$, if $M, w \models G$ holds for every such epistemic model $M = (W, R, V)$ and every $w \in W$.

## Depends on

- [Epistemic models](../../model.md)
- [Formulas of public announcement logic](../pal-formulas.md)

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy* (Winter 2016 Edition), E. N. Zalta (ed.), [§2.1](https://plato.stanford.edu/archives/win2016/entries/dynamic-epistemic/#PublAnnoLogi) (satisfaction clauses and updated model $M[F!]$) and [Appendix A](https://plato.stanford.edu/archives/win2016/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke) (Kripke models, basic modal satisfaction, and validity $\models G$).
- Y. Wang and Q. Cao, "On axiomatizations of public announcement logic", *Synthese* 190(Suppl 1) (2013), 103-134, doi:10.1007/s11229-012-0233-5 (not read; unverified); read in the authors' copy (<https://staff.fnwi.uva.nl/j.vanbenthem/delbook/docs/LORIJowncopy.pdf>, dated 10 October 2012): §1.1, p. 2 and fn. 1 (Kripke models with arbitrary relations, satisfaction of PAL formulas, restricted model $M|_{\psi}$, and the multi-agent setting; the authors' copy also includes a primitive constant $\top$).
- The Open Logic Project, *The Open Logic Text*, commit `17052d6` (2026-11-30): [`public-announcement-logic-semantics.tex`](https://github.com/OpenLogicProject/OpenLogic/blob/17052d6/content/applied-modal-logic/epistemic-logic/public-announcement-logic-semantics.tex), Definition `defn:mmodels` (truth clauses and restricted model for public announcements).
