# The temporal translation and TBox for a transitive rigid role

Fix a rigid role name $r$ and choose the pair $(F,G)$ to be either $(\mathsf{EF},\mathsf{AG})$ or $(\mathsf{EF}^{<},\mathsf{AG}^{<})$. Let $C$ be a finite concept in negation normal form using no role name other than $r$. In this form the available constructors are $\top,\bot$, literals $A,\neg A$ for concept names $A$, conjunction, disjunction, $\exists r$, $\forall r$, $F$, and $G$. For a concept $D$ in this form, write $\widetilde D$ for its syntactic dual: interchange $\top$ and $\bot$, $A$ and $\neg A$, conjunction and disjunction, $\exists r$ and $\forall r$, and $F$ and $G$, applying the dual recursively to all operands. Let $\mathrm{cl}(C)$ consist of all syntactic subexpressions of $C$, including $C$, and their duals. For each $\forall r.D\in\mathrm{cl}(C)$ choose a concept name $X_D$ absent from $C$, distinct for distinct $D$. On $\mathrm{cl}(C)$ the translation fixes constants and literals and commutes with conjunction, disjunction, $F$, and $G$. The role clauses are

$$
(\forall r.D)^{\mathrm{tr}}=X_D,\qquad (\exists r.D)^{\mathrm{tr}}=\neg X_{\widetilde D}.
$$

In the existential clause the name is indexed by the filler of the dual restriction $\forall r.\widetilde D$. The reduction sends $C$ to $(C^{\mathrm{tr}},\mathcal T_C)$, where

$$
\mathcal T_C=\{X_D\sqsubseteq\forall r.D^{\mathrm{tr}},\;\forall r.D^{\mathrm{tr}}\sqsubseteq X_D,\;X_D\sqsubseteq\forall r.X_D\mid \forall r.D\in\mathrm{cl}(C)\}.
$$

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [TBox semantics for branching-time description logics](ctl-dl-tbox.md)

## Proof depends on

None.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” KR 2014, AAAI Press, author PDF https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf, §3, proof of Theorem 2, PDF pp. 3–4.
