# Subformula type of a world

Let $\varphi$ be a finite unimodal formula and let $\operatorname{Sub}(\varphi)$ be its set of syntactically distinct subformulas, including $\varphi$ itself. Its length $|\varphi|$ is the number of nodes in its syntax tree: count each occurrence of a propositional letter, Boolean connective, or modal operator once, and do not count parentheses. Let $M=(W,R,V)$ be a Kripke model with nonempty world set $W$, accessibility relation $R\subseteq W\times W$, and $V(w)$ the set of propositional letters true at $w$. Boolean connectives use their truth tables; $\Diamond\psi$ requires an $R$-successor satisfying $\psi$, and $\Box\psi$ requires every $R$-successor to satisfy $\psi$. For $w\in W$, the type of $w$ relative to $\varphi$ in $M$ is the subset of $\operatorname{Sub}(\varphi)$ consisting of the formulas true at $w$.

## Depends on

- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, GandALF 2012, EPTCS 96 (2012), 141–154, doi:10.4204/EPTCS.96.11, §2, pp. 143–144 (Kripke semantics and definition of type).
