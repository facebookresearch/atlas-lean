# Gödel–McKinsey–Tarski translation of intuitionistic logic into S4

The Gödel–McKinsey–Tarski translation, which places the necessity operator on proposition letters and on implications, faithfully embeds intuitionistic propositional logic into S4: a formula is an intuitionistic theorem exactly when its translation is an S4 theorem.

**Theorem (Gödel, 1933; McKinsey and Tarski, 1948).** Define the translation $T$ of intuitionistic propositional formulas into modal formulas by $T(p) = \Box p$ for proposition letters, $T(\bot) = \bot$, $T(\varphi \wedge \psi) = T(\varphi) \wedge T(\psi)$, $T(\varphi \vee \psi) = T(\varphi) \vee T(\psi)$ and $T(\varphi \rightarrow \psi) = \Box (T(\varphi) \rightarrow T(\psi))$. Then for every intuitionistic propositional formula $\varphi$, $\varphi$ is a theorem of intuitionistic propositional logic if and only if $T(\varphi)$ is a theorem of $\mathbf{S4}$.

## Expansion

The forward direction is proved by induction on intuitionistic derivations, checking that translations of the axioms are $\mathbf{S4}$-theorems and that modus ponens is preserved. For faithfulness, assume $\varphi$ is not intuitionistically valid; by Kripke completeness of intuitionistic logic it fails in some intuitionistic Kripke model, a partial order with upward-closed valuations, which is also an $\mathbf{S4}$ model, and by induction $T(\psi)$ holds at a world exactly when $\psi$ is intuitionistically forced there, so $T(\varphi)$ is refuted. McKinsey and Tarski's original proof is algebraic, via interior algebras whose open elements form Heyting algebras. Gödel's 1933 note uses a different but $\mathbf{S4}$-equivalent variant of the translation; only the translation displayed above is claimed here.

Key unstated prerequisites needed before this node is ready for formalization:

- Intuitionistic Kripke models as reflexive transitive frames with persistent valuations
- Induction on intuitionistic derivations through the translation

## Depends on

- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Proof depends on

- [Kripke completeness of intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/kripke-completeness-of-ipc.md)
- [Strong completeness of S4](../soundness-and-completeness-of-normal-modal-logic/completeness-s4.md)

## Sources

- J. C. C. McKinsey and A. Tarski, "Some theorems about the sentential calculi of Lewis and Heyting", Journal of Symbolic Logic 13(1) (1948), 1–15, [doi:10.2307/2268135](https://doi.org/10.2307/2268135) (main embedding theorem).
