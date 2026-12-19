# Filtration lemma for Kripke models of IPC

Let $\mathcal{C} = (C, \le, \Vdash)$ be a [Kripke model](../kripke-models-for-ipc.md) for [intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md), let $\Sigma$ be a finite set of IPC formulas closed under subformulas, and let $\mathcal{C}' = (C', \le', \Vdash')$ be a [standard filtration](standard-filtration-of-an-ipc-kripke-model.md) of $\mathcal{C}$ through $\Sigma$. Then for every formula $\psi \in \Sigma$ and every state $c \in C$,

$$c \Vdash \psi \iff [c] \Vdash' \psi.$$

Consequently, if $\varphi \in \Sigma$ and some state $c \in C$ does not force $\varphi$ in $\mathcal{C}$, then the state $[c] \in C'$ does not force $\varphi$ in $\mathcal{C}'$.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Standard filtration of a Kripke model for IPC](standard-filtration-of-an-ipc-kripke-model.md)

## Proof depends on

None.

## Sources

- G. Bezhanishvili and N. Bezhanishvili, "An algebraic approach to filtrations for superintuitionistic logics", in *Liber Amicorum Alberti: A Tribute to Albert Visser*, J. van Eijck, R. Iemhoff, and J. J. Joosten (eds.), Tributes, College Publications, London, 2016, pp. 47–56, ISBN 9781848902046 (not read; unverified); read as the accepted author manuscript, <https://staff.fnwi.uva.nl/n.bezhanishvili/Papers/Albert_Volume_BB.pdf>, Section 2, p. 2: Lemma 2.3 (Filtration Lemma, equation (5)) and its consequence on refutation, for which the manuscript refers to A. Chagrov and M. Zakharyaschev, *Modal Logic*, Oxford University Press, 1997, Theorem 5.23 and Corollary 5.25 (not read; unverified).
