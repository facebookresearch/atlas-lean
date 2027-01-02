# Existence and size bound of standard filtrations for IPC

Let $\mathcal{C} = (C, \le, \Vdash)$ be a [Kripke model](../kripke-models-for-ipc.md) for [intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md), and let $\Sigma$ be a finite set of IPC formulas closed under subformulas. Let $\sim$, $C' = C / {\sim}$, $\le^l$, and $\le^g$ be as in [standard filtration of a Kripke model for IPC](standard-filtration-of-an-ipc-kripke-model.md). Then:

1. The quotient set $C'$ is finite, with $|C'| \le 2^{|\Sigma|}$.
2. For every [partial order](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $\le'$ on $C'$ satisfying conditions 1 and 2 of a [standard filtration](standard-filtration-of-an-ipc-kripke-model.md), the set $\{[c] : c \in C,\, c \Vdash \psi\}$ is upward-closed with respect to $\le'$ for every $\psi \in \Sigma$; consequently, there exists a persistent forcing relation $\Vdash'$ on $(C', \le')$ satisfying condition 3, so that $(C', \le', \Vdash')$ is a standard filtration of $\mathcal{C}$ through $\Sigma$.
3. Both $\le^l$ and $\le^g$ are partial orders on $C'$ satisfying conditions 1 and 2 of a standard filtration, and for every partial order $\le'$ on $C'$ satisfying those two conditions and all $x, y \in C'$, $x \le^l y$ implies $x \le' y$, and $x \le' y$ implies $x \le^g y$.

In particular, $\mathcal{C}$ admits a [standard filtration](standard-filtration-of-an-ipc-kripke-model.md) through $\Sigma$, and every such filtration has finitely many states, at most $2^{|\Sigma|}$.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)
- [Partially ordered set](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Standard filtration of a Kripke model for IPC](standard-filtration-of-an-ipc-kripke-model.md)

## Proof depends on

- [Persistence of forcing in Kripke models](../persistence-of-forcing-in-kripke-models.md)

## Sources

- G. Bezhanishvili and N. Bezhanishvili, "An algebraic approach to filtrations for superintuitionistic logics", in *Liber Amicorum Alberti: A Tribute to Albert Visser*, J. van Eijck, R. Iemhoff, and J. J. Joosten (eds.), Tributes, College Publications, London, 2016, pp. 47–56, ISBN 9781848902046 (not read; unverified); read as the accepted author manuscript, <https://staff.fnwi.uva.nl/n.bezhanishvili/Papers/Albert_Volume_BB.pdf>, Section 2, p. 2: Definition 2.1 (finiteness of $W' = W / {\sim}$ and the bound $|W'| \le 2^{|\Sigma|}$), Remark 2.2 (upward closure of $\{[w] : w \in \nu(\psi)\}$ and existence of a valuation $\nu'$), and equations (6)–(7) (existence and extremality of the least filtration $\le^l$ and greatest filtration $\le^g$, for which the manuscript refers to A. Chagrov and M. Zakharyaschev, *Modal Logic*, Oxford University Press, 1997, Section 5.3 (not read; unverified)).
