# Kripke models for intuitionistic propositional logic with truth constant

Kripke structures, world satisfaction, validity and logical consequence are defined for intuitionistic propositional logic with a primitive truth constant $\top$.

Fix a set $L$ of propositional letters. A *Kripke structure* over $L$ is a triple $\mathcal{K} = (\mathcal{W}, \le, \alpha)$ consisting of a set $\mathcal{W}$ of worlds, a [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) $\le$ on $\mathcal{W}$, and a monotone valuation $\alpha : \mathcal{W} \to \mathcal{P}(L)$, meaning that $\alpha(w) \subseteq \alpha(w')$ whenever $w \le w'$.

Given a Kripke structure $\mathcal{K} = (\mathcal{W}, \le, \alpha)$ and a world $w \in \mathcal{W}$, the *satisfaction relation* $\mathcal{K}, w \models \varphi$ for formulas $\varphi$ of [intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md) over $L$ is defined inductively on $\varphi$ by:

- $\mathcal{K}, w \models p$ if and only if $p \in \alpha(w)$, for $p \in L$;
- $\mathcal{K}, w \models \top$ always holds;
- $\mathcal{K}, w \models \bot$ never holds;
- $\mathcal{K}, w \models \varphi \wedge \psi$ if and only if $\mathcal{K}, w \models \varphi$ and $\mathcal{K}, w \models \psi$;
- $\mathcal{K}, w \models \varphi \vee \psi$ if and only if $\mathcal{K}, w \models \varphi$ or $\mathcal{K}, w \models \psi$;
- $\mathcal{K}, w \models \varphi \to \psi$ if and only if, for every $w' \in \mathcal{W}$ with $w \le w'$, $\mathcal{K}, w' \models \varphi$ implies $\mathcal{K}, w' \models \psi$.

For a set $E$ of formulas over $L$, write $\mathcal{K}, w \models E$ when $\mathcal{K}, w \models \psi$ for every $\psi \in E$. A formula $\varphi$ is *valid*, written $\models \varphi$, when $\mathcal{K}, w \models \varphi$ for every Kripke structure $\mathcal{K}$ over $L$ and every $w \in \mathcal{W}$. A formula $\varphi$ is a *logical consequence* of $E$, written $E \models \varphi$, when $\mathcal{K}, w \models \varphi$ for every Kripke structure $\mathcal{K}$ over $L$ and every $w \in \mathcal{W}$ such that $\mathcal{K}, w \models E$. For a finite multiset $\Gamma$ of formulas, $\Gamma \models \varphi$ means $E_\Gamma \models \varphi$, where $E_\Gamma$ is the underlying set of formulas occurring in $\Gamma$.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Natural deduction for intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md)

## Proof depends on

None.

## Sources

- D. Baelde, *Intuitionistic Propositional Logic*, lecture notes, ENS Paris-Saclay, L3, 2018–2019, <http://lsv.ens-paris-saclay.fr/~baelde/1819/logique/nj0.pdf>: Section 2, Definitions 2.1, 2.2 and 2.3 (pp. 2–3) (without the source's clause for a primitive negation, which Remark 2.4, p. 3, makes equivalent to $\varphi \Rightarrow \bot$), and Section 3 (validity of a sequent with a finite multiset antecedent read as a set, p. 4).
