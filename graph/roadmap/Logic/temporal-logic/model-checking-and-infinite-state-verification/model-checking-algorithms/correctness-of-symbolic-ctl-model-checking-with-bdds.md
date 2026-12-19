# Correctness of symbolic CTL model checking with BDDs

Let $M = (T, I, L)$ be a finite [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) over a finite state set $S$ and atomic propositions $AP$ whose transition relation $T$ is [total](../../temporal-specification/serial-iff.md) (every state $s \in S$ has some $t \in S$ with $(s, t) \in T$), equipped with a [BDD encoding](bdd-encoding-of-a-finite-kripke-structure.md) $(B_S, R, (B_a)_{a \in AP})$ under an injective encoding $\mathrm{enc} : S \to \{0, 1\}^n$ and disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ pairwise distinct variables. Let $\mathrm{EX}_{\mathrm{BDD}}$, $\mathrm{EU}_{\mathrm{BDD}}$, $\mathrm{EG}_{\mathrm{BDD}}$ and $\mathrm{Check}$ be the operations of the [symbolic BDD model checker for CTL](symbolic-bdd-ctl-model-checker.md), write $\mathrm{Pre}_\exists$ for the [existential predecessor operator](../../computation-tree-logic/pre-exists.md), and write $s \models \varphi$ for [CTL satisfaction](../../computation-tree-logic/satisfies.md) on the unit-labelled transition system and valuation of $M$. Then:

1. **Convergence and correctness of $\mathrm{EU}_{\mathrm{BDD}}$.** For any [reduced ordered binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDDs) $B_\varphi$ and $B_\psi$ representing subsets $A, B \subseteq S$, the ascending sequence $Z_0 = B_\psi$, $Z_{j+1} = \mathrm{apply}(\vee, Z_j, \mathrm{apply}(\wedge, B_\varphi, \mathrm{EX}_{\mathrm{BDD}}(Z_j)))$ stabilizes with $Z_{k+1} = Z_k$ for some $k \ge 0$, and $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi) = Z_k$ is the unique ROBDD representing the [least fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md) of $Z \mapsto B \cup (A \cap \mathrm{Pre}_\exists(Z))$ on subsets of $S$. In particular, when $A = \{s \in S \mid s \models \varphi\}$ and $B = \{s \in S \mid s \models \psi\}$ for [CTL formulas](../../computation-tree-logic/formula.md) $\varphi$ and $\psi$, $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi)$ is the unique ROBDD representing $\{s \in S \mid s \models \mathsf{E}[\varphi\,\mathsf{U}\,\psi]\}$.
2. **Convergence and correctness of $\mathrm{EG}_{\mathrm{BDD}}$.** For any ROBDD $B_\varphi$ representing a subset $A \subseteq S$, the descending sequence $Z_0 = B_\varphi$, $Z_{j+1} = \mathrm{apply}(\wedge, Z_j, \mathrm{EX}_{\mathrm{BDD}}(Z_j))$ stabilizes with $Z_{k+1} = Z_k$ for some $k \ge 0$, and $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi) = Z_k$ is the unique ROBDD representing the [greatest fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md) of $Z \mapsto A \cap \mathrm{Pre}_\exists(Z)$ on subsets of $S$. In particular, when $A = \{s \in S \mid s \models \varphi\}$ for a CTL formula $\varphi$, $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi)$ is the unique ROBDD representing $\{s \in S \mid s \models \mathsf{EG}\,\varphi\}$.
3. **Correctness of $\mathrm{Check}$.** For every CTL formula $\varphi$ over $AP$, $\mathrm{Check}(\varphi)$ is the unique ROBDD representing $\{s \in S \mid s \models \varphi\}$ with respect to $\mathrm{enc}$ and $\bar v$: its [evaluation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md) depends only on $\{v_1, \dots, v_n\}$, evaluates to $\mathrm{false}$ whenever $\sigma(\bar v) \notin \mathrm{enc}(S)$, and for every $s \in S$ and every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$ with $\sigma(\bar v) = \mathrm{enc}(s)$,

    $$
    \mathrm{Check}(\varphi).\mathrm{eval}\,\sigma = \mathrm{true} \iff s \models \varphi.
    $$

## Remarks

The source's claims beyond the statement above. Katoen (Lecture 10, handout `mc2019_handout_lec11.pdf`, slides 11/44 and 15/44) notes that a transition system satisfies a CTL formula $\varphi$ iff every initial state lies in $\mathrm{Sat}(\varphi)$ ($I \subseteq \mathrm{Sat}(\varphi)$). Katoen (Lecture 18, slides 34/47 and 36/47) notes that ROBDD canonicity reduces equivalence checking of switching functions to testing isomorphism of their ROBDDs. Katoen (Lecture 19, slides 29/40-35/40) describes implementing Boolean operations on shared OBDDs via the if-then-else operator with unique and computed tables, bounding the size of $\mathrm{ITE}(g, f_1, f_2)$ by the product of the three ROBDD sizes.

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Totality](../../temporal-specification/serial-iff.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Satisfaction of CTL formulas](../../computation-tree-logic/satisfies.md)
- [Existential predecessor operator](../../computation-tree-logic/pre-exists.md)
- [Binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [BDD encoding of a finite Kripke structure](bdd-encoding-of-a-finite-kripke-structure.md)
- [Symbolic BDD model checker for CTL](symbolic-bdd-ctl-model-checker.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [Correctness of the symbolic BDD predecessor](correctness-of-symbolic-bdd-predecessor.md)
- [Apply computes the operation pointwise](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval-apply.md)
- [Apply preserves orderedness](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/ordered-from-apply.md)
- [Apply returns reduced diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/reduced-apply.md)
- [Reduced ordered diagrams are equal iff they have the same values](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eq-iff-eval-eq.md)
- [Existential next via the predecessor operator](../model-checking-for-computation-tree-logic/exists-next-iff-pre-exists.md)
- [Existential until as a least fixed point](../model-checking-for-computation-tree-logic/exists-until-eq-lfp.md)
- [$\mathsf{EG}$ is a greatest fixed point](../../computation-tree-logic/exists-globally-eq-gfp.md)
- [Classical form of $\mathsf{A}\lbrack \varphi\,\mathsf{U}\,\psi\rbrack$ on serial systems](../../computation-tree-logic/forall-until-iff-classical-of-serial.md)
- [Finite iteration from the empty set reaches a fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/lfp-fin-fixed.md)
- [Finite iteration from the whole type reaches a fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin-fixed.md)
- [Finite iteration computes the least fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-lfp-fin-iff-lfp.md)
- [Finite iteration computes the greatest fixed point](../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-gfp-fin-iff-gfp.md)

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 10: CTL Model Checking, RWTH Aachen University, WiSe 2019/2020, handout <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec11.pdf>, slides 11/44, 13/44, 15/44, 17/44, 24/44, 28/44 and 35/44 (satisfaction sets, initial-state condition $I \subseteq \mathrm{Sat}(\Phi)$, existential normal form and rewriting of $\forall(\Phi\,\mathsf{U}\,\Psi)$, and termination and correctness of the finite-state iterations for $\exists(\Phi\,\mathsf{U}\,\Psi)$ and $\exists\square\Phi$).
- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 7/47, 34/47 and 36/47 (ROBDD universality, canonicity and equivalence checking).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slides 22/40-24/40 (symbolic backward image and termination of symbolic $\mathrm{EU}$ and $\mathrm{EG}$ on ROBDD equality $f_j = f_{j-1}$) and slides 29/40-35/40 (shared OBDDs, ITE normal form and size bound).
