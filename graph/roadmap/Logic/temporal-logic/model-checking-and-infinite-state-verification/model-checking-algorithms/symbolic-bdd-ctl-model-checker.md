# Symbolic BDD model checker for CTL

Fix a finite [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) $M = (T, I, L)$ over a finite state set $S$ and a set $AP$ of atomic propositions, equipped with a [BDD encoding](bdd-encoding-of-a-finite-kripke-structure.md) $(B_S, R, (B_a)_{a \in AP})$ under an injective encoding $\mathrm{enc} : S \to \{0, 1\}^n$ and disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ pairwise distinct variables.

Using [binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md), [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md), [existential quantification](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/exists-var.md) and [variable renaming](../../../propositional-logic/binary-decision-diagrams/variable-renaming-of-a-bdd.md), define the following operations on [reduced ordered binary decision diagrams](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDDs) representing subsets of $S$ (with respect to $\mathrm{enc}$ and $\bar v$):

1. **Relative negation and conjunction.** For ROBDDs $B, B_1, B_2$ representing subsets of $S$,

    $$
    \mathrm{not}_{\mathrm{BDD}}(B) = \mathrm{apply}\bigl((u, x) \mapsto u \wedge \neg x,\, B_S,\, B\bigr), \qquad \mathrm{and}_{\mathrm{BDD}}(B_1, B_2) = \mathrm{apply}(\wedge, B_1, B_2).
    $$

2. **Symbolic existential predecessor.** For an ROBDD $B$ representing a subset of $S$, let $B' = \mathrm{rename}(\bar v, \bar v', B)$ and define

    $$
    \mathrm{EX}_{\mathrm{BDD}}(B) = \exists v'_1 \cdots \exists v'_n.\ \mathrm{apply}(\wedge, R, B'),
    $$

    where the single-variable existential quantifications $\mathrm{existsVar}$ are folded with $v'_1$ outermost (leaving $\mathrm{apply}(\wedge, R, B')$ when $n = 0$).

3. **Symbolic existential until.** For ROBDDs $B_\varphi$ and $B_\psi$ representing subsets of $S$, define the sequence $(Z_j)_{j \ge 0}$ by

    $$
    Z_0 = B_\psi, \qquad Z_{j+1} = \mathrm{apply}\bigl(\vee,\, Z_j,\, \mathrm{apply}(\wedge,\, B_\varphi,\, \mathrm{EX}_{\mathrm{BDD}}(Z_j))\bigr).
    $$

    Define $\mathrm{EU}_{\mathrm{BDD}}(B_\varphi, B_\psi)$ to be $Z_k$ for the least $k \ge 0$ with $Z_{k+1} = Z_k$.

4. **Symbolic existential globally.** For an ROBDD $B_\varphi$ representing a subset of $S$, define the sequence $(Z_j)_{j \ge 0}$ by

    $$
    Z_0 = B_\varphi, \qquad Z_{j+1} = \mathrm{apply}\bigl(\wedge,\, Z_j,\, \mathrm{EX}_{\mathrm{BDD}}(Z_j)\bigr).
    $$

    Define $\mathrm{EG}_{\mathrm{BDD}}(B_\varphi)$ to be $Z_k$ for the least $k \ge 0$ with $Z_{k+1} = Z_k$.

**Symbolic CTL model checker.** For every [CTL formula](../../computation-tree-logic/formula.md) $\varphi$ over $AP$, define the diagram $\mathrm{Check}(\varphi)$ by structural recursion on $\varphi$:

- $\mathrm{Check}(\mathrm{atom}\, a) = B_a$,
- $\mathrm{Check}(\top) = B_S$,
- $\mathrm{Check}(\neg \varphi) = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\varphi \wedge \psi) = \mathrm{and}_{\mathrm{BDD}}(\mathrm{Check}(\varphi), \mathrm{Check}(\psi))$,
- $\mathrm{Check}(\mathsf{EX}\,\varphi) = \mathrm{EX}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\mathsf{E}[\varphi\,\mathsf{U}\,\psi]) = \mathrm{EU}_{\mathrm{BDD}}(\mathrm{Check}(\varphi), \mathrm{Check}(\psi))$,
- $\mathrm{Check}(\mathsf{EG}\,\varphi) = \mathrm{EG}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$,
- $\mathrm{Check}(\mathsf{A}[\varphi\,\mathsf{U}\,\psi]) = \mathrm{not}_{\mathrm{BDD}}\bigl(\mathrm{apply}\bigl(\vee,\, \mathrm{EU}_{\mathrm{BDD}}(\bar\psi,\, \mathrm{and}_{\mathrm{BDD}}(\bar\varphi, \bar\psi)),\, \mathrm{EG}_{\mathrm{BDD}}(\bar\psi)\bigr)\bigr)$, where $\bar\varphi = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\varphi))$ and $\bar\psi = \mathrm{not}_{\mathrm{BDD}}(\mathrm{Check}(\psi))$.

## Remarks

The source's claims beyond the statement above. Katoen (Lecture 10, handout `mc2019_handout_lec11.pdf`, slides 13/44, 15/44, 17/44 and 35/44) transforms arbitrary CTL formulas into existential normal form over transition systems without terminal states using $\forall(\Phi\,\mathsf{U}\,\Psi) \equiv \neg\exists(\neg\Psi\,\mathsf{U}\,(\neg\Phi \wedge \neg\Psi)) \wedge \neg\exists\square\neg\Psi$ and computes satisfaction sets bottom-up on the parse tree; the $\mathsf{AU}$ clause above handles the primitive universal-until constructor of [CTL formulas](../../computation-tree-logic/formula.md) via that equivalence and De Morgan's law on relative complements.

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [Existential quantification of a diagram](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/exists-var.md)
- [Variable renaming of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/variable-renaming-of-a-bdd.md)
- [BDD encoding of a finite Kripke structure](bdd-encoding-of-a-finite-kripke-structure.md)

## Proof depends on

None.

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 10: CTL Model Checking, RWTH Aachen University, WiSe 2019/2020, handout <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec11.pdf>, slides 13/44, 15/44, 17/44, 24/44, 28/44 and 35/44 (existential normal form, rewriting of $\forall(\Phi\,\mathsf{U}\,\Psi)$, bottom-up computation of $\mathrm{Sat}(\Phi)$ and iterative fixed-point computation of $\exists(\Phi\,\mathsf{U}\,\Psi)$ and $\exists\square\Phi$).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slides 22/40-24/40 (symbolic backward image and iterative ROBDD computation of $\mathrm{Sat}(\exists(C\,\mathsf{U}\,B))$ from $f_0 = \chi_B$ and $\mathrm{Sat}(\exists\square B)$ from $f_0 = \chi_B$ until $f_j = f_{j-1}$).
