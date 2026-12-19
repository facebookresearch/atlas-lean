# Correctness of the symbolic BDD predecessor

Let $M = (T, I, L)$ be a finite [Kripke structure](../../temporal-specification/kripke-structures-with-initial-states.md) over a finite state set $S$ and atomic propositions $AP$, equipped with a [BDD encoding](bdd-encoding-of-a-finite-kripke-structure.md) $(B_S, R, (B_a)_{a \in AP})$ under an injective encoding $\mathrm{enc} : S \to \{0, 1\}^n$ and disjoint lists $\bar v = (v_1, \dots, v_n)$ and $\bar v' = (v'_1, \dots, v'_n)$ of $n$ pairwise distinct variables.

Let $A \subseteq S$ be a subset of states, and let $B$ be a [reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md) (ROBDD) representing $A$ with respect to $\mathrm{enc}$ and $\bar v$. Then the [symbolic existential predecessor](symbolic-bdd-ctl-model-checker.md)

$$
\mathrm{EX}_{\mathrm{BDD}}(B) = \exists v'_1 \cdots \exists v'_n.\ \mathrm{apply}\bigl(\wedge,\, R,\, \mathrm{rename}(\bar v, \bar v', B)\bigr)
$$

is an ROBDD representing the [existential predecessor set](../../computation-tree-logic/pre-exists.md)

$$
\mathrm{Pre}_\exists(A) = \{s \in S \mid \exists t \in A,\ (s, t) \in T\}
$$

with respect to $\mathrm{enc}$ and $\bar v$, and is the unique ROBDD with that evaluation. In particular, $\mathrm{EX}_{\mathrm{BDD}}(B).\mathrm{eval}$ depends only on $\{v_1, \dots, v_n\}$, evaluates to $\mathrm{false}$ whenever $\sigma(\bar v) \notin \mathrm{enc}(S)$, and for every $s \in S$ and every assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$ with $\sigma(\bar v) = \mathrm{enc}(s)$,

$$
\mathrm{EX}_{\mathrm{BDD}}(B).\mathrm{eval}\,\sigma = \mathrm{true} \iff \exists t \in A,\ (s, t) \in T.
$$

## Depends on

- [Kripke structures with initial states](../../temporal-specification/kripke-structures-with-initial-states.md)
- [Existential predecessor operator](../../computation-tree-logic/pre-exists.md)
- [Evaluation of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [Reduced ordered binary decision diagram](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/is-robdd.md)
- [Bryant's apply operation](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/apply.md)
- [Existential quantification of a diagram](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/exists-var.md)
- [Variable renaming of a binary decision diagram](../../../propositional-logic/binary-decision-diagrams/variable-renaming-of-a-bdd.md)
- [BDD encoding of a finite Kripke structure](bdd-encoding-of-a-finite-kripke-structure.md)
- [Symbolic BDD model checker for CTL](symbolic-bdd-ctl-model-checker.md)

## Proof depends on

- [Correctness of BDD variable renaming](../../../propositional-logic/binary-decision-diagrams/correctness-of-bdd-variable-renaming.md)
- [Relational product of ROBDDs](../../../propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/relational-product-of-robdds.md)
- [Reduced ordered diagrams are equal iff they have the same values](../../../propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eq-iff-eval-eq.md)

## Sources

- J.-P. Katoen, *Model Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec18.pdf>, slides 10/47 and 34/47 (existential quantification of switching functions and universality and canonicity of ROBDDs).
- J.-P. Katoen, *Model Checking*, Lecture 19: Symbolic Model Checking with BDDs, RWTH Aachen University, WiSe 2019/2020, <https://old.moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec19.pdf>, slide 22/40 (symbolic backward image $\exists \bar x'.\,(\Delta(\bar x, \bar x') \wedge f_j(\bar x'))$).
