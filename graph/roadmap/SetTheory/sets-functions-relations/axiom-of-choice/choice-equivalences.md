# Over ZF, the axiom of choice is equivalent to the well-ordering theorem, cardinal comparability and Zorn's lemma

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory without the axiom of choice (ZF), including every instance of the separation and replacement schemata. Consider the [axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md) (AC), for sets of nonempty pairwise disjoint sets; its choice-function form, that every set has a choice function: for every set $A$ there is a function $f$, defined on the nonempty members of $A$, with $f(x) \in x$ for each of them; the [well-ordering principle](well-ordering-principle.md) (WO); [cardinal comparability](cardinal-comparability-principle.md) (CC); and [Zorn's lemma](zorns-lemma-principle.md) (ZL), for partially ordered sets in which every chain, the empty chain included, has an upper bound.

ZF proves each of the biconditionals between them. The statement is about derivability in ZF; it does not say that ZF proves any one of the four, and by Gödel and Cohen it proves neither AC nor its negation if ZF is consistent, a separate result. WO and CC express the principles of the pages [Well-ordering theorem: every set admits a well-ordering](../../cardinal-arithmetic/well-ordering-theorem.md) and [Any two sets are comparable in cardinality (using the axiom of choice)](../../cardinal-arithmetic/cantor-schr-der-bernstein-theorem/cardinal-comparability.md), and ZL is the partial-order case of the preorder form on the page [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md); those pages state them as theorems of classical foundations with choice, which are not steps of a ZF derivation.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md)
- [Well-ordering principle as a sentence of set theory](well-ordering-principle.md)
- [Cardinal comparability as a sentence of set theory](cardinal-comparability-principle.md)
- [Zorn's lemma as a sentence of set theory](zorns-lemma-principle.md)

## Proof depends on

- [In ZF, the axiom of choice is equivalent to the existence of choice functions](choice-equivalences-proof/choice-iff-choice-functions.md)
- [In ZF, the well-ordering principle implies cardinal comparability](choice-equivalences-proof/well-ordering-implies-comparability.md)
- [In ZF, cardinal comparability implies the well-ordering principle](choice-equivalences-proof/comparability-implies-well-ordering.md)
- [In ZF, the axiom of choice implies the well-ordering principle](choice-equivalences-proof/choice-implies-well-ordering.md)
- [In ZF, the well-ordering principle implies the axiom of choice](choice-equivalences-proof/well-ordering-implies-choice.md)
- [In ZF, the axiom of choice implies Zorn's lemma](choice-equivalences-proof/choice-implies-zorns-lemma.md)
- [In ZF, Zorn's lemma implies the axiom of choice](choice-equivalences-proof/zorns-lemma-implies-choice.md)

## Remarks

The four sentences as this page first stated them, which the pages linked above now state; there AC is the choice-function form, equivalent over ZF to the [axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md) by [In ZF, the axiom of choice is equivalent to the existence of choice functions](choice-equivalences-proof/choice-iff-choice-functions.md), and WO, CC and ZL are the [well-ordering principle](well-ordering-principle.md), [cardinal comparability](cardinal-comparability-principle.md) and [Zorn's lemma](zorns-lemma-principle.md):

1. (AC) Every set has a choice function: for every set $A$ there is a function $f$, defined on the nonempty members of $A$, with $f(x) \in x$ for each of them.
2. (WO) Every set admits a well-ordering.
3. (CC) For any two sets $A$ and $B$, some function from $A$ to $B$ or some function from $B$ to $A$ is injective.
4. (ZL) Every partially ordered set in which every chain, the empty chain included, has an upper bound has a maximal element.

In classical foundations with choice, such as Mathlib's, all four principles are provable, so the equivalences cannot be stated there as implications between properties of ambient sets. A faithful statement needs the object theory: the first-order language of set theory, the axioms of ZF as a set of sentences with separation and replacement as schemata with parameters, the four principles as sentences, and derivability in first-order logic (or, semantically, satisfaction in every model of ZF). The independence of AC from ZF and weak choice principles such as countable choice are separate statements of axiomatic set theory.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §15, Theorems 15.3 (CC implies WO; its proof uses Hartogs's theorem), 15.5 (AC is equivalent to the existence of choice functions), 15.6 (AC implies WO) and 15.7 (WO implies AC), Corollaries 15.2 (WO implies CC), 15.8 (WO, CC and AC are equivalent over ZF) and 15.11 (CC, WO, Zorn's lemma in the chain-condition form of Definition 15.9, and AC are all equivalent over ZF), and Theorem 15.10 (AC and Zorn's lemma, in its chain-condition form, are equivalent over ZF). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §16.3, Theorem 16.4 (in ZF, well-ordering is equivalent to comparability), and §16.4, Definition 16.5 (choice functions) and Theorem 16.6 (in ZF, well-ordering and choice are equivalent). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §7, Theorem 72 (AC, the existence of choice functions and the enumerability of every set by an ordinal are equivalent) and Theorem 74 (AC is equivalent to Zorn's lemma for partial orders in which every chain has an upper bound). <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
