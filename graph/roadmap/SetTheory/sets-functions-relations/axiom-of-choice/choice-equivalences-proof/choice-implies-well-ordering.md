# In ZF, the axiom of choice implies the well-ordering principle

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory without the axiom of choice (ZF), including every instance of the separation and replacement schemata. ZF proves the sentence: the [axiom of choice](../../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md) implies the [well-ordering principle](../well-ordering-principle.md). The statement is about derivability in ZF.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Choice](../../../axiomatic-set-theory/zermelo-fraenkel-axioms/choice.md)
- [Well-ordering principle as a sentence of set theory](../well-ordering-principle.md)

## Proof depends on

- [In ZF, the axiom of choice is equivalent to the existence of choice functions](choice-iff-choice-functions.md), for a choice function on the nonempty subsets of the set
- [Hartogs' lemma in ZF: for every set, some ordinal does not inject into it](../hartogs-lemma.md), so that the recursion stops
- The transfinite recursion schema of ZF.

## Remarks

- AC implies WO (Zermelo's theorem: transfinite recursion along a choice function on the nonempty subsets, which must stop below the Hartogs number)

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §15, Theorem 15.6 (AC implies WO), pp. 42–43: transfinite recursion picks, at each ordinal, the value of a choice function on the elements not yet picked; by Hartogs's theorem the recursion stops, and the resulting bijection of an ordinal with the set gives a well-ordering. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
