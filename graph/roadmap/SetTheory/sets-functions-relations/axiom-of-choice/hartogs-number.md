# Hartogs number of a set in ZF

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory without the axiom of choice (ZF). For a set $X$, the **Hartogs number** of $X$ is the set of the von Neumann ordinals that are order-isomorphic to a well-ordering of some subset of $X$: the set of the order types $\operatorname{ord}(B, R)$ of the pairs $(B, R)$ with $B \subseteq X$ and $R$ a well-ordering of $B$.

ZF proves that this set exists. The pairs $(B, R)$ with $B \subseteq X$, $R \subseteq B \times B$ and $R$ a well-ordering of $B$ form a set, by the power set and separation axioms. Each such pair is order-isomorphic to exactly one von Neumann ordinal, its order type, and the replacement axiom applied to the formula "$\beta$ is the order type of $(B, R)$" collects these order types into a set.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [In ZF, every well-ordered set is order-isomorphic to a unique von Neumann ordinal](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-well-ordering-isomorphic-to-unique-ordinal.md), for the order type $\operatorname{ord}(B, R)$

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §16.3, proof of Lemma 16.3, p. 216: the set $C$ of the well-orderings of subsets of $A$, formed by Separation, and the set of their order types, formed by Replacement and Theorem 10.26; and §10.9, Definition 10.27 (order type), p. 146. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §12, proof of Theorem 12.13, p. 35: the set of the well-orderings of subsets of $X$, by Comprehension over $\mathcal{P}(X \times X)$, and the set of the ordinals isomorphic to them, by Replacement. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
