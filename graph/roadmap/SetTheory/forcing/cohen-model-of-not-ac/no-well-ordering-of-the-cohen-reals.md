# The set of Cohen reals has no well-ordering in the Cohen model

Let $M$, $G$, the Cohen reals $a_i$, $A = \{a_i : i < \omega\}$ and $N = \mathrm{HOD}(\mathrm{TC}(\{A\}))^{M[G]}$ be as in the Cohen model of ZF. Then there is no well-ordering of $A$ in $N$.

If $f \in N$ were a bijection from an ordinal onto $A$, it would be definable in $M[G]$ from finitely many ordinals, finitely many $a_{i_0}, \dots, a_{i_{l-1}}$ and $A$. Choosing $i^* \ne i_0, \dots, i_{l-1}$ with $f(\xi) = a_{i^*}$, a condition forcing this, and a fresh index $i^{**}$ outside the condition's domain, the transposition of $i^*$ and $i^{**}$ gives by the symmetry lemma a compatible condition forcing $f(\xi) = a_{i^{**}}$; a common extension then forces $\dot a_{i^*} = \dot a_{i^{**}}$, while the Cohen reals are forced to be pairwise distinct.

## Depends on

- [The Cohen model N is a transitive model of ZF containing A](cohen-model-is-a-model-of-zf.md)

## Proof depends on

- [Symmetry lemma for permutations of the Cohen reals](symmetry-lemma-for-permuted-cohen-reals.md)
- [The forcing theorem](../generic-extensions/forcing-theorem.md)
- [Ordinal definable and hereditarily ordinal definable sets from parameters](../../axiomatic-set-theory/ordinal-definable-sets/ordinal-definable-sets-from-parameters.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013, Section 19, Lemma 123 and its proof, pp. 75–76, <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
