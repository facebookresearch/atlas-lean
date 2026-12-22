# Cohen's relative consistency of the negation of the axiom of choice

If ZF is consistent, then ZF + $\lnot$AC is consistent; together with Gödel's relative consistency of
AC, the axiom of choice is independent of ZF. Here consistency is the syntactic notion for
first-order theories and AC is the sentence of the language of set theory stating that every set of
nonempty, pairwise disjoint sets has a set meeting each of them in exactly one element.

In the source the model of $\lnot$AC is an inner model of a Cohen extension: over a countable
transitive ground model $M$ of ZFC, let $G$ be $M$-generic on $\mathrm{Fn}(\omega \times \omega, 2, \aleph_0)$,
let $a_i = \{n : (\bigcup G)(i, n) = 1\}$ for $i < \omega$ be the added Cohen reals and
$A = \{a_i : i < \omega\}$, and let $N$ be the class, computed in $M[G]$, of sets hereditarily
definable from ordinals and elements of the transitive closure of $\{A\}$. Then $N$ is a transitive
model of ZF containing $A$, and $A$ has no well-ordering in $N$, so AC fails in $N$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [Consistent set of formulas](../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Gödel's relative consistency of V = L, AC and GCH](../axiomatic-set-theory/constructible-universe/goedel-relative-consistency.md)
- [Consistency of a theory with a countable transitive model constant](../axiomatic-set-theory/transitive-models-and-absoluteness/consistency-with-countable-transitive-model-constant.md)
- [Rasiowa–Sikorski lemma](../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/rasiowa-sikorski-lemma.md)
- [Relativizing derivations to a nonempty class](../axiomatic-set-theory/transitive-models-and-absoluteness/relativizing-derivations.md)
- [Cohen forcing Fn(I, 2, ℵ₀)](generic-extensions/cohen-forcing-conditions.md)
- [The generic model theorem](generic-extensions/generic-model-theorem.md)

## Expansion

A sound expansion adds separate pages for: the classes $\mathrm{OD}(s)$ and $\mathrm{HOD}(s)$ of
sets (hereditarily) ordinal definable from parameters in $s$, and the theorem that
$\mathrm{HOD}(s)$ is a transitive model of ZF when $s$ is the transitive closure of a singleton
(Koepke, Definition 115, Lemma 116, Theorem 117); the action of permutations of $\omega$ on
$\mathrm{Fn}(\omega \times \omega, 2, \aleph_0)$, which preserves density and genericity and fixes
$M[G]$ (Lemmas 119 and 121); the symmetry lemma that a condition forces a statement about ordinals,
finitely many $\dot a_i$ and $\dot A$ exactly when its image forces the permuted statement
(Lemma 122); and the theorem that $A$ has no well-ordering in $N$ (Lemma 123). The relative
consistency then follows as for $\lnot$CH, using first that the consistency of ZF gives that of
ZFC. Symmetric submodels of generic extensions are an alternative route to the same result.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 1 (independence of AC from ZF; symmetric submodels may satisfy $\lnot$AC) and Section 19,
  Definition 115 through Theorem 124 (attributed to Paul Cohen),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
