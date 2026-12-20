# Cohen's relative consistency of the negation of CH

If ZFC is consistent, then ZFC + $\lnot$CH is consistent. Here consistency is the syntactic notion
for first-order theories and CH is the sentence of the language of set theory expressing
$2^{\aleph_0} = \aleph_1$; so, if ZFC is consistent, CH is not derivable in ZFC.

The hypothesis is only the consistency of ZFC, not the existence of a countable transitive model
of ZFC: such a model is a standard model, whose members are well-founded sets and whose membership
relation is $\in$, and the existence of a standard model of ZFC is a stronger assumption. The proof works in the theory obtained from ZFC by adding a
constant $M$ with the axioms "$M$ is countable and transitive" and $\varphi^M$ for each axiom
$\varphi$ of ZFC, which is consistent if ZFC is. There it takes an $M$-generic filter $G$ on
$\mathrm{Fn}(\omega_2^M \times \omega, 2, \aleph_0)^M$; then $M[G]$ satisfies each axiom of ZFC and
$\lnot$CH, so a derivation of a contradiction from finitely many axioms of ZFC + $\lnot$CH would,
relativized to $M[G]$, give a contradiction in that consistent theory. This is the second half of the
[independence of the continuum hypothesis](../../cardinal-arithmetic/continuum-hypothesis/independence-of-the-continuum-hypothesis.md).

## Depends on

- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [The continuum hypothesis as a sentence of the language of set theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/ch-and-gch-sentences.md)
- [Consistent set of formulas](../../../Logic/first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

- [Consistency of a theory with a countable transitive model constant](../../axiomatic-set-theory/transitive-models-and-absoluteness/consistency-with-countable-transitive-model-constant.md)
- [Rasiowa–Sikorski lemma](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/rasiowa-sikorski-lemma.md)
- [Relativizing derivations to a nonempty class](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativizing-derivations.md)
- [The generic model theorem](generic-model-theorem.md)
- [Adding at least ℵ₂ Cohen reals violates CH in the extension](cohen-reals-violate-ch.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 1 (the statement of the independence results), Section 7, Theorem 40, Section 8 (the
  ground model situation), and Section 13, Theorem 79,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- T. Y. Chow, "A beginner's guide to forcing", in T. Y. Chow and D. C. Isaksen (eds.),
  *Communicating Mathematics*, Contemporary Mathematics 479, American Mathematical Society, 2009,
  pp. 25–40, <https://doi.org/10.1090/conm/479/09340>, cited from the accepted version,
  <https://arxiv.org/abs/0712.1320v2>: Section 3.3 and its
  footnote 3 (the existence of a standard model of ZFC is a stronger assumption than the
  consistency of ZFC).
