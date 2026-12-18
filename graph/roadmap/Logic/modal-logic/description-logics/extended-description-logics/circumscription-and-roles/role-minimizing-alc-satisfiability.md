# Role-minimizing ALC concept satisfiability is undecidable

Given an ALC concept and a role-minimizing ALC cKB, there is no algorithm deciding whether the concept is satisfiable with respect to the cKB. Here no role name is fixed and a TBox is allowed.

## Depends on

- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Quadrant tiling reduces to non-instance checking in role-minimizing ALC](quadrant-tiling-in-role-minimizing-alc.md)
- [Non-instance checking reduces to concept satisfiability in a cKB](non-instance-reduces-to-concept-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

Lemma 27 takes a quadrant tiling instance to a cKB and an assertion $D(a)$ that fails in some preferred model exactly when the instance is tileable. The reduction from non-instance checking to concept satisfiability adds only a minimized concept name and an ABox assertion, so it preserves the restriction on fixed role names.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, Theorem 28 and Lemma 27 (pp. 751–752), Definition 23 (p. 747) and the second reduction after Definition 3 (p. 726).
