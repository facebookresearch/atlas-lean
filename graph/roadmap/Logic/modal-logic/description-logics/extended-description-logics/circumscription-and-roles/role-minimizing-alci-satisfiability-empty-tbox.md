# Role-minimizing ALCI concept satisfiability with empty TBox is undecidable

Given an ALCI concept and a role-minimizing ALCI cKB with empty TBox, there is no algorithm deciding whether the concept is satisfiable with respect to the cKB. Here no role name is fixed.

## Depends on

- [Circumscribed knowledge bases over ALCI](circumscribed-knowledge-bases-over-alci.md)
- [ALCI concepts](alci-concepts.md)
- [TBox](../../../alc-description-logic/tbox.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Quadrant tiling reduces to non-instance checking in role-minimizing ALCI with empty TBox](quadrant-tiling-in-role-minimizing-alci.md)
- [Non-instance checking reduces to concept satisfiability in a cKB](non-instance-reduces-to-concept-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

Lemma 29 reduces quadrant tiling to failure of the instance assertion $D(a)$ in a role-minimizing ALCI cKB with no TBox. Converting this to concept satisfiability adds only a minimized concept name and an assertion, without changing the empty TBox.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.3, Theorem 30 and Lemma 29 (pp. 753–754), Definition 23 (p. 747) and the second reduction after Definition 3 (p. 726).
