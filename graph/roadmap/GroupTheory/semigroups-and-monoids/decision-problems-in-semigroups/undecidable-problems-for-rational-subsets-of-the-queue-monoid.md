# Intersection, universality and recognizability of rational subsets of the queue monoid are undecidable

For rational subsets of the monoid of queue actions it is undecidable whether two of them intersect, whether one is the whole monoid, and whether one is recognizable, although membership in a rational subset is decidable in nondeterministic logarithmic space.

Let $\mathcal{Q}$ be the [monoid of queue actions](monoid-of-queue-actions.md) over an alphabet with at least two letters. Rational subsets of $\mathcal{Q}$ are the images of regular languages over $\Sigma$, as for the [rational subset membership problem](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/rational-subset-membership-problem.md), and are given by finite automata over $\Sigma$. A subset is *recognizable* if it is the preimage of a subset of a finite monoid under a homomorphism.

**Theorem (Huschenbett, Kuske and Zetzsche).** For rational subsets of $\mathcal{Q}$ (Theorem 8.4):

1. the class of rational subsets is not closed under intersection;
2. it is undecidable whether two given rational subsets have empty intersection;
3. it is undecidable whether a given rational subset equals $\mathcal{Q}$, and consequently inclusion and equality of rational subsets are undecidable;
4. it is undecidable whether a given rational subset is recognizable.

The source's proof transfers the corresponding results for rational relations in $\{a, b\}^\ast \times \{c, d\}^\ast$ through the isomorphism $\alpha$ onto the submonoid $\mathcal{R}$ of [the embedding page](product-of-two-free-monoids-embeds-in-the-queue-monoid.md): $\alpha$ maps rational relations to rational subsets and preserves intersections; a rational relation $S$ is the whole product exactly when $\alpha(S) \cup (\mathcal{Q} \setminus \mathcal{R}) = \mathcal{Q}$, where $\mathcal{Q} \setminus \mathcal{R}$ is recognizable and hence rational; and recognizability transfers by part 2 of that page.

By contrast, the uniform membership problem for rational subsets of $\mathcal{Q}$ is [NL-complete](rational-subset-membership-in-the-queue-monoid-is-nl-complete.md) (Theorem 8.2).

## Depends on

- [Monoid of queue actions](monoid-of-queue-actions.md)
- [Rational subset membership problem](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/rational-subset-membership-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The complexity class NL](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)

## Proof depends on

- [A product of two free monoids embeds in the queue monoid](product-of-two-free-monoids-embeds-in-the-queue-monoid.md), for the transfer of each problem from rational relations, the complement of $\mathcal{R}$ being recognizable in $\mathcal{Q}$
- [Undecidable problems for rational relations](../../../TheoryOfComputation/regular-languages/automata-and-expressions/rational-relations-and-transductions/undecidable-problems-for-rational-relations.md)

## Sources

- M. Huschenbett, D. Kuske and G. Zetzsche, "The monoid of queue actions", *Semigroup Forum* 95(3):475–508, 2017, doi:10.1007/s00233-016-9835-4; read as arXiv:1404.5479v1, <https://arxiv.org/abs/1404.5479v1>, whose numbering is used here: Theorems 8.2 and 8.4 and Proposition 8.3 in Section 8.
