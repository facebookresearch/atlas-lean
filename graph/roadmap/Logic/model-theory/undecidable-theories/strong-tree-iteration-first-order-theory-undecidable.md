# The first-order theory of the strong tree iteration of the successor structure is undecidable

For the successor structure of the natural numbers, the first-order theory of its strong tree iteration with the equal-level relation, with first-order quantifiers on siblings, is undecidable; so the decidability of chain logic over weak iterations does not transfer to strong ones.

**Theorem (Spelten, Thomas and Winter).** Let $\mathcal{S} = (\mathbb{N}, \mathrm{Suc})$, and let $\mathcal{S}^*_E$ be its [strong tree iteration with the equal-level relation](tree-iterations-with-the-equal-level-relation.md). The first-order theory of $\mathcal{S}^*_E$ with FO on siblings is undecidable (Theorem 13). Consequently its chain theory is undecidable too.

The source contrasts this with Theorem 12: for an admissible structure $\mathcal{M}$ (one with two singleton predicates naming elements $0$ and $1$) whose $\mathcal{L}$-theory is decidable, the chain theory of the weak iteration $\mathcal{M}^\#_E$ with $\mathcal{L}$ on siblings is decidable.

## Depends on

- [Tree iterations with the equal-level relation](tree-iterations-with-the-equal-level-relation.md)
- [Complete theory of a first-order structure](../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Termination of two-counter machines reduces to the first-order theory of the strong tree iteration](two-counter-termination-reduces-to-strong-tree-iteration.md)
- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures and path logics with synchronization", in *Proceedings 13th International Workshop on Verification of Infinite-State Systems (INFINITY 2011)*, Electronic Proceedings in Theoretical Computer Science 73, 2011, pp. 20–34, doi:10.4204/EPTCS.73.5; read as arXiv:1111.3107v1, <https://arxiv.org/abs/1111.3107v1>: Theorems 12 and 13 and Section 5 of arXiv:1111.3107v1.
