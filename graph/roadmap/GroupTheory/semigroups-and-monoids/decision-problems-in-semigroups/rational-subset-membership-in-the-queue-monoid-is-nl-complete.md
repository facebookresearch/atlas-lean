# Rational subset membership in the queue monoid is NL-complete

Let $\mathcal{Q}$ be the [monoid of queue actions](monoid-of-queue-actions.md) over an alphabet with at least two letters. Rational subsets of $\mathcal{Q}$ are the images of regular languages over $\Sigma$, as for the [rational subset membership problem](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/rational-subset-membership-problem.md), and are given by finite automata over $\Sigma$. A subset is *recognizable* if it is the preimage of a subset of a finite monoid under a homomorphism.

The following problem is NL-complete: given a word $w$ and a nondeterministic finite automaton $\mathcal A$ over $\Sigma$, decide whether some word $v$ accepted by $\mathcal A$ represents the same element of $\mathcal{Q}$ as $w$.

## Depends on

- [Monoid of queue actions](monoid-of-queue-actions.md)
- [Rational subset membership problem](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/rational-subset-membership-problem.md)
- [The complexity class NL](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

The source builds in logarithmic space a deterministic automaton accepting the words equivalent to $w$ (Lemma 8.1) and decides the nonemptiness of its intersection with the language of $\mathcal A$ on the fly; hardness comes from the embedding of a free monoid in $\mathcal{Q}$ and the NL-hardness of rational subset membership for free monoids. A good expansion has pages for Lemma 8.1 and for these two facts.

## Sources

- M. Huschenbett, D. Kuske and G. Zetzsche, "The monoid of queue actions", *Semigroup Forum* 95(3):475–508, 2017, doi:10.1007/s00233-016-9835-4; read in the arXiv preprint arXiv:1404.5479, <https://arxiv.org/abs/1404.5479v1>, whose numbering is used here: Lemma 8.1 and Theorem 8.2 in Section 8, with their proofs.
