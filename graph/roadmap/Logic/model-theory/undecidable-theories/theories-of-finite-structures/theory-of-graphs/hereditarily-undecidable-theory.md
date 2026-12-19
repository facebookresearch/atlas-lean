# Hereditarily undecidable theory

Let $L$ be a finite first-order language. A *theory* in $L$ is a set $T$ of $L$-sentences closed under logical consequence (that is, $T = \mathrm{Th}(\mathbb{K}_T; L)$ where $\mathbb{K}_T$ is the class of nonempty $L$-structures satisfying $T$). A *subtheory* of $T$ in $L$ is a theory $S$ in $L$ (closed under logical consequence) such that $S \subseteq T$.

A theory $T$ in $L$ is *hereditarily undecidable* (in Tarski's subtheory sense) if every subtheory $S$ of $T$ in $L$ is undecidable, that is, the set of codes of sentences in $S$ is not [decidable](../../decides-sentence-set.md) by a [multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) with respect to a fixed finite-alphabet sentence coding.

## Remarks

The source's claims beyond the statement above. Tyrrell defines a theory $T$ to be hereditarily undecidable when $T$ and every nonempty subtheory of $T$ in the same language is undecidable (2023, Appendix A, p. 108), taking theories to be closed under logical consequence ($S = \mathrm{Th}(\mathbb{K}_S; L)$, p. 114). Visser defines hereditary undecidability under his standing convention that all theories and subtheories are consistent and recursively enumerable in a finite signature (Section 2.1, p. 530; Section 2.3, p. 536). This subtheory notion differs from Nies's [hereditary undecidability of sentence sets](../../hereditarily-undecidable.md), where the intermediate set $X$ need not be deductively closed, and from Willard's [interpretability-based hereditary undecidability](../interpretability-and-hereditary-undecidability.md).

## Depends on

- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A, p. 108, and Appendix A.2, pp. 112–114.
- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, doi:10.1007/s00153-024-00911-y; read in the open-access published PDF at <https://research-portal.uu.nl/ws/portalfiles/portal/230468330/s00153-024-00911-y.pdf>: Section 2.1, p. 530, and Section 2.3, p. 536.
