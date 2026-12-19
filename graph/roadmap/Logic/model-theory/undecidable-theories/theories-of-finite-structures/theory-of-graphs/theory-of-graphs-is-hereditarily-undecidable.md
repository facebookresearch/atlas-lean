# The theory of graphs is hereditarily undecidable

Let $\mathcal{G}$ be the class of all nonempty [undirected graphs](first-order-theory-of-graphs.md), and let $\mathrm{Th}(\mathcal{G})$ be its [first-order theory](first-order-theory-of-graphs.md) in the language $\{E\}$ with equality.

1. $\mathrm{Th}(\mathcal{G})$ is [hereditarily undecidable](hereditarily-undecidable-theory.md) in Tarski's subtheory sense: every subtheory of $\mathrm{Th}(\mathcal{G})$ in the language of graphs (closed under semantic consequence) is undecidable.
2. For every finite first-order language $\mathcal{L}_1$ and every $\mathcal{L}_1$-theory $T$ (closed under semantic consequence) in which $\mathrm{Th}(\mathcal{G})$ is [interpretable with parameters](uniform-interpretability-of-theories.md) (that is, $\mathcal{G}$ is uniformly interpretable with parameters in the class of nonempty models of $T$), $T$ is [hereditarily undecidable](hereditarily-undecidable-theory.md), and in particular undecidable.

## Remarks

The source's claims beyond the statement above. Tyrrell notes that $\mathrm{Th}(\mathcal{G})$ is not essentially undecidable because it has decidable models such as any finite nonempty graph (2023, Appendix A.2, p. 112), and states as Corollary A.15 (2023, p. 114) and Corollary 2.8 (2023 preprint, p. 4) that if the class of nonempty graphs is uniformly interpretable with parameters in a class $\mathbb{K}$ of fields, then $\mathrm{Th}(\mathbb{K}; \mathcal{L}_r)$ is hereditarily undecidable. For Willard's statements on $\mathrm{Th}(\mathcal{G})$ in his interpretability ordering $\leq$, see [The theory of graphs is hereditarily undecidable in Willard's interpretability ordering](theory-of-graphs-is-hereditarily-undecidable-in-willards-ordering.md) and [The theory of graphs is the maximum element of the interpretability ordering](theory-of-graphs-is-maximum-for-interpretability.md).

## Depends on

- [The first-order theory of graphs](first-order-theory-of-graphs.md)
- [Hereditarily undecidable theory](hereditarily-undecidable-theory.md)
- [Uniform interpretability of classes and theories](uniform-interpretability-of-theories.md)
- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The theory of graphs is undecidable](theory-of-graphs-is-undecidable.md)
- [A finitely axiomatizable undecidable theory is hereditarily undecidable](finitely-axiomatizable-undecidable-theory-is-hereditarily-undecidable.md)
- [Uniform interpretability with parameters transfers hereditary undecidability](ershov-transfer-of-hereditary-undecidability.md)
- [Is Finitely Axiomatizable coe finset](../../is-finitely-axiomatizable-coe-finset.md)

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.2, p. 112, Theorem A.14, pp. 113–114, and Corollary A.15, p. 114.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, Theorem 2.7 and Corollary 2.8, pp. 3–4; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
