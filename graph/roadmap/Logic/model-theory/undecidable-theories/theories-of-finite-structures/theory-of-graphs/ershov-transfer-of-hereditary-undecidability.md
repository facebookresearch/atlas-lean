# Uniform interpretability with parameters transfers hereditary undecidability

Let $\mathcal{L}_0$ and $\mathcal{L}_1$ be finite first-order languages (with equality), let $T_0$ be an $\mathcal{L}_0$-theory and $T_1$ an $\mathcal{L}_1$-theory (both closed under semantic consequence). Suppose $T_0$ is [interpretable with parameters](uniform-interpretability-of-theories.md) in $T_1$. If $T_0$ is [hereditarily undecidable](hereditarily-undecidable-theory.md) in Tarski's subtheory sense, then $T_1$ is [hereditarily undecidable](hereditarily-undecidable-theory.md) as an $\mathcal{L}_1$-theory.

## Remarks

The source's claims beyond the statement above. Tyrrell credits this theorem to Yu. L. Ershov, *Decision Problems and Constructivizable Models*, 1980, Chapter 5, §1.4, Theorem 2 (not read; unverified), and for eliminating the added constant symbols follows J. R. Shoenfield, *Recursion Theory*, 1993, Proposition 11.2 (not read; unverified) (Tyrrell 2023, pp. 113–114; 2023 preprint, pp. 3–4).

## Depends on

- [Uniform interpretability of classes and theories](uniform-interpretability-of-theories.md)
- [Hereditarily undecidable theory](hereditarily-undecidable-theory.md)
- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reduction map of an interpretation](reduction-map-of-an-interpretation.md)
- [Strict uniform interpretability transfers undecidability](strict-interpretability-transfers-undecidability.md)

## Expansion

Tyrrell's printed proof (thesis, Appendix A.2, Theorem A.14, pp. 113–114; arXiv:2212.12918v2, Section 2, Theorem 2.7, pp. 3–4) applies Lemma A.13 (arXiv Lemma 2.6) to the decoded class $\mathbb{K}_{T_0}^\circ$ (taking $\mathrm{Th}(\mathbb{K}_{T_0}^\circ; \mathcal{L}_0)$ to be strictly interpretable in $T_1$ or a subtheory), although models of an arbitrary subtheory of $T_1$ need not satisfy the correctness conditions required to decode an $\mathcal{L}_0$-structure, and theory-level strict transfer does not cover models of $\mathrm{Th}(\mathbb{K}_{T_0}^\circ; \mathcal{L}_0)$ outside $\mathbb{K}_{T_0}^\circ$. A good expansion follows a complete printed proof (such as Yu. L. Ershov, *Decision Problems and Constructivizable Models*, 1980, Chapter 5, §1.4, Theorem 2, not read; unverified) or links a settled class-level strict transfer page, and retires this node.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.2, Theorem A.14 and its proof, pp. 113–114.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, Theorem 2.7 and its proof, pp. 3–4; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
