# Finite subtheories of the theory of the ordered real field are undecidable

Let $\mathcal{L}_{\mathrm{or}} = \{+, -, \times, 0, 1, \le\}$ be the first-order language of ordered rings (with sentences coded by natural numbers through a two-way computable coding), and let $T$ be a finite set of $\mathcal{L}_{\mathrm{or}}$-sentences such that $(\mathbb{R}; +, -, \times, 0, 1, \le) \models T$. Then:

1. the set of logical consequences $\{\varphi : T \models \varphi\}$ is undecidable;
2. the same holds for the extension of $T$ by the axioms stating that the characteristic of the field is $0$.

## Depends on

- [An ordered field](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Ziegler's subfields of the reals with definable integers](ziegler-subfield-of-reals-with-definable-integers.md)
- [Ultraproduct of subfields with prime-divisible extension degrees is relatively algebraically closed](ultraproduct-relatively-algebraically-closed.md)
- [Relatively algebraically closed subfields of real closed fields are real closed](relatively-algebraically-closed-subfield-of-real-closed-field.md)
- [Completeness of the theory of real closed ordered fields](completeness-of-real-closed-fields.md)
- [Definable integers or polynomial rings make the theory of a field hereditarily undecidable](../../undecidable-theories/theories-of-fields/definable-integers-give-hereditary-undecidability.md)
- [Łoś's theorem for first-order sentences](los-theorem-for-sentences.md)
- [Diagonal Embedding](../../categoricity-and-stability/diagonal-embeddings-into-ultrapowers/diagonal-embedding.md)

## Sources

- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", arXiv:2012.03250v2 (26 May 2021), <https://arxiv.org/abs/2012.03250v2> (published in *Dick de Jongh on Intuitionistic and Provability Logics*, Outstanding Contributions to Logic 28, Springer, 2024, pp. 353-377, doi:10.1007/978-3-031-47921-2_12 (not read; unverified)): §8, Theorem 5, p. 24. The preprint, which is unrefereed, remarks that the result follows easily from Ziegler's proof.
- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509-532, 2025, doi:10.1017/jsl.2023.73, <https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/FD28F4C52FA9926B68BF4278DDEE2751/S0022481223000737a.pdf/finite_undecidability_in_nip_fields.pdf>: §1, Corollary 1.8, p. 511 (for every finite expansion of the language of rings), and §2, Theorem 2.1 and the proof of Corollary 2.2, pp. 511-512 (the ring-language result, whose construction this page uses). The result above is derived here.
