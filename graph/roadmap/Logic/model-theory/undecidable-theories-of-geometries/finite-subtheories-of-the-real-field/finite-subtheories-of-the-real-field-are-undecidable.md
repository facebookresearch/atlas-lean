# Finite subtheories of the theory of the real field are undecidable

Let $\mathcal{L}_r = \{+, -, \times, 0, 1\}$ be the first-order language of rings (with sentences coded by natural numbers through a two-way computable coding), and let $T$ be a finite set of $\mathcal{L}_r$-sentences such that $(\mathbb{R}; +, -, \times, 0, 1) \models T$. Then:

1. the set of logical consequences $\{\varphi : T \models \varphi\}$ is undecidable, so the [complete theory](../../../first-order-logic/theory-of-structure.md) of $(\mathbb{R}; +, -, \times, 0, 1)$ in $\mathcal{L}_r$ is [finitely undecidable](../../undecidable-theories/theories-of-fields/finitely-undecidable-theories.md);
2. the same holds for the extension of $T$ by the axioms stating that the characteristic of the field is $0$.

## Remarks

The source's claims beyond the statement above. Ziegler's Corollary 1 (Beeson translation, §1, pp. 1-2) and Tyrrell's Corollary 2.2 (JSL 90(2), 2025, p. 512; DPhil thesis, Corollary 3.1.3, pp. 41-42) establish finite undecidability in $\mathcal{L}_r$ also for $\mathbb{C}$ ($\mathrm{ACF}_0$), $\widetilde{\mathbb{F}_p(t)}$ ($\mathrm{ACF}_p$), and $\mathbb{Q}_p$ ($p\mathrm{CF}$). As consequences of the real case, the first-order theory of Euclidean fields, and the theories of Pythagorean fields and of Pythagorean fields of characteristic $0$, are undecidable (Ziegler, Beeson translation, Introduction, p. 1; Beklemishev, Dmitrieva and Makowsky, arXiv:2012.03250v2, §6, Corollary 1, p. 17, and §9, Proposition 5, p. 25). The characteristic-$0$ case is stated only in the preprint, which is unrefereed.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Finitely undecidable theories](../../undecidable-theories/theories-of-fields/finitely-undecidable-theories.md)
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

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509-532, 2025, doi:10.1017/jsl.2023.73, <https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/FD28F4C52FA9926B68BF4278DDEE2751/S0022481223000737a.pdf/finite_undecidability_in_nip_fields.pdf>: §2, Corollary 2.2, p. 512 (finite undecidability of $\mathrm{RCF}$ in $\mathcal{L}_r$; citing M. Ziegler, *Einige unentscheidbare Körpertheorien*, *L'Enseignement Mathématique* (2) 28:269-280, 1982, Corollary, p. 270 (not read; unverified)).
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: §3.1, Corollary 3.1.3, pp. 41-42.
- M. Ziegler, "Some Undecidable Field Theories" (English translation by M. Beeson of *Einige unentscheidbare Körpertheorien*, *Logic and Algorithmic*, Monographies de L'Enseignement Mathématique 30, Geneva, 1982, pp. 381-392 (not read; unverified)), <https://www.michaelbeeson.com/research/papers/Ziegler.pdf>: §1, Corollary 1, pp. 1-2.
- L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", arXiv:2012.03250v2 (26 May 2021), <https://arxiv.org/abs/2012.03250v2> (published in *Dick de Jongh on Intuitionistic and Provability Logics*, Outstanding Contributions to Logic 28, Springer, 2024, pp. 353-377, doi:10.1007/978-3-031-47921-2_12 (not read; unverified)): §6, Theorem 2, p. 17, and Corollary 1, p. 17, and §9, Proposition 5, p. 25. The preprint, which is unrefereed, remarks that clause (ii) of its Theorem 2, the extension by the characteristic-$0$ axioms, follows easily from Ziegler's proof; clause 2 above is derived here.
