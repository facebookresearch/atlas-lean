# PAC and PRC fields are finitely undecidable

Every pseudo-algebraically closed field and every pseudo-real closed field is finitely undecidable in the language of rings: no finitely axiomatized part of its theory is decidable. In particular no such field is finitely axiomatizable.

**Setting.** A field $K$ is *pseudo-algebraically closed* (PAC) if every geometrically irreducible $K$-variety has a $K$-rational point, and *pseudo-real closed* (PRC) if every geometrically irreducible variety over $K$ that has a smooth point in each real closure of $K$ has a $K$-rational point. Theories are taken in the language of rings.

**Theorem (Tyrrell).**

1. Every PAC field is [finitely undecidable](finitely-undecidable-theories.md) (Corollary 3.19).
2. Every PRC field is finitely undecidable (Corollary 4.16).

Moreover no PAC field is finitely axiomatizable, even among the PAC fields of the same characteristic and degree of imperfection (Theorem 3.21), and no PRC field is finitely axiomatizable (Corollary 4.17). A PRC field that is not formally real is PAC, so clause 2 extends clause 1.

## Depends on

- [Finitely undecidable theories](finitely-undecidable-theories.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The theory of graphs is hereditarily undecidable](../theories-of-finite-structures/theory-of-graphs-is-hereditarily-undecidable.md)
- [A class of fields that uniformly interprets all nonempty graphs has a hereditarily undecidable theory](fields-interpreting-all-graphs-are-hereditarily-undecidable.md)
- [No PAC field is finitely axiomatizable](no-pac-field-is-finitely-axiomatizable.md)

## Expansion

- Prove that for every PAC field $K$ and every finite set $\Sigma$ of sentences of the language of rings true in $K$, the class of nonempty graphs is uniformly interpretable in the class of PAC fields satisfying $\Sigma$ (Tyrrell, 2024, proof of Corollary 3.19).
- Prove that for every PRC field $K$ and every finite set $\Sigma$ of sentences of the language of rings true in $K$, the class of nonempty graphs is uniformly interpretable in the class of PRC fields satisfying $\Sigma$ (Tyrrell, 2024, proof of Corollary 4.16).
- Prove that a finitely axiomatizable complete theory in a finite language is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (used without proof in Tyrrell, 2024, Corollary 4.17).

## Sources

- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as arXiv:2212.12918v2, <https://arxiv.org/abs/2212.12918v2>, titled there "Finite Undecidability in Fields II: PAC, PRC and PpC Fields": Corollaries 3.19, 4.16 and 4.17, Theorems 3.18, 3.21, 4.15 and 5.10, and Sections 3–5 of arXiv:2212.12918v2.
