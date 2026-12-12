# Logic of bunched implications

Propositional BI, the logic of bunched implications of O'Hearn and Pym: formulas and bunches, natural deduction and the sequent calculus LBI, conservativity, BI-algebras, and the elementary, Grothendieck and inconsistent-world resource semantics with their soundness, completeness and incompleteness results.

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](natural-deduction-for-bi.md)
- [Cut is admissible in NBI](cut-is-admissible-in-nbi.md)
- [The sequent calculus LBI](sequent-calculus-lbi.md)
- [Cut elimination for LBI](cut-elimination-for-lbi.md)
- [Conservativity over intuitionistic logic](conservativity-over-intuitionistic-logic/README.md)
- [BI-algebras](bi-algebras.md)
- [Soundness and completeness of BI for BI-algebras](soundness-and-completeness-for-bi-algebras.md)
- [Downward-closed sets of a preordered commutative monoid form a BI-algebra](downsets-of-a-preordered-monoid-form-a-bi-algebra.md)
- [Elementary Kripke resource models](elementary-kripke-resource-models.md)
- [Soundness of LBI for elementary Kripke resource models](soundness-of-elementary-resource-semantics.md)
- [Completeness of the elementary resource semantics without bottom](completeness-of-elementary-resource-semantics-without-bottom.md)
- [Incompleteness of the elementary resource semantics with bottom](elementary-resource-semantics-is-incomplete-with-bottom.md)
- [Grothendieck resource models](grothendieck-resource-models.md)
- [Persistence and the sheaf condition for BI forcing](locality-of-bi-forcing.md)
- [Replacing a bunch by its formula in LBI](lbi-bunch-as-formula.md)
- [Forcing on equivalence classes of BI formulas](grothendieck-bi-term-forcing.md)
- [Soundness and completeness of LBI for Grothendieck resources](lbi-validity-on-grothendieck-resources.md)
- [Kripke resource models with an inconsistent world](kripke-resource-models-with-inconsistency.md)
- [Soundness of LBI for Kripke resource models with an inconsistent world](soundness-of-lbi-for-kripke-resource-models-with-inconsistency.md)
- [Categorical semantics of BI](categorical-semantics-of-bi.md)
- [Relational semantics and resource tableaux for BI](relational-semantics-and-resource-tableaux-for-bi.md)
- [Relations between NBI, LBI and multiplicative linear logic](relations-between-nbi-lbi-and-mill.md)
- [Bunched typing and resource calculi](bunched-typing-and-resource-calculi/README.md)

BI combines intuitionistic propositional logic with multiplicative intuitionistic linear logic: an additive conjunction and implication and a multiplicative conjunction and implication sit side by side, so that contexts ("bunches") are built with two different combining operations. BI is closely connected with the propositional fragment of separation logic. LBI is complete for BI-algebras and for Grothendieck resource models; for the elementary semantics completeness holds without $\bot$ and fails with it; for resource models with an inconsistent world this topic states soundness for LBI, while the completeness results of Galmiche, Méry and Pym for them concern the tableau calculus TBI.

The literature on BI contains several algebraic and relational semantics, some of which capture only fragments of the logic or use more complex clauses for some connectives, such as Beth's clause for disjunction in the Grothendieck semantics. Galatos, Jipsen, Knudstorp and Ramanayake prove that provability in BI is undecidable, by encoding Wang tilings into the ternary relational semantics, and identify gaps in earlier publications claiming decidability; that result belongs with the other undecidable substructural calculi. Boolean BI, Classical BI and the non-commutative variant are separate logics and are not part of this topic.
- [The BI term resource monoid without bottom or disjunction](bi-disjunction-free-term-monoid.md)
- [Forcing in the BI term model without bottom or disjunction](bi-disjunction-free-term-forcing.md)
- [Elementary resource completeness without bottom or disjunction](bi-disjunction-free-completeness.md)
- [Closed branches in TBI](closed-branches-in-tbi.md)
- [Proofs in the resource tableau calculus TBI](proofs-in-the-resource-tableau-calculus-tbi.md)
- [Soundness of TBI for basic Grothendieck resource models](soundness-of-tbi-for-basic-grothendieck-resource-models.md)

## Sources

- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf>: Sections 1 and 2.
- A. V. Gheorghiu and D. J. Pym, "Semantical analysis of the logic of bunched implications", *Studia Logica* (2023), <https://doi.org/10.1007/s11225-022-10028-z>; read as arXiv:2210.05348v1, <https://arxiv.org/abs/2210.05348v1>: abstract, introduction and Section 6.
- P. Jipsen and T. Litak, "An algebraic glimpse at bunched implications and separation logic", preprint (2017), abstract. <https://arxiv.org/abs/1709.07063>
- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics, Schloss Dagstuhl, 2026, article 46, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>: abstract, Section 1 and Section 4.
- D. Pym, "A summary of the more recent papers on the completeness of the Logic of Bunched Implications", dated 2 November 2025, <https://www.cantab.net/users/david.pym/BI-completeness-papers.pdf>.

- [Plug congr](plug-congr.md)
