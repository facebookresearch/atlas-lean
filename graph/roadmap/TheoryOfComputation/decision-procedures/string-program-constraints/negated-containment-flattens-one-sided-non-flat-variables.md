# One-sided non-flat variables reduce to flat sublanguages

In every hard normalized branch of the negated-containment decision procedure, each remaining non-flat haystack variable can be restricted to an effectively constructed flat sublanguage without changing satisfiability.

**Theorem.** Start with a [normalized negated containment constraint](negated-containment-normalization.md) after the easy length case has been removed and every two-sided non-flat variable has been [replaced by a fresh letter](negated-containment-eliminates-two-sided-non-flat-variables.md). Fix the finitely many values of the flat needle variables whose assigned words are shorter than the source's bound $\lambda_{\mathrm{Flat}}$, and restrict the remaining needle variables to longer words. Then for each decomposed non-flat variable $z$ occurring only in the haystack, the procedure effectively constructs a flat language $L'_z\subseteq L_z$ such that restricting $z$ to $L'_z$ preserves satisfiability of that branch.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)
- [Negated containment constraints normalize to decomposed languages](negated-containment-normalization.md)
- [Two-sided non-flat variables can be replaced by a fresh letter](negated-containment-eliminates-two-sided-non-flat-variables.md)

## Proof depends on

None.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 3 (the hard-branch classification), Sections 5.1–5.2 (the $\Gamma$-expansion and prefix/suffix trees), Section 6, Theorem 22 and Lemmas 23–25, the effective construction after Lemma 25, Section 7, Algorithm 1, lines 5–13; Appendices B–C (full proofs of Lemmas 16–17 and 23–25).
