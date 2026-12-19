# One-sided non-flat variables reduce to flat sublanguages

The source first proves a non-effective existence theorem for a marker-modified formula, then obtains an effective satisfiability-preserving flat restriction only by a larger candidate construction and prefix/suffix gluing.

**Existence (Theorem 22).** Start with a [normalized negated containment constraint](negated-containment-normalization.md) after the easy cases and every two-sided non-flat variable have been removed. Fix the values of the flat needle variables assigned words shorter than $\lambda_{\mathrm{Flat}}$, restrict the others to longer words, and assume at least one such long variable remains in the needle. Let $z$ be a decomposed non-flat variable occurring only in the haystack. Then there exists a flat language $L_z^{\mathrm{Flat}}\subseteq L_z$ such that, whenever the branch has a model, some assignment with $z\mapsto w_z\in L_z^{\mathrm{Flat}}$ models the marker-modified formula $\varphi[z/z\#]$, in which every occurrence of $z$ is replaced by the term $z\#$ for a fresh letter $\#$. The paper states explicitly that Theorem 22 does not directly construct $L_z^{\mathrm{Flat}}$.

**Effective reduction.** The construction after Lemma 25 explores the bounded prefix tree without access to the unknown model and builds a larger flat candidate language. Applying the symmetric suffix construction and gluing the candidates as in Lemma 17 yields the effective flat restriction used by Algorithm 1. Together with soundness from $L'_z\subseteq L_z$ and completeness from Theorem 22 and the gluing argument, this combined construction preserves satisfiability of the branch.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)
- [Negated containment constraints normalize to decomposed languages](negated-containment-normalization.md)
- [Two-sided non-flat variables can be replaced by a fresh letter](negated-containment-eliminates-two-sided-non-flat-variables.md)

## Proof depends on

The construction uses the non-flat-to-butterfly direction of Fact 1 in the cited MFCS paper: a non-flat regular language contains $p\{u,v\}^*s$ for loops $u,v$ that are not powers of one word. Neither checked source proves or cites Fact 1, so this is recorded as an unsettled source dependency rather than linked as a settled prerequisite.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 3 (the hard-branch classification), Sections 5.1–5.2 (the $\Gamma$-expansion and prefix/suffix trees), Section 6, Theorem 22 and Lemmas 23–25, the effective construction after Lemma 25, Section 7, Algorithm 1, lines 5–13; Appendices B–C (full proofs of Lemmas 16–17 and 23–25).
