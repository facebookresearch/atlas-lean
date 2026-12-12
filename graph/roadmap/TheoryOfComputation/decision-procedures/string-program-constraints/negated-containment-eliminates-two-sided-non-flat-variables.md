# Two-sided non-flat variables can be replaced by a fresh letter

A non-flat variable that occurs in both the needle and the haystack of a negated containment constraint can be eliminated by replacing all its occurrences with one fresh letter.

**Theorem.** Let

$$
\varphi=\neg\operatorname{Contains}(N,H)\wedge\Phi_L
$$

be a [negated string containment constraint](negated-containment-constraints.md), and let $z$ occur in both $N$ and $H$. Suppose its regular language $L_z$ is [non-flat](negated-containment-flat-regular-languages.md). For a letter $\#\notin\Sigma\cup X$, let

$$
\varphi_{\#}=\neg\operatorname{Contains}(N[z/\#],H[z/\#])\wedge\Phi_L,
$$

where every occurrence of $z$ in both terms is replaced by the literal letter $\#$. Then $\varphi$ and $\varphi_{\#}$ are equisatisfiable.

## Depends on

- [Negated string containment constraints](negated-containment-constraints.md)
- [Flat regular languages for negated containment](negated-containment-flat-regular-languages.md)

## Proof depends on

The proof uses the non-flat-to-butterfly direction of Fact 1 in the cited MFCS paper: from non-flatness of $L_z$ it obtains words $p,s,u,v$ with $p\{u,v\}^*s\subseteq L_z$ and $u,v$ not powers of a common word. Neither checked source proves or cites Fact 1, so this reliance is recorded as an unsettled source dependency rather than linked as a settled prerequisite.

## Sources

- Vojtěch Havlena, Michal Hečko, Lukáš Holík and Ondřej Lengál, "Negated string containment is decidable", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Article 56, 2025, doi:[10.4230/LIPIcs.MFCS.2025.56](https://doi.org/10.4230/LIPIcs.MFCS.2025.56); read in technical report arXiv:2506.22061v2 ([arXiv](https://arxiv.org/abs/2506.22061v2)): Section 4, Theorem 11 and Section 4.1, its proof, using Lemmas 13–14; Appendix A, full proof of Lemma 13.
