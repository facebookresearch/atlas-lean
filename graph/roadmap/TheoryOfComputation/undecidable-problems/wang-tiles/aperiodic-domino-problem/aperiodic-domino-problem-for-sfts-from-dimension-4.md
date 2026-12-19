# The aperiodic domino problem for subshifts of finite type is Σ¹₁-complete in dimension at least 4

For every $d \ge 4$, deciding whether the subshift of $\Sigma^{\mathbb{Z}^d}$ defined by a given finite set of forbidden patterns contains an aperiodic configuration is $\Sigma^1_1$-complete; the problem lies outside the arithmetical hierarchy and is in particular undecidable.

**Theorem.** Let $d \ge 4$. The [aperiodic domino problem](aperiodic-domino-problem.md) for $\mathbb{Z}^d$ [subshifts of finite type](subshifts-and-the-aperiodic-domino-problem.md), whose input is a finite family $\mathcal{F}$ of $d$-dimensional patterns and whose question is whether $X_{\mathcal{F}}$ contains a configuration with no nonzero period, is [$\Sigma^1_1$-complete](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md) under many-one reductions.

The source leaves the three-dimensional case for subshifts of finite type open (Sections 1 and 6).

## Depends on

- [The aperiodic domino problem](aperiodic-domino-problem.md)
- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The aperiodic domino problem is in Σ¹₁ in every dimension](aperiodic-domino-problem-is-in-sigma-1-1.md)
- [The aperiodic domino problem for four-dimensional subshifts of finite type is Σ¹₁-complete](aperiodic-domino-problem-for-z4-sfts.md)

## Expansion

A good expansion links a page for the step that carries the four-dimensional case to every $d > 4$. The source states that step in one line after Theorem 17 and spells it out, for sofic subshifts, in the case $d > 3$ of the proof of Theorem 11.

The step lifts the four-dimensional construction to $\mathbb{Z}^d$ and fills the extra dimensions with aperiodicity, by taking the product of that lift with the $\mathbb{Z}^d$ lift of an aperiodic $\mathbb{Z}^{d-2}$ subshift, which for this case must itself be of finite type. The product has an aperiodic configuration exactly when the four-dimensional subshift has one, because the lifted aperiodic factor leaves only the periodicity vectors supported on the dimensions the construction already controls.

## Remarks

The source's claims beyond the statement above.

Callard and Hellouin de Menibus, Section 1: "This question was (to the best of our knowledge) first explored in [8]: the authors proved that **AD** is $\Pi_1^0$-complete for $\mathbb{Z}^2$ subshifts", with a footnote, "on SFTs, but as [8, Theorem 1] applies to any $\mathbb{Z}^2$ subshift, the result also holds for $\mathbb{Z}^2$ effective subshifts." Their reference [8] is A. Grandjean, B. Hellouin de Menibus and P. Vanier, "Aperiodic points in $\mathbb{Z}^2$-subshifts", *45th International Colloquium on Automata, Languages, and Programming (ICALP 2018)*, LIPIcs 107, pp. 128:1–128:13, 2018, doi:[10.4230/LIPIcs.ICALP.2018.128](https://doi.org/10.4230/LIPIcs.ICALP.2018.128).

On dimension three, Section 1: "For SFTs on $\mathbb{Z}^3$, we conjecture that **AD** is in the arithmetical hierarchy for reasons that are specific to SFTs, and provide a few pointers in conclusion." Section 6 opens: "The main remaining question is, of course, the case of $\mathbb{Z}^3$ SFTs."

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Theorem 17 with the sentence after it on $d > 4$, the case $d > 3$ of the proof of Theorem 11, and the summary table and conjecture in Sections 1 and 6.
