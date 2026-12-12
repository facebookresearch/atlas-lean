# The bi-infinite Post correspondence problem is in Σ⁰₂ but not in Π⁰₁

Let $A$ and $B$ be finite alphabets and let $h,g:A^*\to B^*$ be morphisms. A *bi-infinite word* over $A$ is a sequence $w=(w(i))_{i\in\mathbb Z}$. The *bi-infinite Post correspondence problem* ($\mathbb Z\mathrm{PCP}$) asks whether there is such a $w$ whose concatenated images agree up to an integer shift: for some $S\in\mathbb Z$,

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

**Theorem (Finkel, Halava, Harju and Sahla).** The set of codes of morphism pairs $(h,g)$ with a solution to $\mathbb Z\mathrm{PCP}$ belongs to $\Sigma^0_2\setminus\Pi^0_1$.

For a fixed shift $S$, existence of a solution is a $\Pi^0_1$ property. An unrestricted instance is positive exactly when there exists an integer $S$ for which its fixed-shift instance is positive, giving the $\Sigma^0_2$ upper bound. On the other hand, the halting problem many-one reduces to $\mathbb Z\mathrm{PCP}$, so its $\Sigma^0_1$-hardness excludes membership in $\Pi^0_1$.

The source places no nonerasing condition on $h$ and $g$. It does not separately discuss the case where concatenating the images of a candidate fails to produce a bi-infinite word.

## Depends on

- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [For a fixed shift, the bi-infinite Post correspondence problem is in $\Pi^0_1$](fixed-shift-bi-infinite-pcp-is-in-pi01.md)
- [The bi-infinite Post correspondence problem is $\Sigma^0_1$-hard](bi-infinite-pcp-is-sigma01-hard.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)

## Remarks

The source's claims beyond the statement above. It conjectures that $\mathbb Z\mathrm{PCP}$ is in $\Sigma^0_2\setminus(\Pi^0_1\cup\Sigma^0_1)$, so whether it lies strictly at the second level of the arithmetical hierarchy remains open (after Theorem 5.2, p. 10). It does not claim $\Sigma^0_2$-hardness or completeness.

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023), article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): Problem 1.2 and the equality-up-to-shift convention, p. 2; Section 5, especially Problem 5.1, the proof and statement of Theorem 5.2, and the finite-window formulation after it, pp. 9–10. Read in the published open-access version.
