# The bi-infinite Post correspondence problem is in Σ⁰₂ but not in Π⁰₁

Let $n,m\ge 1$ be part of the instance, put $A_n=\{1,\ldots,n\}$ and
$B_m=\{1,\ldots,m\}$, and let $h,g:A_n^*\to B_m^*$ be morphisms. For a bi-infinite word
$w=(w(i))_{i\in\mathbb Z}$, put the boundary between the images of $w(-1)$ and $w(0)$ between
output positions $-1$ and $0$, and concatenate blocks in both directions. The *bi-infinite Post
correspondence problem* ($\mathbb Z\mathrm{PCP}$) asks whether there is a $w$ for which both images
are bi-infinite and, for some $S\in\mathbb Z$,

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

**Theorem (Finkel, Halava, Harju and Sahla).** Under an effective coding that includes $n$, $m$
and the finite lists of morphism images, the set of codes of instances with a solution to
$\mathbb Z\mathrm{PCP}$ belongs to $\Sigma^0_2\setminus\Pi^0_1$.

Uniformly in the code of $(S,n,m,h,g)$, existence of a solution at the fixed shift $S$ is a
$\Pi^0_1$ property. An unrestricted instance is positive exactly when there exists an integer
$S$ for which that uniformly coded fixed-shift instance is positive, giving the $\Sigma^0_2$ upper
bound. On the other hand, the halting problem many-one reduces to $\mathbb Z\mathrm{PCP}$, so
$\Sigma^0_1$-hardness and closure under computable precomposition exclude membership in
$\Pi^0_1$.

The source states the morphism problem without spelling out the output origin or the case where
erasing images fail to concatenate to a bi-infinite word. The fixed boundary and
bi-infinite-image requirement above make its literal equality at all positions unambiguous.

## Depends on

- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Uniform fixed-shift bi-infinite PCP is in $\Pi^0_1$](fixed-shift-bi-infinite-pcp-is-in-pi01.md)
- [The bi-infinite Post correspondence problem is $\Sigma^0_1$-hard](bi-infinite-pcp-is-sigma01-hard.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [The hierarchy is closed under computable precomposition](../../degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)
- [$\Sigma_1$ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md)

## Remarks

The source's claims beyond the statement above. “Finally, we conjecture that the complexity of
the ZPCP is in $\Sigma^0_2\setminus(\Pi^0_1\cup\Sigma^0_1)$, hence at the second level of the
arithmetical hierarchy” (after Theorem 5.2, p. 10). A later unrefereed preprint, Finkel and Halava,
*On the Complexity of the Bi-infinite Post Correspondence Problem*, arXiv:2606.10930v1,
submitted June 9, 2026, claims a proof of that conjecture.

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post
  correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023),
  article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): Problem 1.2 and the
  equality-up-to-shift convention, p. 2; Section 5, especially Problem 5.1, the uniform
  fixed-shift argument and Theorem 5.2, pp. 9–10. Read in the published open-access version.
- Olivier Finkel and Vesa Halava, *On the Complexity of the Bi-infinite Post Correspondence
  Problem*, arXiv:2606.10930v1, submitted June 9, 2026. Unrefereed preprint cited only for the
  dated status note in Remarks.
