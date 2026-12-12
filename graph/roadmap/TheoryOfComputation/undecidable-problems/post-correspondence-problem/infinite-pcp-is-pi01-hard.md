# The nonerasing infinite Post correspondence problem is Π⁰₁-hard

Every set $B \subseteq \mathbb{N}$ in the [arithmetical class](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) $\Pi^0_1$ many-one reduces to the set $\omega\mathrm{PCP}_{\mathrm{ne}}$ of valid codes of the [nonerasing instances](nonerasing-infinite-pcp-instances.md) of the infinite Post correspondence problem that have an infinite solution: there is a total computable function $f : \mathbb{N} \to \mathbb{N}$ such that for every $x \in \mathbb{N}$, $x \in B$ if and only if $f(x) \in \omega\mathrm{PCP}_{\mathrm{ne}}$.

## Depends on

- [Nonerasing instances of the infinite Post correspondence problem](nonerasing-infinite-pcp-instances.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

The result is due to Finkel (2015), whose proof was not read; the sources read state it only as part of $\Pi^0_1$-completeness. A good expansion gives the reduction itself, from a $\Pi^0_1$-complete problem such as the [emptiness index set](../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md) to the infinite Post correspondence problem, with each step taken from a source that settles it, and keeps the coding of the page on nonerasing instances: a number that is not a valid code is not in $\omega\mathrm{PCP}_{\mathrm{ne}}$.

## Remarks

The source's claims beyond the statement above. The source states hardness only as part of $\Pi^0_1$-completeness: "It has been proved that the infinite PCP is not "more complex" than the PCP with respect to the arithmetical hierarchy, see [7], where it was proved that the infinite PCP is Π⁰₁-complete as the PCP is known to be Σ⁰₁-complete." (Introduction), where [7] is Finkel's paper below.

## Sources

- Olivier Finkel, "The exact complexity of the infinite Post Correspondence Problem", *Information Processing Letters* 115(6–8):609–611, 2015, doi:[10.1016/j.ipl.2015.02.009](https://doi.org/10.1016/j.ipl.2015.02.009), the original proof. Not read: its open-access copy on HAL could not be opened from the authoring environment, so only its bibliographic data (from Crossref) are used, and its exact formulation is not checked here.
- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023), article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008); read in arXiv:2111.04484v3 ([arXiv](https://arxiv.org/abs/2111.04484v3)), whose numbering is used: the Introduction (the paragraph quoted above), which states the result as established.
