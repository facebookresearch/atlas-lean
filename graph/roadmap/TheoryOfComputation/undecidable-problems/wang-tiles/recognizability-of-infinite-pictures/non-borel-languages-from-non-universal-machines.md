# Non-universal Turing machines give non-Borel Büchi-recognizable picture languages

There is an injective computable transformation of Turing machines on infinite words that preserves universality and sends every non-universal machine, through the reduction to Büchi tiling systems, to a language of infinite pictures that is not Borel and whose complement is not analytic.

Let $\Sigma=\{a,b\}$, let $(M_z)_{z\in\mathbb N}$ and $(T_z)_{z\in\mathbb N}$ be the numberings of [Turing machines accepting infinite words](turing-machines-on-infinite-words.md) and of [Büchi tiling systems](tiling-systems-on-infinite-pictures.md) over $\Sigma$, let $H$ be the injective computable function of [Injective reductions from Turing machines on infinite words to Büchi tiling systems](reductions-from-turing-machines-to-tiling-systems.md), and give $\Sigma^{\omega,\omega}$ the topology of [infinite pictures](tiling-systems-on-infinite-pictures.md). Then some injective computable function $\theta\colon\mathbb N\to\mathbb N$ satisfies, for every $z$:

1. $L(M_{\theta(z)})=\Sigma^\omega$ if and only if $L(M_z)=\Sigma^\omega$, and then $L_B(T_{H(\theta(z))})=\Sigma^{\omega,\omega}$;
2. if $L(M_z)\ne\Sigma^\omega$, then $L_B(T_{H(\theta(z))})$ is not a Borel subset of $\Sigma^{\omega,\omega}$, a member of its Borel σ-algebra, and its complement $\Sigma^{\omega,\omega}\setminus L_B(T_{H(\theta(z))})$ is not analytic.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [Tiling systems and their acceptance conditions on infinite pictures](tiling-systems-on-infinite-pictures.md), for the numbering $(T_z)$ and the topology
- [Injective reductions from Turing machines on infinite words to Büchi tiling systems](reductions-from-turing-machines-to-tiling-systems.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Analytic sets](../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability

## Proof depends on

- [Injective reductions from Turing machines on infinite words to Büchi tiling systems](reductions-from-turing-machines-to-tiling-systems.md)

## Expansion

A good expansion adds pages for an $\omega$-language accepted by a one-counter automaton that is $\boldsymbol{\Sigma}^1_1$-complete in the topological sense (Finkel's 2003 paper), and for the shuffle of $\omega$-languages and the construction of $\theta$, and links pinned Mathlib's `Continuous.measurable` for preimages of Borel sets under continuous maps and `MeasureTheory.AnalyticSet.measurableSet_of_compl` for Suslin's theorem that a set both analytic and co-analytic is Borel.

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: the proofs of Theorems 5.11 and 5.13.
- O. Finkel, "Borel hierarchy and omega context free languages", *Theoretical Computer Science* 290(3) (2003) 1385–1405, for the $\boldsymbol{\Sigma}^1_1$-complete one-counter $\omega$-language (not read; unverified).
