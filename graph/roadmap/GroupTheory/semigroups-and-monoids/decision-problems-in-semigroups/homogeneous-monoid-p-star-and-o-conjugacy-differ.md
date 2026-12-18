# The relations p-star and o-conjugacy do not coincide in general

There is a finitely presented homogeneous monoid in which $\sim_p^{\ast}\ne\sim_o$. A monoid is homogeneous if it admits a [presentation](semigroup-presentations-and-the-word-problem.md) whose defining relations have sides of equal length.

For elements $r,s$ of a monoid $M$, $r\sim_p s$ means that $r=uv$ and $s=vu$ for some monoid elements $u,v$. The relation $\sim_p^{*}$ is the transitive closure of $\sim_p$: it relates the endpoints of a finite chain of $\sim_p$ steps. Elements $r,s\in M$ are $o$-conjugate, $r\sim_o s$, if there are $g,h\in M$ with $rg=gs$ and $hr=sh$.

## Depends on

- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)

## Proof depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Acceptance is equivalent to o-conjugacy in the homogeneous monoid construction](homogeneous-monoid-acceptance-iff-o-conjugacy.md)
- [Some finitely presented homogeneous monoid has undecidable o-conjugacy problem](homogeneous-monoid-undecidable-o-conjugacy.md)

## Expansion

- Prove that there is an algorithm for finitely presented homogeneous monoids that takes two words over the generating alphabet and decides whether the elements they represent are related by $\sim_p^{*}$ (Cain and Malheiro, Section 4.1).

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 4.2, Corollary 4.7; Section 4.1, decidability of $\sim_p^{*}$; Section 2.1 and Section 1, in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
