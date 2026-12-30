# Acceptance of a coded run by a tiling system is arithmetical

Coding infinite pictures and runs of tiling systems by infinite words, the relation saying that a word codes an accepting run on the picture coded by another word is arithmetical, uniformly in the index of the tiling system.

Let $\Sigma=\{a,b\}$ and fix a recursive bijection $\beta\colon(\mathbb N\setminus\{0\})^2\to\mathbb N\setminus\{0\}$. For $\sigma\in\Sigma^\omega$ let $p_\sigma$ be the $\omega$-picture with $p_\sigma(i,j)=\sigma(\beta(i,j))$ for all $i,j\ge1$, so that every $\omega$-picture over $\Sigma$ is $p_\sigma$ for exactly one $\sigma$. Let $(T_z)_{z\in\mathbb N}$ be the numbering of [Büchi tiling systems](tiling-systems-on-infinite-pictures.md) over $\Sigma$, and $Q_z$ the set of states of $T_z$. Through a recursive bijection between $\mathbb N^2$ and $\mathbb N$ and a coding of the elements of $Q_z$ by binary words of one length, computed from $z$, code each map $\omega\times\omega\to Q_z$ by a word in $\{0,1\}^\omega$. Then the relation between $z\in\mathbb N$, $\sigma\in\Sigma^\omega$ and $\rho\in\{0,1\}^\omega$ saying that $\rho$ codes a Büchi-accepting run of $T_z$ on $p_\sigma$ is expressed by an arithmetical formula, that is, one with quantifiers over natural numbers only; so is the relation for E-accepting runs.

## Depends on

- [Tiling systems and their acceptance conditions on infinite pictures](tiling-systems-on-infinite-pictures.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for arithmetical formulas
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds a page for each case from a source that proves it. Finkel asserts both cases in the proofs of Theorems 5.6 and 5.11 and, for the Büchi case, refers to Altenbernd, Thomas and Wöhrle, Section 2.4.

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: the proof of Theorem 5.6 for Büchi-accepting runs, where Altenbernd, Thomas and Wöhrle are cited for it, and the proof of Theorem 5.11 for E-accepting runs.
- J.-H. Altenbernd, W. Thomas and S. Wöhrle, "Tiling Systems over Infinite Pictures and Their Acceptance Conditions", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003, Section 2.4 (not read; unverified).
