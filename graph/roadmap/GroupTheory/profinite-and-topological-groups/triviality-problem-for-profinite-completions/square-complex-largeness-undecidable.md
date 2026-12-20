# Largeness is undecidable for fundamental groups of finite non-positively curved square complexes

There is a recursive sequence of finite, non-positively curved square complexes $X_n$ such that:

1. for each $n\in\mathbb{N}$, $X_n$ has a proper connected finite-sheeted covering space if and only if $\pi_1X_n$ is [large](large-group.md);
2. the set of natural numbers

$$
\{n\in\mathbb{N}\mid \pi_1X_n\text{ is large}\}
$$

is [recursively enumerable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) but not [recursive](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

In particular, there is no algorithm to determine whether or not the fundamental [group](../../group-basics/group.md) of a finite, non-positively curved square complex is [large](large-group.md).

## Depends on

- [Group](../../group-basics/group.md)
- [Large group](large-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [A group has a non-trivial finite quotient if and only if its triple free product is large](finite-quotient-iff-large-triple.md)
- [Having a proper finite-index subgroup is undecidable for finitely presented groups](proper-finite-index-subgroup-undecidable.md)

## Expansion

- Define a finite square complex as a finite $2$-dimensional cell complex whose $2$-cells are unit squares attached along edge paths of length $4$, and call it non-positively curved when the link of every vertex is a simplicial graph with no cycle of length less than $4$ (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).
- Define the fundamental group $\pi_1X$ of a connected square complex $X$ as the group of homotopy classes of loops at a base vertex under concatenation (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).
- Define a connected finite-sheeted covering of a connected square complex $X$ as a covering map $p:\tilde X\to X$ from a connected space $\tilde X$, given the square structure pulled back from $X$, whose fibres are finite, and call it proper, or non-trivial, when its fibres have more than one point (used without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).
- Prove that from a finite presentation of a group $G$ one can compute a compact non-positively curved square complex whose fundamental group has profinite completion isomorphic to $\widehat G$ (Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7, Proposition 7.5).
- Prove that from a connected finite non-positively curved square complex $Y$ one can compute a connected finite non-positively curved square complex whose fundamental group is $\pi_1Y*\pi_1Y*\pi_1Y$ (not covered in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).
- Prove that a group $G$ has a non-trivial finite quotient if and only if $G*G*G$ has one (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7, proof of Lemma 7.7).
- Prove that a connected finite complex $Y$ has a non-trivial connected finite-sheeted covering if and only if $\pi_1Y$ has a non-trivial finite quotient (stated without proof in Bridson and Wilton, 2015, arXiv:1401.2273v3, Section 7).

## Sources

- M. R. Bridson and H. Wilton, "The triviality problem for profinite completions", Inventiones Mathematicae 202 (2015), no. 2, 839–874, https://doi.org/10.1007/s00222-015-0578-8; arXiv:1401.2273v3, Section 7, Corollary 7.8 and the sentence preceding it; Section 7, Proposition 7.5.
- Bridson and Wilton, arXiv:1401.2273v3 (2015), read; published as the work cited above.
