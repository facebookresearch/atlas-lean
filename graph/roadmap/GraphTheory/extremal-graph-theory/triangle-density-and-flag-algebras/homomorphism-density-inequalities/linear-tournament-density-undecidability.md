# Undecidability of linear tournament homomorphism density inequalities

No algorithm decides the following problem. The input is a positive integer $k$, finite digraphs $D_1,\ldots,D_k$, and rational numbers $c_1,\ldots,c_k$ given by signed integer numerators and positive integer denominators. The question is whether

$$
\sum_{i=1}^k c_i\,t(D_i,T)\ge 0
$$

holds for every nonempty finite tournament $T$. A tournament orients each edge of a complete graph. The density $t(D,T)$ is the number of maps $V(D)\to V(T)$ that preserve every directed arc, divided by $|V(T)|^{|V(D)|}$. The map need not be injective.

## Proof sketch

Theorem 1.4 of Chen, Lin, Ma and Wei is stated with real coefficients. Its proof already gives hard instances with integer coefficients: from an integer polynomial $p$ in $s\ge 6$ variables, construct the quantum digraph $f(p)$ by clearing denominators and taking disjoint unions. Its density is negative in some tournament exactly when $p$ is negative at some tuple of positive reciprocals $1/r_i$. A decision procedure even for rational inputs would therefore decide the reciprocal-grid problem, by negating its answer.

## Remarks

If the empty tournament is admitted with density $1$ for an empty source and $0$ for every nonempty source, its inequality only tests the sum of the coefficients of empty sources. All digraphs in the hard instances may be taken nonempty: each monomial after clearing has a positive power of a length-four necklace density. Thus admitting this target does not change undecidability.

Disjoint union multiplies homomorphism densities in the same target, so polynomial inequalities in these densities can also be written as linear ones. The [finite graph theorem](linear-graph-density-undecidability.md) and the [kernel theorem](validity-of-kernel-homomorphism-density-inequal.md) concern different classes of hosts.

## Depends on

- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of polynomial nonnegativity on the reciprocal grid](reciprocal-grid-nonnegativity.md)
- [Negative grid values and negative tournament densities](negative-grid-values-and-tournament-densities.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §1 (digraph densities and disjoint unions), Theorem 1.4 and its proof after Lemma 3.6 (integer-polynomial inputs).
