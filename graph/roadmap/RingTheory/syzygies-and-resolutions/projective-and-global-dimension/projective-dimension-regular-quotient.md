# Projective dimension of the quotient by a regular sequence

Let $R$ be a Noetherian local ring and $x_1, \ldots, x_n$ an $R$-[regular sequence](../../local-rings/regular-sequence.md).
Then the $R$-module $R/(x_1, \ldots, x_n)$ has [projective dimension](projective-dimension.md)
exactly $n$. Here the quotient is replaced by an isomorphic copy in a universe in which $R$ is
small.

Proof idea: dividing a finitely generated module by an element of the maximal ideal that
is regular on it raises its projective dimension by one
([`ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/ProjectiveDimension.lean#L84 "ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular")); applied along the sequence,
starting from $R$, of projective dimension $0$, this gives $n$
([`ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/ProjectiveDimension.lean#L141 "ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular")). The Koszul complex on
$x_1, \ldots, x_n$ is a projective resolution of $R/(x_1, \ldots, x_n)$
([Finite Family Projective Resolution Quotient](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/projective-resolutions-from-weakly-regular-koszu/finite-family-projective-resolution-quot.md)).
