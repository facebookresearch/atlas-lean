# Type and pseudo-Frobenius numbers of four-generated nearly Gorenstein numerical semigroups

Let $S$ be a numerical semigroup with minimal generators $n_1<n_2<n_3<n_4$. For a field $K$, put $R=K[S]=K[t^{n_1},t^{n_2},t^{n_3},t^{n_4}]$, with $t$ an indeterminate. Its homogeneous maximal ideal is $\mathfrak m=(t^{n_1},t^{n_2},t^{n_3},t^{n_4})$. Assume that $R$ is **nearly Gorenstein**: $\mathfrak m\subseteq\operatorname{tr}_R(\omega_R)$, where $\omega_R$ is its graded canonical module and the trace ideal is the sum of the images of all $R$-linear maps $\omega_R\to R$.

Write $F=\max(\mathbb N\setminus S)$. A pseudo-Frobenius number is an integer $f\notin S$ such that $f+s\in S$ for every nonzero $s\in S$. Denote their set by $\operatorname{PF}(S)$ and its size by $t(S)$; this is the Cohen–Macaulay type of $R$. An **NG-vector** is a tuple $(f_1,f_2,f_3,f_4)$ of pseudo-Frobenius numbers satisfying

$$n_h+f_h-f\in S\qquad\text{for every }1\le h\le4\text{ and every }f\in\operatorname{PF}(S).$$

Such a vector exists by the nearly Gorenstein hypothesis. Almost symmetry of $S$ means that each gap $x\in\mathbb N\setminus S$ either has $F-x\in S$ or is pseudo-Frobenius.

**Theorem (Moscariello–Strazzanti, 2.4).** Under these hypotheses, $t(S)\le3$. If $S$ is not almost symmetric, fix an NG-vector and let $i$ be the first index with $f_i\ne f_1$. Then $f_1=F$, and for some $\ell<i$ one has $f_i=F-n_i+n_\ell$. There is an ordering $j,k$ of the remaining indices, with $\{i,j,k,\ell\}=\{1,2,3,4\}$, for which one of the following descriptions holds:

$$\operatorname{PF}(S)=\{F,\ F-n_i+n_\ell\}$$

or, for some $\lambda\in\mathbb N$,

$$\operatorname{PF}(S)=\{F,\ F-n_i+n_\ell,\ \lambda n_k-n_j\}.$$

## Depends on

- [Is Numerical Semigroup](../../../../../NumberTheory/numerical-semigroups/basic/is-numerical-semigroup.md) means that $S$ is an additive submonoid of the nonnegative integers with finite complement. The four generators are minimal as a set; their number is the embedding dimension.
- [Gaps](../../../../../NumberTheory/numerical-semigroups/basic/gaps.md) gives the set $\mathbb N\setminus S$, in terms of which $F$ and almost symmetry are stated.
- [Frobenius](../../../../../NumberTheory/numerical-semigroups/basic/frobenius.md) gives the greatest gap $F$, and [Is Pseudo Frobenius](../../../../../NumberTheory/numerical-semigroups/pseudo-frobenius/is-pseudo-frobenius.md) gives the addition test for a gap. To test a gap, it suffices to add each $n_h$, since these generate $S$.
- [Almost Symmetric](../../../../../NumberTheory/numerical-semigroups/pseudo-frobenius/almost-symmetric.md) gives the gap-reflection condition. In the authors' NG-vector formulation, $S$ is almost symmetric precisely when $(F,F,F,F)$ is an NG-vector; this explains why $i$ exists in the second part (§1, p. 3).
- The coefficient ring $K$ is a [Field](../../../../../Algebra/rings-and-fields/field.md). The [Canonical module of a Noetherian local ring](../canonical-module.md) describes the local notion at $\mathfrak m$. Here the trace condition is imposed on the positively graded semigroup ring itself; it does not assert that the trace ideal equals $\mathfrak m$.
- $R$ is a subring of the [polynomial ring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $K[t]$.
- The trace ideal is the sum of the images of all $R$-[linear maps](../../../../../Algebra/modules/linear-map.md) $\omega_R\to R$; the image of each is its [range](../../../../../Algebra/modules/range-linear-map.md).

## Proof depends on

- Moscariello's earlier bound, as recalled on pp. 4–5, covers the almost symmetric case; otherwise Proposition 1.3 gives $f_1=F$ and $f_i=F-n_i+n_\ell$ for some $\ell<i$.
- For an extra gap $f\in\operatorname{PF}(S)\setminus\{F,f_i\}$, the positive rows factor $n_h+f$ and the negative rows factor $n_h+f_h-f$ when $f_h\ne f$, each without using $n_h$ (when $f_h=f$, the negative row is zero); Lemma 2.3 forbids a positive coefficient of $n_v$ in positive row $u$ and a positive coefficient of $n_u$ in negative row $v$ at the same time for $u\ne v$ (p. 4).
- Factoring $F-f+n_\ell=f_i-f+n_i$ using only $n_j,n_k$ gives matching negative rows at $\ell$ and $i$, so a positive coefficient of $n_j$ forces $f+n_j$ to be a multiple of $n_k$, and likewise with $j,k$ exchanged (p. 5).
- By the addition test in [Is Pseudo Frobenius](../../../../../NumberTheory/numerical-semigroups/pseudo-frobenius/is-pseudo-frobenius.md), two distinct pseudo-Frobenius gaps cannot differ by a nonzero element of $S$, so each orientation permits at most one extra gap; if both orientations occur, comparing the two factorizations of $F$ in (1)–(2) and applying the zero rule again forces the two gaps to coincide (p. 5).

## Expansion

Formalize the type bound and the two alternatives for the pseudo-Frobenius set, tracking the first departure from $F$ in the chosen NG-vector.

## Related results

- [Minimal multiplicity and the almost Gorenstein property](https://github.com/facebookresearch/atlas-lean/blob/e34b75b8f28ecd3d4a65cf95d36b81a30bce31fc/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/local-cohomology-and-duality/minimal-multiplicity-and-the-almost-gorenstein-property.md) uses the same canonical-trace containment under additional local hypotheses, rather than bounding the number of pseudo-Frobenius gaps.
- [Three tests for a canonical trace equal to the conductor](https://github.com/facebookresearch/atlas-lean/blob/16fd41d05f6e0a5e3ee33c46fd350bffe0fa0e0f/graph/roadmap/RingTheory/local-rings/graduate-commutative-algebra/local-cohomology-and-duality/canonical-trace-and-the-conductor/three-tests-for-the-canonical-trace.md) concerns equality of the canonical trace with the conductor, a different trace condition.

## Sources

- Alessio Moscariello and Francesco Strazzanti, [*Nearly Gorenstein vs almost Gorenstein affine monomial curves*](https://doi.org/10.1007/s00009-021-01761-1), *Mediterranean Journal of Mathematics* **18** (2021), no. 4, Article 127. Locators for [arXiv:2003.05391v1](https://arxiv.org/abs/2003.05391v1): trace and semigroup ring pp. 1–2; pseudo-Frobenius numbers and type p. 2; Proposition 1.1, Definition 1.2 and Proposition 1.3 p. 3; row factorizations and Lemma 2.3 p. 4; Theorem 2.4 and proof p. 5.
