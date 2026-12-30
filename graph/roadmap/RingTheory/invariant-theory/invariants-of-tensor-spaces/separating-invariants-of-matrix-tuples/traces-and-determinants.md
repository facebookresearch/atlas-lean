# Traces and determinants separating tuples of two-by-two matrices

Let $F$ be an infinite field and $d\ge1$ an integer. Write $H=M_2(F)^d$ and $R=F[x_{ab}(i):1\le a,b\le2,\ 1\le i\le d]$. The generic matrix $X_i$ has entries $x_{ab}(i)$, so at a tuple $A=(A_1,\ldots,A_d)$ it evaluates to $A_i$. The group $G=\mathrm{GL}_2(F)$ acts on $H$ by $(A_i)_i\mapsto(gA_i g^{-1})_i$ and on $R$ by pullback. Write $R^G$ for the polynomial invariants.

**Theorem (Kaygorodov–Lopatin–Popov, 1.1).** The following elements of $R^G$ form an inclusion-minimal separating set $S_d$:

- $\operatorname{tr}(X_i)$ and $\det(X_i)$ for $1\le i\le d$;
- $\operatorname{tr}(X_iX_j)$ for $1\le i<j\le d$;
- $\operatorname{tr}(X_iX_jX_k)$ for $1\le i<j<k\le d$, with the factors in the displayed order.

Precisely, whenever $u,v\in H$ have different values under some $f\in R^G$, they have different values under some member of $S_d$. For each member $s$, deleting $s$ destroys this property. The theorem includes characteristic two. It does not say that the tuple is determined up to conjugation, that no smaller separating set of other polynomials exists, or that $S_d$ generates $R^G$ in every characteristic.

## Depends on


- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), with a single output coordinate, substitutes the $4d$ entries of the tuple into a polynomial in $R$.
- For $g\in G$ and $f\in R$, the pullback is $(g\cdot f)(A)=f((g^{-1}A_i g)_i)$. In [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md), the fixed-element definition `FixedPoints.subring` applies without finiteness of the acting group: here $f$ is fixed if $g\cdot f=f$ for all $g$.
- For a $2\times 2$ matrix with rows $(a,b),(c,e)$, its trace is $a+e$ and its determinant is $ae-bc$. Conjugating all inputs conjugates their ordered products by the same matrix; [Trace and determinant are invariant under semiconjugacy](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md) applies to these endomorphisms of $F^2$.
- [Separation on field-valued matrix tuples](separation-on-matrix-tuples.md)

## Proof depends on


- Lemma 3.1 handles tuples of at most three matrices; placing its witnesses in the chosen slots and filling the others with zeros shows that deleting any one of the listed invariants can lose separation (pp. 3–4, 8).
- In characteristic different from two the generating-set description recalled in §1.2 presents $R^G$ as the [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) $F[S_d]$, so evaluations agreeing on $S_d$ agree on every polynomial expression in those generators (pp. 2, 8).
- In characteristic two Proposition 4.1 gives agreement of the four-factor trace from agreement on $S_4$; grouping adjacent matrices into a product and repeating this step in §5 gives agreement on the longer trace generators from §1.2 (pp. 4–9).
- [Single-deletion witnesses for matrix-tuple invariants](single-deletion-witnesses.md)
- [Four-factor trace agreement when the first matrix is zero](four-trace-zero-first-factor.md)
- [Four-factor trace agreement in the scalar–diagonal case](four-trace-scalar-diagonal-case.md)

## Expansion

The single-deletion witnesses show that each proper subset fails to separate, since it omits an invariant that distinguishes its witness pair. To complete inclusion-minimality, prove that the full list separates. Establish the invariant-ring generator descriptions recalled in §1.2: outside characteristic two the displayed list generates, while in characteristic two the generators include traces of products indexed by every nonempty strictly increasing sequence, together with the individual determinants. Use agreement on these generators to obtain agreement on the whole invariant ring; this also gives separation for at most three matrices in characteristic two. For four matrices in characteristic two, complete Proposition 4.1 beyond the zero and scalar–diagonal cases: justify the reduction to an algebraic closure, the normal forms and changes of basis in Lemma 2.1 and Remark 4.2, the comparisons between different orders of distinct factors in Remark 4.4, and the remaining diagonal, mixed diagonal–Jordan, and two-Jordan cases in Lemmas 4.7–4.9. Then use the induction in §5 to extend agreement to all longer generator traces, checking the shorter trace and determinant hypotheses when adjacent factors are grouped and preserving the written order of each product.

## Related results

- [Block determinants detecting the null cone of the left–right action](https://github.com/facebookresearch/atlas-lean/blob/6019b9e6fcfffa606584dc3824cb5ef15057bff4/graph/roadmap/RingTheory/invariant-theory/invariants-of-tensor-spaces/degree-bounds-for-matrix-semi-invariants/block-determinants-and-the-null-cone.md) (#47708) uses two independent special linear changes of basis, not simultaneous conjugation.
- [Expanding multisymmetric invariants preserves separation](https://github.com/facebookresearch/atlas-lean/blob/af38126eda67ecfdf0ea63e3657c515301df0c2f/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/expansion-of-multisymmetric-separating-sets/expansion-preserves-separation.md) (#47055, Lopatin–Reimers) selects ordered blocks for a symmetric-group action on vector tuples.
- [Minimum number of invariants separating finite-field orbits](https://github.com/facebookresearch/atlas-lean/blob/2137b402292c0d5b970ed5b727b75542f4035e92/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/minimum-separating-sets-over-finite-fields/minimum-cardinality.md) (#47072, Kemper–Lopatin–Reimers) minimizes cardinality over a finite field, rather than testing which members of a specified list can be removed.

## Sources

- Ivan Kaygorodov, Artem Lopatin and Yury Popov, [*Separating invariants for 2 × 2 matrices*](https://doi.org/10.1016/j.laa.2018.08.010), *Linear Algebra and its Applications* **559** (2018), 114–124. Locators for [arXiv:1711.06889v1](https://arxiv.org/abs/1711.06889v1): §1.1 pp. 1–2 and Theorem 1.1 p. 2; §1.2 p. 2; Lemma 3.1 pp. 3–4; Proposition 4.1 pp. 4–8 and §5 pp. 8–9.
