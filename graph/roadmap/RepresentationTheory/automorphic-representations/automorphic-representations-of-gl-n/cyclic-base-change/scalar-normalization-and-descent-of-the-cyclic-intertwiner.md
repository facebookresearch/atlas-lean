# Scalar normalization and descent of the cyclic intertwiner

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, of degree
$\ell$ with Galois generator $\sigma$. Put $G=\mathrm{GL}_n(E)$ for $n\ge 1$, with $\sigma$ acting
on entries. Let $\Pi$ be a smooth complex irreducible admissible representation of $G$ with
$\Pi\simeq\Pi\circ\sigma$. An implementer of $\sigma$ on a representation $\rho$ of $G$ is an
invertible complex-linear operator $I$ satisfying $I\rho(g)=\rho(\sigma(g))I$ for every $g\in G$.

Fix a nontrivial continuous additive character $\psi_F$ of $F$. For upper unitriangular $u$ put

$$
\theta(u)=\psi_F\left(\operatorname{Tr}_{E/F}\left(\sum_{i=1}^{n-1}u_{i,i+1}\right)\right).
$$

The sum is empty for $n=1$. If $\Pi$ is generic, let $\lambda$ be a nonzero linear functional with
$\lambda\Pi(u)=\theta(u)\lambda$. There is a unique implementer $I_\sigma$ on $\Pi$ with
$\lambda I_\sigma=\lambda$. It is independent of the choice of such $\lambda$ and satisfies
$I_\sigma^\ell=1$.

For general $\Pi$, use the [Langlands quotient convention](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/langlands-classification-for-gl-n.md),
item 3. Write $\Pi=L(\delta_1,\ldots,\delta_r)$ as the unique irreducible quotient of the normalized
parabolic induction $S=\delta_1\times\cdots\times\delta_r$. The blocks $\delta_i$ are irreducible
and essentially square-integrable, with $\delta_i=|\det|_E^{e_i}\delta_i^u$, $\delta_i^u$
square-integrable and $e_1\ge\cdots\ge e_r$ real. Let $q:S\to\Pi$ be the quotient by the unique
maximal proper subrepresentation of $S$.

Given the canonical implementer $J_\sigma$ on the $\sigma$-stable standard module $S$, normalized
to fix the induced Whittaker functional for $\theta$ and satisfying $J_\sigma^\ell=1$, the kernel
of $q$ is $J_\sigma$-stable. Thus $J_\sigma$ induces a unique implementer $I_\sigma$ on $\Pi$ with
$qJ_\sigma=I_\sigma q$, and $I_\sigma^\ell=1$. This is the quotient convention for the action of
$\sigma$ in the canonical extension to $G\rtimes\langle\sigma\rangle$.

## Depends on

- [Smooth and admissible representations of p-adic groups](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), for genericity and Whittaker functionals
- [Trace of an element of a commutative algebra](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md)
- [Parabolic induction and Jacquet functors](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/parabolic-induction-and-jacquet-functors.md), for normalized induction
- [Langlands classification for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/langlands-classification-for-gl-n.md), for the ordered standard module and its quotient
- The canonical cyclic action on the standard module, with the induced Whittaker functional fixed by the action.

## Proof depends on

- [Trace as a sum over the embeddings of a separable extension](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/trace-sum-of-embeddings.md), for invariance under $\sigma$ and surjectivity in characteristic zero
- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), item 1 for multiplicity one
- [Simple objects: definition](../../../../CategoryTheory/morphism-and-object-properties/subobjects-and-subfunctors/simple-objects/statement.md), for simplicity in the category of smooth representations
- [A nonzero intertwiner between irreducibles is bijective](../../../representations-of-groups/schur-s-lemma-for-intertwining-maps/a-nonzero-intertwiner-between-irreducibles-is-bi.md)
- [Induced map between quotient modules](../../../../Algebra/modules/induced-map-quotient-modules.md), for descent through the invariant kernel

## Expansion

Separate the construction of the cyclic action on the standard module from the compatibility of
Whittaker normalization with normalized induction. Allow for a permutation of the inducing
blocks by $\sigma$.

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, Lemma 2.1 and §2.1,
  pp. 10–11 (not read; unverified). The reference is for the conventions on Whittaker
  normalization and the canonical extension. The quotient notation follows item 3 of the linked
  classification. The scalar normalization and descent through the quotient are derived here.
