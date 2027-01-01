# Naturality of spectrum cohomology under change of level

Let $E$ be a sequential $\Omega$-spectrum of based compactly generated weak
Hausdorff spaces. Write $\Sigma Z=S^1\wedge Z$ for reduced suspension and
$\Omega Z$ for the based loop space. For each integer $n\ge 0$, let
$\sigma_n\colon\Sigma E_n\to E_{n+1}$ be the structure map and
$e_n\colon E_n\to\Omega E_{n+1}$ its adjoint, a weak homotopy equivalence.

Fix $q\in\mathbb Z$. For every integer $m\ge\max(0,-q)$ put $n=m+q$.
For a CW complex $X$ based at a vertex, consider the following map of based
homotopy classes, where $\Sigma^0 X=X$:

$$
T_{m,X}\colon [\Sigma^m X,E_n]_*\longrightarrow [\Sigma^{m+1}X,E_{n+1}]_*,
\qquad [a]\longmapsto [\sigma_n\circ\Sigma a].
$$

The indicated representative is the adjoint of $e_n\circ a$. These maps are
isomorphisms of abelian groups. Use concatenation in the outermost suspension
coordinate for positive suspension exponents and, for $m=0$, transport the
group law from the target along $T_{0,X}$.

For every based map $u\colon X\to Y$ between such complexes, writing $v^*$
for precomposition by $v$, one has

$$
T_{m,X}\circ (\Sigma^m u)^*=(\Sigma^{m+1}u)^*\circ T_{m,Y}.
$$

For a CW complex $B$ based at a vertex and a subcomplex $A$ containing that
vertex, the $T_{m,X}$ identify the two Puppe sequences of homotopy classes
term by term. With $i\colon A\to B$ the inclusion, $p\colon B\to B/A$ the
quotient and $\partial\colon B/A\to\Sigma A$ the connecting map, the square
above commutes for each of $u=\Sigma^r i$, $u=\Sigma^r p$ and
$u=\Sigma^r\partial$ for every integer $r\ge 0$. The connecting arrows use
suspensions of one fixed $\partial$, with the new suspension coordinates on
the left.

## Depends on

- [Sequential spectra of based spaces](../sequential-spectra.md)
- [Weak homotopy equivalences](../../homotopy-theory/higher-homotopy-groups/weak-homotopy-equivalence.md)
- [Based CW complexes](../../../not-yet-classified/based-cwcomplex/based-cwcomplex.md)
- [Homotopy relative to a subspace](../../homotopy-theory/homotopy-relative-to-a-subspace.md)
- [Smash product of based spaces](../smash-product-of-based-spaces.md)
- [Reduced suspension of a based CW complex](../../../not-yet-classified/based-cwcomplex/suspension.md)
- [The quotient by a based subcomplex](../../../not-yet-classified/based-cwcomplex/quotient.md)
- [The Puppe sequence on based homotopy classes](../puppe-sequence-exactness.md)
- [Abelian groups](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Deformation retraction of a mapping cylinder onto its target](../../homotopy-theory/mapping-cylinders/deformation-retraction.md)
- [Homotopy equivalences induce isomorphisms on homotopy groups](../../homotopy-theory/higher-homotopy-groups/homotopy-equivalence-homotopy-groups.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Compression lemma for CW pairs](../../homotopy-theory/higher-homotopy-groups/homotopy-compression-lemma.md)
- [Products of quotient maps with a locally compact factor](../../../not-yet-classified/quotient-product/prod-map-right.md)
- [Exponential law for the compact-open topology](../../../not-yet-classified/exponential-law/curry-of-t2-space.md)
- [Compactly generated topology](../../../compactness/the-compactly-generated-topology/final-topology-from-compact-hausdorff-test-maps.md)

## Expansion

Isolate the bijection on based homotopy classes out of a based CW complex
induced by a based weak homotopy equivalence. Both this bijection and the
[suspension-loop identification](../suspension-loop-homotopy-classes.md)
are needed for compactly generated weak Hausdorff targets without a CW
hypothesis.

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*][may1999concise],
  University of Chicago Press, 1999, author's revised PDF dated September 4,
  2007: Chapter 5, §§1–2, pp. 39–41, for the category of spaces; Chapter 8,
  §§1–4, pp. 57–60, for based homotopy classes, suspension, concatenation and
  the cofiber maps; Chapter 14, §4, p. 111, for based CW complexes; Chapter 22,
  §§1–2, pp. 176–178, for the prespectrum and adjoint structure map conventions.
  May writes the suspension circle on the right. The change-of-level comparison
  for based maps and the whole Puppe sequence is derived here.

[may1999concise]: https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf
