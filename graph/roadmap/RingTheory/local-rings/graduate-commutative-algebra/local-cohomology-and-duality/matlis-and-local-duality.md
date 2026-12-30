# Local duality theorem

Let $(A, \mathfrak m, \kappa)$ be a Noetherian local ring with a normalized
[dualizing complex](dualizing-complex.md) $\omega_A^\bullet$, and let $E$ be an
[injective hull](injective-hull.md) of $\kappa$. For every finitely generated $A$-module $M$ and
every integer $i$,

$$
\operatorname{Ext}^{-i}_A(M, \omega_A^\bullet)^\wedge \cong \operatorname{Hom}_A\big(H^i_{\mathfrak m}(M), E\big),
$$

where ${}^\wedge$ is $\mathfrak m$-adic completion and $H^i_{\mathfrak m}$ is
[local cohomology](local-cohomology.md). This is the special case $K = M[0]$ of Stacks
Lemma 47.18.4, which states it for every $K$ in $D_{Coh}(A)$; Stacks Theorem 47.18.3 proves
$R\operatorname{Hom}_A(K, \omega_A^\bullet)^\wedge \cong R\operatorname{Hom}_A(R\Gamma_{\mathfrak m}(K), E[0])$ for
every object $K$ of the derived category, with ${}^\wedge$ derived completion.

## Expansion

The proof uses the local cohomology of the normalized dualizing complex to identify its derived maximal-ideal torsion with the injective hull of the residue field in degree zero (Stacks Lemma 47.18.1). The statement still needs pages for the derived category of a ring, derived Hom, and Ext. The proof still needs the comparison of derived completion with derived Hom and the equivalence between derived-complete and maximal-ideal-power torsion complexes used in Theorem 47.18.3, as well as the passage from derived completion to ordinary completion on cohomology used in Lemma 47.18.4.

## Depends on

- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Injective hull of a module](injective-hull.md)
- [Local cohomology of a module](local-cohomology.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Matlis duality](matlis-duality.md)
- [Local cohomology of a normalized dualizing complex](local-cohomology-of-normalized-dualizing-complex.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.18 (The local duality theorem), Theorem 47.18.3 and
  Lemma 47.18.4, <https://stacks.math.columbia.edu/tag/0A81>.
