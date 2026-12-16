# Nonvanishing of a normalized dualizing complex at a minimal prime

Let $(A, \mathfrak m, \kappa)$, with [residue field](../../local-rings-and-residue-fields/residue-field-local-ring.md) $\kappa$, be a [Noetherian](../../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../../local-rings-and-residue-fields/local-ring.md) with [normalized dualizing complex](dualizing-complex.md) $\omega_A^\bullet$. Let $\mathfrak p$ be a minimal prime of $A$ (a prime ideal minimal under inclusion) and let $e$ be an integer with [$\dim$](../../krull-dimension/krull-dimension.md)$(A/\mathfrak p) = e$. For every integer $i$, the [localization](../../../../Algebra/modules/module-localization.md) $H^i(\omega_A^\bullet)_\mathfrak p$ is nonzero if and only if $i = -e$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)

## Proof depends on

None.

## Expansion

- Define the derived hom $R\operatorname{Hom}_A(K, L)$ of objects of $D(A)$ as the complex $\operatorname{Hom}^\bullet(K, I^\bullet)$ for a K-injective complex $I^\bullet$ quasi-isomorphic to $L$ (The Stacks project authors, 2026, More on Algebra, Section 15.75, Tag 0A5W).
- Define $\operatorname{Ext}^i_A(M, \omega_A^\bullet) = H^i(R\operatorname{Hom}_A(M, \omega_A^\bullet))$ (The Stacks project authors, 2026, More on Algebra, Section 15.75, Tag 0A5W).
- Prove that for a ring map $R \to R'$ and $K, M$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(R)$ the map $R\operatorname{Hom}_R(K, M) \otimes_R^{\mathbf L} R'$ (with $\otimes_R^{\mathbf L}$ the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)) $\to R\operatorname{Hom}_{R'}(K \otimes_R^{\mathbf L} R', M \otimes_R^{\mathbf L} R')$ is an isomorphism when $R \to R'$ is flat, $K$ is pseudo-coherent and $M \in D^+(R)$ (The Stacks project authors, 2026, More on Algebra, Tag 0A6A).
- Prove that if $(A, \mathfrak m, \kappa)$ is a Noetherian local ring with normalized dualizing complex $\omega_A^\bullet$ and $A \to B$ is surjective, then $R\operatorname{Hom}_A(B, \omega_A^\bullet)$ is a normalized dualizing complex for $B$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7N).
- Prove that for a Noetherian local ring with normalized dualizing complex $\omega_A^\bullet$ and a finite module $M$ with $d = \dim(\operatorname{Supp}(M))$, a nonzero $\operatorname{Ext}^i_A(M, \omega_A^\bullet)$ has $i \in \{-d, \ldots, 0\}$ and support of dimension at most $-i$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7U, parts (1) and (2)).
- Prove that if $A$ is a Noetherian ring with dualizing complex $\omega_A^\bullet$ and $B = S^{-1}A$, then $\omega_A^\bullet \otimes_A B$ is a dualizing complex for $B$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A7G).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Chapter 47 (Dualizing Complexes), Section 47.16, Lemma 47.16.11.
