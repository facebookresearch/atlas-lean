/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AbelianSchemes
public import MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

/-!
# Galois conjugation commutes with multiplication by `n`

For a scheme `X` over a field `k`, an extension `K/k` and `σ ∈ Aut(K/k)`, the automorphism
`α = id_X × Spec σ` of the base change `X_K` (`galoisSchemeOperator`) commutes with the base change
`f_K` of every morphism `f : X → Y` of `k`-schemes (`galoisSchemeOperator_comp_pullback_map`). The
base change of multiplication by `n` on an abelian scheme is multiplication by `n` on the base
change (`AbelianScheme.baseChange_multiplication`), so for an abelian variety `A` over `k`,
`α ∘ n_{A_K} = n_{A_K} ∘ α` (`galoisSchemeOperator_comm_multiplication`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.AbelianSchemes.AbelianScheme

universe u

variable {S T : Scheme.{u}} (A : AbelianScheme S)

-- Multiplication by `n` on a base change is the base change of multiplication by `n`.
theorem baseChange_multiplication (f : T ⟶ S) (n : ℤ) :
    (A.baseChange f).multiplication n = (Over.pullback f).map (A.multiplication n) := by
  simp only [multiplication]
  rw [← Functor.homMonoidHom_apply, map_zpow, Functor.homMonoidHom_apply,
    CategoryTheory.Functor.map_id]
  rfl

end MathlibExt.AlgebraicGeometry.AbelianSchemes.AbelianScheme

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes

universe u

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

-- `id × Spec σ` commutes with the base change of every morphism of `k`-schemes.
theorem galoisSchemeOperator_comp_pullback_map {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    (σ : K ≃ₐ[k] K) :
    galoisSchemeOperator X K σ ≫ ((Over.pullback (fieldMap k K)).map f).left =
      ((Over.pullback (fieldMap k K)).map f).left ≫ galoisSchemeOperator Y K σ := by
  apply pullback.hom_ext <;> simp [Over.pullback_map_left]

/-- **Galois conjugation commutes with multiplication by `n`.** Let `A` be an abelian scheme over a
field `k`, `K/k` an extension and `σ ∈ Aut(K/k)`. The automorphism `α = id_A × Spec σ` of the base
change `A_K` commutes with multiplication by `n` on `A_K`: `α ∘ n_{A_K} = n_{A_K} ∘ α`. -/
theorem galoisSchemeOperator_comm_multiplication (A : AbelianScheme (Spec (.of k)))
    (σ : K ≃ₐ[k] K) (n : ℤ) :
    galoisSchemeOperator A.model K σ ≫ ((A.baseChange (fieldMap k K)).multiplication n).left =
      ((A.baseChange (fieldMap k K)).multiplication n).left ≫ galoisSchemeOperator A.model K σ := by
  rw [AbelianScheme.baseChange_multiplication]
  exact galoisSchemeOperator_comp_pullback_map K (A.multiplication n) σ

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
