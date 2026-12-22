/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.LinearAlgebra.Alternating.Wedge

@[expose] public section

open AlternatingMap

namespace MathlibExtTest.LinearAlgebra.Alternating.Wedge

/-- A linear form, viewed as an alternating map in one variable. -/
noncomputable abbrev oneForm (φ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ :=
  ofSubsingleton ℚ (Fin 2 → ℚ) ℚ 0 φ

-- The bundled wedge product is bilinear.
example (a a' : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) (b : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) (r : ℚ) :
    (r • a + a').wedge b = r • a.wedge b + a'.wedge b := by
  rw [add_wedge, smul_wedge]

example (a : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) (b : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) :
    wedgeₗ a b = a.wedge b := rfl

-- The wedge product of two linear forms is the `2 × 2` determinant.
example (φ ψ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) (v : Fin 2 → Fin 2 → ℚ) :
    wedgeProd ![φ, ψ] v = φ (v 0) * ψ (v 1) - φ (v 1) * ψ (v 0) := by
  rw [wedgeProd_apply, Matrix.det_fin_two]
  simp

-- In particular, for the coordinate forms of `ℚ²`, `dx ∧ dy` is the determinant of the
-- two vectors.
example : wedgeProd ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0,
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1] ![![1, 2], ![3, 4]] = -2 := by
  rw [wedgeProd_apply, Matrix.det_fin_two]
  norm_num

-- `wedgeProd` of `k + 1` forms is built with `wedgeFin`, and products of products append.
example (φ ψ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :
    (wedgeProd ![φ]).wedgeFin (wedgeProd ![ψ]) = wedgeProd (Fin.append ![φ] ![ψ]) :=
  wedgeProd_wedgeFin_wedgeProd _ _

-- Graded commutativity for two `1`-forms: `a ∧ b = -(b ∧ a)`.
example (φ ψ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :
    (oneForm φ).wedgeFin (oneForm ψ) = -(oneForm ψ).wedgeFin (oneForm φ) := by
  rw [wedgeFin_comm]
  ext v
  simp

-- Edge case: a `1`-form wedged with itself vanishes.
example (φ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) : (oneForm φ).wedgeFin (oneForm φ) = 0 := by
  have h := wedgeFin_comm (oneForm φ) (oneForm φ)
  ext v
  have hv := congrArg (fun F : (Fin 2 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ => F v) h
  simp only [pow_one, mul_one, neg_smul, one_smul] at hv
  rw [zero_apply]
  set x := ((oneForm φ).wedgeFin (oneForm φ)) v
  have h2 : x + x = 0 := by
    nth_rewrite 2 [hv]
    exact add_neg_cancel _
  rw [← two_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

-- Associativity, here over `ℤ` (a ring without additive torsion that is not a field).
example (a : (Fin 3 → ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ) (b : (Fin 3 → ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ)
    (c : (Fin 3 → ℤ) [⋀^Fin 1]→ₗ[ℤ] ℤ) :
    (a.wedgeFin b).wedgeFin c = (a.wedgeFin (b.wedgeFin c)).domDomCongr (finCongr rfl) :=
  wedgeFin_assoc a b c

-- Associativity and commutativity in the sum-indexed form, for arbitrary index types.
example {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₁]
    [DecidableEq ι₂] [DecidableEq ι₃] (a : (Fin 2 → ℚ) [⋀^ι₁]→ₗ[ℚ] ℚ)
    (b : (Fin 2 → ℚ) [⋀^ι₂]→ₗ[ℚ] ℚ) (c : (Fin 2 → ℚ) [⋀^ι₃]→ₗ[ℚ] ℚ) :
    (a.wedge b).wedge c = (a.wedge (b.wedge c)).domDomCongr (Equiv.sumAssoc ι₁ ι₂ ι₃).symm ∧
      a.wedge b = (b.wedge a).domDomCongr (Equiv.sumComm ι₂ ι₁) :=
  ⟨wedge_assoc a b c, wedge_comm a b⟩

-- Lee's normalisation: over `ℚ`, the wedge product is `1 / (k! l!)` times the signed sum over
-- all permutations of the product.
example (a : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) (b : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) :
    a.wedge b = ((1 * 1 : ℕ) : ℚ)⁻¹ • MultilinearMap.alternatization
      ((LinearMap.mul' ℚ ℚ).compMultilinearMap
        (MultilinearMap.domCoprod (a : (Fin 1 → Fin 2 → ℚ) →ₘₗ[ℚ] ℚ)
          (b : (Fin 1 → Fin 2 → ℚ) →ₘₗ[ℚ] ℚ))) := by
  simpa using wedge_eq_inv_smul_alternatization a b

-- The normalisation holds over any commutative ring, with the factorials on the left.
example (a : (Fin 2 → ZMod 6) [⋀^Fin 2]→ₗ[ZMod 6] ZMod 6)
    (b : (Fin 2 → ZMod 6) [⋀^Fin 1]→ₗ[ZMod 6] ZMod 6) :
    (2 * 1) • a.wedge b = MultilinearMap.alternatization
      ((LinearMap.mul' (ZMod 6) (ZMod 6)).compMultilinearMap
        (MultilinearMap.domCoprod (a : (Fin 2 → Fin 2 → ZMod 6) →ₘₗ[ZMod 6] ZMod 6)
          (b : (Fin 1 → Fin 2 → ZMod 6) →ₘₗ[ZMod 6] ZMod 6))) := by
  simpa using factorial_mul_factorial_smul_wedge a b

-- The determinant formula holds over any commutative ring, here `ZMod 6`, which has torsion.
example (φ ψ : (Fin 2 → ZMod 6) →ₗ[ZMod 6] ZMod 6) (v : Fin 2 → Fin 2 → ZMod 6) :
    wedgeProd ![φ, ψ] v = φ (v 0) * ψ (v 1) - φ (v 1) * ψ (v 0) := by
  rw [wedgeProd_apply, Matrix.det_fin_two]
  simp

-- Comparison with Mathlib's pairing between exterior powers of `M` and of its dual.
example (φ : Fin 3 → (Fin 3 → ZMod 6) →ₗ[ZMod 6] ZMod 6) :
    wedgeProd φ = (exteriorPower.alternatingMapToDual (ZMod 6) (Fin 3 → ZMod 6) 3 φ).compAlternatingMap
      (exteriorPower.ιMulti (ZMod 6) 3) :=
  wedgeProd_eq_alternatingMapToDual_compAlternatingMap φ

-- Edge cases `k = 0`: the empty wedge product is the constant `1`, and it is a unit for
-- `wedgeFin`.
example (v : Fin 0 → Fin 2 → ℚ) :
    wedgeProd (![] : Fin 0 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ) v = 1 := by
  rw [wedgeProd_apply, Matrix.det_isEmpty]

example (ψ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) :
    (wedgeProd (![] : Fin 0 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ)).wedgeFin (wedgeProd ![ψ]) =
      wedgeProd (Fin.append ![] ![ψ]) :=
  wedgeProd_wedgeFin_wedgeProd _ _

-- Graded commutativity with sign `+1`: a `2`-form commutes with a `1`-form.
example (a : (Fin 2 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ) (b : (Fin 2 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ) :
    a.wedgeFin b = (b.wedgeFin a).domDomCongr (finCongr (Nat.add_comm 1 2)) := by
  rw [wedgeFin_comm]
  norm_num

end MathlibExtTest.LinearAlgebra.Alternating.Wedge
