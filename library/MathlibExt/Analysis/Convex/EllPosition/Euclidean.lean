/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import MathlibExt.Analysis.Convex.EllPosition.Pisier
public import MathlibExt.Analysis.FunctionalAnalysis.AuerbachBasis
import Mathlib.Tactic.Linarith

/-!
# A Euclidean structure at distance at most `n` from a norm

For a norm `N` on an `n`-dimensional real inner product space `E` there is a linear
isomorphism `S` of `E` with `N x ≤ ‖S x‖ ≤ n N x`. This follows from Auerbach's theorem: with an
Auerbach basis `bᵢ` and its coordinate functionals `φᵢ` (`N bᵢ = 1`, `|φᵢ x| ≤ N x`), the map
`S x = √n ∑ᵢ φᵢ x eᵢ` (`eᵢ` orthonormal) works, since
`N x ≤ ∑ᵢ |φᵢ x| ≤ √n (∑ᵢ φᵢ x²)^{1/2}` and `(∑ᵢ φᵢ x²)^{1/2} ≤ √n N x`.

## References

* H. Auerbach, *On the area of convex curves with conjugate diameters*, PhD thesis, Lwów, 1930.
* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University
  Press, 1989.
-/

@[expose] public section

namespace MathlibExt.ConvexBody

set_option autoImplicit false

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace DualGauges

variable (D : DualGauges E)

/-- `N 0 = 0`. -/
theorem N_zero : D.N 0 = 0 := by
  have := D.N_smul 0 0 le_rfl
  rwa [zero_smul, zero_mul] at this

/-- `N` is absolutely homogeneous: `N (c • x) = |c| * N x`. -/
theorem N_smul_abs (c : ℝ) (x : E) : D.N (c • x) = |c| * D.N x := by
  rcases le_or_gt 0 c with hc | hc
  · rw [D.N_smul c x hc, abs_of_nonneg hc]
  · rw [show c • x = (-c) • (-x) by rw [neg_smul_neg], D.N_smul _ _ (by linarith), D.N_neg,
      abs_of_neg hc]

end DualGauges

/-- `E` with the norm `D.N`, as a type synonym. -/
def NormedVia (_D : DualGauges E) : Type _ := E

namespace NormedVia

variable (D : DualGauges E)

instance : AddCommGroup (NormedVia D) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (NormedVia D) := inferInstanceAs (Module ℝ E)
instance : Norm (NormedVia D) := ⟨fun x ↦ D.N x⟩
instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (NormedVia D) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- The normed-space axioms for `D.N`, given that `D.N` vanishes only at `0`. -/
theorem core (hpos : ∀ x, D.N x = 0 → x = 0) : NormedSpace.Core ℝ (NormedVia D) :=
  { norm_nonneg := fun x ↦ D.N_nonneg x
    norm_smul := fun c x ↦ by
      change D.N (c • x) = ‖c‖ * D.N x
      rw [Real.norm_eq_abs]
      exact D.N_smul_abs c x
    norm_triangle := fun x y ↦ D.N_add x y
    norm_eq_zero_iff := fun x ↦ ⟨hpos x, fun h ↦ by rw [h]; exact D.N_zero⟩ }

end NormedVia

namespace DualGauges

variable (D : DualGauges E) [FiniteDimensional ℝ E]

/-- **A Euclidean structure at distance `n`.** If `D.N` vanishes only at `0`, there is a linear
isomorphism `S` with `N x ≤ ‖S x‖ ≤ n N x`, `n = finrank ℝ E`. -/
theorem exists_euclidean (hpos : ∀ x, D.N x = 0 → x = 0) :
    ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧ ∀ x, ‖S x‖ ≤ (finrank ℝ E : ℝ) * D.N x := by
  let _ : NormedAddCommGroup (NormedVia D) := NormedAddCommGroup.ofCore (NormedVia.core D hpos)
  let _ : NormedSpace ℝ (NormedVia D) := NormedSpace.ofCore (NormedVia.core D hpos)
  obtain ⟨b, φ, hb, hφ, hbφ⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.AuerbachBasis.exists_auerbach_basis_biorthogonal
      (𝕜 := ℝ) (E := NormedVia D)
  have hn : finrank ℝ (NormedVia D) = finrank ℝ E := rfl
  let V : E → NormedVia D := fun x ↦ x
  have hφle : ∀ j (x : E), |φ j (V x)| ≤ D.N x := fun j x ↦ by
    have := (φ j).le_opNorm (V x)
    rw [hφ j, one_mul, Real.norm_eq_abs] at this
    exact this
  have hrepr : ∀ j (y : NormedVia D), φ j y = b.repr y j := by
    intro j y
    have h : (φ j : NormedVia D →ₗ[ℝ] ℝ) = b.coord j := by
      refine b.ext fun i ↦ ?_
      rw [ContinuousLinearMap.coe_coe, hbφ, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij]
    exact congrArg (fun f : NormedVia D →ₗ[ℝ] ℝ ↦ f y) h
  -- the coordinates as linear functionals on `E`
  let ψ : Fin (finrank ℝ (NormedVia D)) → E →ₗ[ℝ] ℝ := fun j ↦
    { toFun := fun x ↦ φ j (V x)
      map_add' := fun x y ↦ (φ j).map_add (V x) (V y)
      map_smul' := fun c x ↦ (φ j).map_smul c (V x) }
  let T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (NormedVia D))) :=
    (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ (NormedVia D)) → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ψ
  have hT : ∀ x, ‖T x‖ = √(∑ j, (φ j (V x)) ^ 2) := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    simp only [T, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Real.norm_eq_abs, sq_abs]
    rfl
  let I : EuclideanSpace ℝ (Fin (finrank ℝ (NormedVia D))) ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hn)).trans
      (stdOrthonormalBasis ℝ E).repr.symm
  let S0 : E →ₗ[ℝ] E := I.toLinearEquiv.toLinearMap ∘ₗ T
  have hS0 : ∀ x, ‖S0 x‖ = √(∑ j, (φ j (V x)) ^ 2) := fun x ↦ by
    rw [← hT]
    exact I.norm_map (T x)
  have hcard : ((Finset.univ : Finset (Fin (finrank ℝ (NormedVia D)))).card : ℝ) = finrank ℝ E := by
    rw [Finset.card_univ, Fintype.card_fin]
    rfl
  have hsqn : (0 : ℝ) ≤ √(finrank ℝ E : ℝ) := Real.sqrt_nonneg _
  have hup : ∀ x, ‖S0 x‖ ≤ √(finrank ℝ E : ℝ) * D.N x := fun x ↦ by
    rw [hS0, ← Real.sqrt_sq (D.N_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j, (φ j (V x)) ^ 2 ≤ ∑ _j : Fin (finrank ℝ (NormedVia D)), D.N x ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφle j x) 2
      _ = (finrank ℝ E : ℝ) * D.N x ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hlow : ∀ x, D.N x ≤ √(finrank ℝ E : ℝ) * ‖S0 x‖ := fun x ↦ by
    have h1 : D.N x ≤ ∑ j, |φ j (V x)| := by
      have hx : V x = ∑ j, φ j (V x) • b j := by
        conv_lhs => rw [← b.sum_repr (V x)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hrepr]
      calc D.N x = ‖V x‖ := rfl
        _ = ‖∑ j, φ j (V x) • b j‖ := congrArg _ hx
        _ ≤ ∑ j, ‖φ j (V x) • b j‖ := norm_sum_le _ _
        _ = ∑ j, |φ j (V x)| := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, hb j, mul_one]
    have h2 : (∑ j, |φ j (V x)|) ^ 2 ≤ (finrank ℝ E : ℝ) * ∑ j, (φ j (V x)) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ |φ j (V x)|)
      rw [hcard] at this
      simpa only [sq_abs] using this
    have h3 : ∑ j, |φ j (V x)| ≤ √(finrank ℝ E : ℝ) * ‖S0 x‖ := by
      rw [hS0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans h3
  -- the isomorphism
  let S1 : E →ₗ[ℝ] E := (√(finrank ℝ E : ℝ)) • S0
  have hS1 : ∀ x, ‖S1 x‖ = √(finrank ℝ E : ℝ) * ‖S0 x‖ := fun x ↦ by
    simp [S1, norm_smul, abs_of_nonneg hsqn]
  have hinj : Function.Injective S1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hpos
    have := hlow x
    rw [← hS1, hx, norm_zero] at this
    exact le_antisymm this (D.N_nonneg x)
  let S : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo S1 hinj).toContinuousLinearEquiv
  refine ⟨S, fun x ↦ ?_, fun x ↦ ?_⟩
  · change D.N x ≤ ‖S1 x‖
    rw [hS1]; exact hlow x
  · change ‖S1 x‖ ≤ _
    rw [hS1]
    calc √(finrank ℝ E : ℝ) * ‖S0 x‖ ≤ √(finrank ℝ E : ℝ) * (√(finrank ℝ E : ℝ) * D.N x) :=
          mul_le_mul_of_nonneg_left (hup x) hsqn
      _ = (finrank ℝ E : ℝ) * D.N x := by
          rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end DualGauges

end MathlibExt.ConvexBody
