/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152
import MathlibExt.GroupTheory.OzawaPropertyT

/-!
# Tests for `MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152`

A group with property (T) has no nontrivial homomorphism to `ℤ`, because `ℤ` acts on `ℂ` by
rotations through an arbitrarily small angle. So the theorem gives that `Out(F_n)` with `n ≥ 5` has
no nontrivial homomorphism to `ℤ`, and `ℤ` itself shows that property (T) can fail. The group
`Out(F_5)` is infinite, so its property (T) is not that of a finite group.
-/

namespace MathlibExtTest.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152

open MathlibExt.GroupTheory.OnPropertyTWanted
open MathlibExt.GroupTheory.OnPropertyTWanted.OnPropertyT (PropertyT groupRingInvolution)
open MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT
open MathlibExt.GroupTheory.OutFreeGroupShared (OutFreeGroup)
open MathlibExt.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152Wanted

/-- The rotation of `ℂ` by `θ` times the value of a homomorphism to `ℤ`. -/
private noncomputable def rotations {G : Type} [Group G] (f : G →* Multiplicative ℤ) (θ : ℝ) :
    G →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun g :=
    { LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (Complex.I * (θ * (f g).toAdd : ℝ)))
        (Complex.exp_ne_zero _) with
      norm_map' := fun x => by
        change ‖Complex.exp (Complex.I * (θ * (f g).toAdd : ℝ)) • x‖ = ‖x‖
        rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] }
  map_one' := by
    ext x
    change Complex.exp (Complex.I * (θ * (f 1).toAdd : ℝ)) * x = x
    simp
  map_mul' g h := by
    ext x
    change Complex.exp (Complex.I * (θ * (f (g * h)).toAdd : ℝ)) * x =
      Complex.exp (Complex.I * (θ * (f g).toAdd : ℝ)) *
        (Complex.exp (Complex.I * (θ * (f h).toAdd : ℝ)) * x)
    rw [← mul_assoc, ← Complex.exp_add, map_mul, toAdd_mul]
    push_cast
    ring_nf

private lemma rotations_apply {G : Type} [Group G] (f : G →* Multiplicative ℤ) (θ : ℝ) (g : G)
    (x : ℂ) : rotations f θ g x = Complex.exp (Complex.I * (θ * (f g).toAdd : ℝ)) * x := rfl

/-- A group with property (T) has no nontrivial homomorphism to `ℤ`. -/
private theorem eq_one_of_propertyT {G : Type} [Group G] (hG : PropertyT G)
    (f : G →* Multiplicative ℤ) : f = 1 := by
  obtain ⟨S, hS, hgen, hsq⟩ := hG
  have hFG : Group.FG G := Group.fg_iff.mpr ⟨_, hgen, S.finite_toSet⟩
  have hK : KazhdanPropertyT.{0, 0} G :=
    (ozawa_propertyT_iff_sum_of_squares hFG S hS hgen).mpr hsq
  obtain ⟨Q, ε, hε, h⟩ := hK
  ext g₀
  -- an angle so small that the rotations by the elements of `Q` and by `g₀` are small
  set a : G → ℝ := fun g => |((f g).toAdd : ℝ)| with ha
  have hsum : 0 ≤ ∑ g ∈ Q, a g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha0 : 0 ≤ a g₀ := abs_nonneg _
  set M : ℝ := ∑ g ∈ Q, a g + a g₀ + 1 with hM
  have hM0 : 0 < M := by linarith
  set θ : ℝ := min ε 1 / M with hθ
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M = min ε 1 := div_mul_cancel₀ _ hM0.ne'
  have hsmall : ∀ g, a g < M → |θ * ((f g).toAdd : ℝ)| < min ε 1 := fun g hg => by
    rw [abs_mul, abs_of_pos hθ0, ← hθM]
    exact mul_lt_mul_of_pos_left hg hθ0
  obtain ⟨w, hw0, hw⟩ := h ℂ (rotations f θ) ⟨1, by simp, fun g hg => by
    rw [rotations_apply, mul_one]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_lt
      ((hsmall g ?_).trans_le (min_le_left _ _))
    have := Finset.single_le_sum (f := a) (fun _ _ => abs_nonneg _) hg
    linarith⟩
  have h1 := hw g₀
  rw [rotations_apply, mul_eq_right₀ hw0, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 : θ * ((f g₀).toAdd : ℝ) = k * (2 * Real.pi) := by
    have h3 : Complex.I * ((θ * ((f g₀).toAdd : ℝ) : ℝ) : ℂ) =
        Complex.I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h3
  have h4 := (hsmall g₀ (by linarith)).trans_le (min_le_right _ _)
  have h5 : k = 0 := by
    by_contra hk0
    have h6 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h4
    nlinarith [Real.pi_gt_three]
  rw [h5, Int.cast_zero, zero_mul, mul_eq_zero, Int.cast_eq_zero] at h2
  exact h2.resolve_left hθ0.ne'

-- Property (T) is not vacuous: the infinite cyclic group does not have it.
example : ¬ PropertyT (Multiplicative ℤ) := fun h => by
  have h1 := DFunLike.congr_fun (eq_one_of_propertyT h (MonoidHom.id _)) (Multiplicative.ofAdd 1)
  exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

-- The smallest rank of the theorem, with the sum of squares written out.
example : ∃ S : Finset (OutFreeGroup 5), Subgroup.closure (S : Set (OutFreeGroup 5)) = ⊤ ∧
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ ξ : Finset (MonoidAlgebra ℝ (OutFreeGroup 5)),
      OnPropertyT.Laplacian S ^ 2 - Λ • OnPropertyT.Laplacian S =
        ∑ x ∈ ξ, groupRingInvolution x * x := by
  obtain ⟨S, -, hgen, Λ, hΛ, ξ, hξ⟩ := outFreeGroupHasPropertyT_holds 5 le_rfl
  exact ⟨S, hgen, Λ, hΛ, ξ, hξ⟩

-- The smallest rank, and a rank where indices outside the first five occur.
example (f : OutFreeGroup 5 →* Multiplicative ℤ) : f = 1 :=
  eq_one_of_propertyT (outFreeGroupHasPropertyT_holds 5 le_rfl) f

example (f : OutFreeGroup 7 →* Multiplicative ℤ) : f = 1 :=
  eq_one_of_propertyT (outFreeGroupHasPropertyT_holds 7 (by omega)) f

/-- `Out(F_n)` acts on the homomorphisms from `F_n` to `ℤ`. -/
private def action (n : ℕ) :
    OutFreeGroup n →* Equiv.Perm (FreeGroup (Fin n) →* Multiplicative ℤ) :=
  QuotientGroup.lift _
    { toFun := fun φ =>
        { toFun := fun u => u.comp (φ⁻¹).toMonoidHom
          invFun := fun u => u.comp φ.toMonoidHom
          left_inv := fun u => by ext; simp
          right_inv := fun u => by ext; simp }
      map_one' := by ext; simp
      map_mul' := fun φ ψ => by ext; simp }
    (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨x, rfl⟩
      ext u i
      simp [mul_comm]))

/-- The automorphism of `F_5` that multiplies the first generator by the second one. -/
private def transvection : MulAut (FreeGroup (Fin 5)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i => if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of i)
    (FreeGroup.lift fun i => if i = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ else FreeGroup.of i)
    (by ext i; by_cases h : i = 0 <;> simp [h]) (by ext i; by_cases h : i = 0 <;> simp [h])

-- `Out(F_5)` is infinite: the powers of the class of a transvection are distinct.
example : Infinite (OutFreeGroup 5) := by
  let u : FreeGroup (Fin 5) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = 1 then Multiplicative.ofAdd 1 else 1
  have h : ∀ k : ℕ, u ((transvection ^ k) (FreeGroup.of 0)) = Multiplicative.ofAdd (k : ℤ) ∧
      (transvection ^ k) (FreeGroup.of 1) = FreeGroup.of 1 := by
    intro k
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have h0 : transvection (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1 := by
        simp [transvection]
      have h1 : transvection (FreeGroup.of 1) = FreeGroup.of 1 := by simp [transvection]
      rw [pow_succ, MulAut.mul_apply, MulAut.mul_apply, h0, h1, map_mul, map_mul, ih.1, ih.2]
      exact ⟨by simp [u, ofAdd_add], rfl⟩
  refine Infinite.of_injective (fun k : ℕ => (transvection ^ k : OutFreeGroup 5)⁻¹)
    fun j k hjk => ?_
  have h1 := congrArg (fun g => action 5 g u (FreeGroup.of 0)) hjk
  have h2 : ∀ k : ℕ, action 5 (transvection ^ k : OutFreeGroup 5)⁻¹ u (FreeGroup.of 0) =
      u ((transvection ^ k) (FreeGroup.of 0)) := fun k => rfl
  simp only [h2, (h _).1] at h1
  exact_mod_cast Multiplicative.ofAdd.injective h1

end MathlibExtTest.GroupTheory.OutFreeGroupPropertyTAIMGeometricGroupTheoryProblem152
