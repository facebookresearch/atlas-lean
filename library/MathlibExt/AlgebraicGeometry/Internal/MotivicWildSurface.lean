/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildIntrinsic

/-!
# Separation of the stabilised surface fields in characteristic five

Over algebraically closed `k` of characteristic five, take `a ≠ 0` with elliptic `model a` and
nonzero `c₄,c₆`. Compare exponent-one and exponent-two presentations for `X⁴+X` in the same ambient
field. After removing the free variables, apply the differential obstruction on the split line.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic Wild

variable {k K B : Type} [Field k] [Field K] [Field B] [Algebra k K] {a : k}

private theorem inverse_variable (B : Type) [Field B] :
    ∃ l : B[X] →+* RatFunc B, Function.Injective l ∧
      (∀ b, l (C b) = RatFunc.C b) ∧ l X = RatFunc.X⁻¹ := by
  let z := (RatFunc.X : RatFunc B)⁻¹
  have ht : Transcendental B z := fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  exact ⟨(aeval (R := B) z).toRingHom, transcendental_iff_injective.mp ht,
    fun c => aeval_C _ c, aeval_X z⟩

variable [IsAlgClosed k] [CharP k 5]

private theorem no_wild_surface (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) {t u T U : K}
    {i j : CubicField a →ₐ[k] K} (h₁ : Surface i t u) (h₂ : Surface j T U)
    (hx : i (w a) = S t ^ 1 * u ^ 5) (hy : j (w a) = S T ^ 2 * U ^ 5) : False := by
  let B := CubicField a
  let M := RatFunc B
  let z := (RatFunc.X : M)
  have hB : CharP B 5 := charP_of_injective_ringHom (algebraMap k B).injective 5
  have hw : w a ≠ 0 := fun h => w_not_fifth ha hΔ 0 (by simp [h])
  obtain ⟨σ, hσ⟩ := compare_copies i j (cubic_intrinsic ha hΔ h₂ (.inr rfl) hy i)
    (cubic_intrinsic ha hΔ h₁ (.inl rfl) hx j)
  obtain ⟨f, D, d, hf, _, hfu, hD, _, hk, hz, hkill⟩ :=
    split_with_derivative ha hΔ h₁ (.inl rfl) hx
  have ht : Transcendental B (f T) := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hc⟩
    have hpow : T ^ 5 = j (σ.symm c) := by
      apply f.injective
      rw [map_pow, hσ, σ.apply_symm_apply, hf, hc, map_pow]
    let alg := j.toRingHom.toAlgebra
    apply h₂.1.pow (by decide : 0 < 5)
    rw [hpow]
    exact isAlgebraic_algebraMap (σ.symm c)
  obtain ⟨_, hS, _, hA⟩ := nonzero_at_transcendental ht
  have hU : f U ≠ 0 := by
    have h₀ : U ≠ 0 := fun h => (_root_.map_ne_zero j).mpr hw (hy.trans (by simp [h]))
    exact (_root_.map_ne_zero f).mpr h₀
  have hV : f u ≠ 0 := by
    have h₀ : u ≠ 0 := fun h => (_root_.map_ne_zero i).mpr hw (hx.trans (by simp [h]))
    exact (_root_.map_ne_zero f).mpr h₀
  have hβ : (RatFunc.C (σ (w a)) : M) ^ 5 = S (f T) ^ 2 * f U ^ 5 := by
    rw [← map_pow, ← hf, ← hσ, hy]
    simp only [S, map_mul, map_pow, map_add]
  obtain ⟨g, hg, he, hne⟩ := recover hA hS hU hβ
  have hnc (b : B) : g ≠ algebraMap B[X] M (C b) := by
    intro hh
    apply ht
    rw [← hg, hh, RatFunc.algebraMap_C, ← map_pow, ← RatFunc.algebraMap_eq_C]
    exact isAlgebraic_algebraMap _
  obtain ⟨l, hl, hlc, hlx⟩ := inverse_variable B
  have hs : S z ≠ 0 := (nonzero_at_transcendental (RatFunc.transcendental_X (K := B))).2.1
  rw [Nat.cast_one, one_mul] at hz
  refine no_rational_change ha hΔ h₄ h₆ σ d hk D (RatFunc.algebraMap_injective B) hl
    (fun b => (hlc b).trans (RatFunc.algebraMap_C b).symm) ?_ ?_ ?_ ?_ g.isCoprime_num_denom
    g.denom_ne_zero g.num_div_denom.symm hne hnc (hkill U) (hkill u) hU hV ?_ ?_
  · rw [hlx, RatFunc.algebraMap_X]
  · intro b; rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, hD]
  · rw [RatFunc.algebraMap_X]; exact hz
  · rw [RatFunc.algebraMap_X]; exact hs
  · rw [RatFunc.algebraMap_C]; exact he
  · rw [RatFunc.algebraMap_C, RatFunc.algebraMap_X, hfu, pow_one, div_mul_cancel₀ _ hs]

/-- Over an algebraically closed field of characteristic five, for `a ≠ 0` and elliptic `model a`
with nonzero `c₄,c₆`, no common ambient field admits both exponent-one and exponent-two stabilised
presentations for `X⁴+X`. -/
theorem no_wild_presentation (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) {R L : IntermediateField k K}
    (h₁ : Presentation a (X ^ 4 + X) 1 R) (h₂ : Presentation a (X ^ 4 + X) 2 L) : False := by
  have hRL := le_antisymm (contained ha hΔ (.inl rfl) h₁ h₂.1)
    (contained ha hΔ (.inr rfl) h₂ h₁.1)
  subst L
  obtain ⟨_, i, t, u, hi, _, hx⟩ := h₁
  obtain ⟨_, j, T, U, hj, _, hy⟩ := h₂
  rw [map_add, map_pow, aeval_X] at hx hy
  exact no_wild_surface ha hΔ h₄ h₆ hi hj hx hy

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
