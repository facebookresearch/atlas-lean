/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.LevelDescent
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0

/-!
# A uniform bound for reductions of integral forms

Initial coefficients embed the module of integral expansions at fixed weight and
level in a finite power of ℤ. The submodules with bounded degree after reduction
therefore stabilize. An auxiliary form reducing to one allows a common integer
character to be removed while multiplying the weight by six.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open UpperHalfPlane ModularForm CongruenceSubgroup PowerSeries
open scoped MatrixGroups

local notation "Z" => PowerSeries ℤ
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))

private noncomputable def integralSeries (N : ℕ) (k : ℤ) : Submodule ℤ Z where
  carrier := {a | ∃ f : ModularForm (Gamma0 N) k, qExpansion 1 f = liftQ a}
  zero_mem' := ⟨0, by rw [FunLike.coe_zero, qExpansion_zero, map_zero]⟩
  add_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, by rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (one_mem_strictPeriods_Gamma0 N), hf, hg, map_add]⟩
  smul_mem' := by
    rintro c a ⟨f, hf⟩
    refine ⟨(c : ℂ) • f, ?_⟩
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0 N),
      hf, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem integralSeries_fg (N : ℕ) [NeZero N] (k : ℤ) : (integralSeries N k).FG := by
  let B := (k * (Gamma0 N).index).toNat / 12 + 1
  let c : integralSeries N k →ₗ[ℤ] (Fin B → ℤ) :=
    LinearMap.pi fun i => (coeff i.val (R := ℤ)).comp (integralSeries N k).subtype
  have hi : Function.Injective c := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, hf⟩ := x.property
    have he : f = 0 := by
      apply sturm_bound_Gamma0
      intro n hn
      have hz : coeff n x.val = 0 := congrFun (LinearMap.mem_ker.mp hx)
        ⟨n, Nat.lt_succ_of_le hn⟩
      rw [hf, coeff_map, hz, map_zero]
    apply Subtype.ext
    apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
    change liftQ x.val = liftQ 0
    rw [← hf, he, FunLike.coe_zero, qExpansion_zero, map_zero]
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective c hi)

private theorem uniform_span {M : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t) (d : ℕ) :
    ∃ n : ℕ, ∀ (f : ModularForm (Gamma0 (3 * M)) (6 * (d : ℤ))) (a : Z),
      qExpansion 1 f = liftQ a → red a ∈ powerSpan levelThreeSeries n := by
  let L := integralSeries (3 * M) (6 * (d : ℤ))
  let ρ := (red).toAddMonoidHom.toIntLinearMap
  let U (n : ℕ) := L ⊓ ((powerSpan levelThreeSeries n).restrictScalars ℤ).comap ρ
  have hU : Monotone U := by
    intro i j hij x hx
    have hs : powerSpan levelThreeSeries i ≤ powerSpan levelThreeSeries j :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hij))
    exact ⟨hx.1, hs hx.2⟩
  have hu : (⨆ i, U i) = L := by
    refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
    intro x hx
    obtain ⟨f, hf⟩ := hx
    obtain ⟨n, hn⟩ := level_descent ht d f x hf
    exact Submodule.mem_iSup_of_mem n (show x ∈ U n from ⟨⟨f, hf⟩, hn⟩)
  have hL : L.FG := integralSeries_fg _ _
  obtain ⟨n, hn⟩ := hL.stabilizes_of_iSup_eq ⟨U, hU⟩ hu
  refine ⟨n, fun f a ha => ?_⟩
  have hm : a ∈ L := ⟨f, ha⟩
  rw [hn] at hm
  exact hm.2

/-- For `M` a power of two and `k` natural, fix an integer character of level `3M`.
Suppose one weight-`k` form on `Γ₁(3M)` of this character has an integral expansion
reducing to one. All integral expansions of such forms of the same weight and character
reduce into one common finite span of powers of the level-three divisor series. -/
public theorem uniform_character_span {M k : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t)
    (ε : DirichletCharacter ℤ (3 * M))
    (F : ModularForm (Gamma1 (3 * M)) (k : ℤ))
    (hF : HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) F)
    (A : Z) (hA : qExpansion 1 F = liftQ A) (h1 : red A = 1) :
    ∃ n : ℕ, ∀ (f : ModularForm (Gamma1 (3 * M)) (k : ℤ)) (a : Z),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f →
      qExpansion 1 f = liftQ a → red a ∈ powerSpan levelThreeSeries n := by
  obtain ⟨n, hn⟩ := uniform_span ht k
  refine ⟨n, fun f a hf ha => ?_⟩
  let g := f.mul (F.pow 5)
  have inv (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (3 * M)) :
      (g : ℍ → ℂ) ∣[(k : ℤ) + (↑(5 : ℕ) : ℤ) * k] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = g := by
    have hu : IsUnit (ε (γ 1 1 : ℤ)) := ((Group.isUnit (⟨γ, hγ⟩ : Gamma0 (3 * M))).map
      (Gamma0Map _)).map ε
    dsimp only [g]
    rw [ModularForm.coe_mul, ModularForm.coe_pow, mul_slash, pow_slash,
      hasNebentypus_iff_slash.mp hf γ hγ, hasNebentypus_iff_slash.mp hF γ hγ]
    rcases Int.isUnit_iff.mp hu with h | h <;>
      simp [MulChar.ringHomComp_apply, h, (by decide : Odd 5).neg_pow]
  let g₀ : ModularForm (Gamma0 (3 * M)) ((k : ℤ) + (↑(5 : ℕ) : ℤ) * k) := {
    toFun := g
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact inv γ hγ
    holo' := g.holo'
    bdd_at_cusps' := fun hc => g.bdd_at_cusps' hc.of_isFiniteRelIndex }
  have hp : (1 : ℝ) ∈ (Gamma1 (3 * M) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have h := hn (ModularForm.mcast (by push_cast; ring) g₀ rfl) (a * A ^ 5) (by
    rw [ModularForm.qExpansion_mcast]
    change qExpansion 1 (f.mul (F.pow 5)) = _
    rw [ModularForm.qExpansion_mul one_pos hp, ModularForm.qExpansion_pow one_pos hp,
      ha, hA, map_mul, map_pow])
  simpa only [map_mul, map_pow, h1, one_pow, mul_one] using h

end MetaMathlibExt.RegularOverpartitionDyadicDensity
