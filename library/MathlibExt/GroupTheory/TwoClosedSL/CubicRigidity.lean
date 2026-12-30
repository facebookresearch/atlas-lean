/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.VectorOrbits

/-!
# Cubic differences determine the first orbit

Suppose the point stabilizer contains the upper transvections and has order thirteen or
thirty-nine. After matching the two coordinate points, describe the map on representatives
of the finite slopes by a function of the slope. Each stabilizer multiplier has cube one,
so the function preserves cubes of differences. A second normalization fixes slope one.
Comparisons at zero, one, and two then recover each slope. Scaling gives agreement on the
points represented by all nonzero vectors.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "F" => ZMod 13
local notation "V" => Fin 2 → F
local notation "S" => SL(2, F)

/-- A map of `ZMod 13` fixing zero and one and preserving cubes of differences is the identity. -/
public theorem rigid_cubes (f : F → F) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h : ∀ s t, (f s - f t) ^ 3 = (s - t) ^ 3) : ∀ t, f t = t := by
  have two : ∀ u : F, u ^ 3 = (2 : F) ^ 3 → (u - 1) ^ 3 = 1 → u = 2 := by decide
  have unique : ∀ u t : F, u ^ 3 = t ^ 3 → (u - 1) ^ 3 = (t - 1) ^ 3 →
      (u - 2) ^ 3 = (t - 2) ^ 3 → u = t := by decide
  have h2 := two (f 2) (by simpa [h0] using h 2 0)
    (by simpa only [h1, show ((2 : F) - 1) ^ 3 = 1 by decide] using h 2 1)
  intro t
  exact unique _ _ (by simpa [h0] using h t 0) (by simpa only [h1] using h t 1)
    (by simpa only [h2] using h t 2)

/-- A finite slope `t` represented by the vector `(t, 1)`. -/
@[expose] public def slope (t : F) : V := ![t, 1]

/-- A vector representing a finite slope is nonzero. -/
public theorem slope_ne_zero (t : F) : slope t ≠ 0 := by
  intro h
  simpa [slope] using congrFun h 1

/-- Every nonzero vector is a unit multiple of the first vector or of a finite slope. -/
private theorem axis_or_slope {v : V} (hv : v ≠ 0) :
    (∃ a : Fˣ, v = a • axis) ∨ ∃ (a : Fˣ) (t : F), v = a • slope t := by
  by_cases h : v 1 = 0
  · have h' : v 0 ≠ 0 := fun e => hv (funext fun i => by fin_cases i <;> simp [h, e])
    left
    refine ⟨Units.mk0 _ h', ?_⟩
    ext i
    fin_cases i <;> simp [axis, h, Units.smul_def]
  · right
    refine ⟨Units.mk0 _ h, v 0 / v 1, ?_⟩
    ext i
    fin_cases i <;> simp [slope, Units.smul_def, mul_div_cancel₀ _ h]

variable {Ω : Type*} [MulAction S Ω] {x : Ω} {σ : Ω → Ω}

private theorem scale_agreement (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    (hp : ∀ y z, ∃ g : S, σ y = g • y ∧ σ z = g • z) {v : V} (hv : v ≠ 0) {k : S}
    (he : σ (point x v) = k • point x v) (a : Fˣ) :
    σ (point x (a • v)) = k • point x (a • v) := by
  obtain ⟨g, h, e⟩ := hp (point x v) (point x (a • v))
  have h' : point x (g • v) = point x (k • v) := by
    rw [point_smul hu g hv, ← h, he, point_smul hu k hv]
  obtain ⟨b, hb', he'⟩ := scale_of_point_eq hu hb ((smul_ne_zero_iff_ne g).mpr hv)
    ((smul_ne_zero_iff_ne k).mpr hv) h'
  have hn := (smul_ne_zero_iff_ne a).mpr hv
  rw [e, ← point_smul hu g hn, ← point_smul hu k hn, smul_comm g, smul_comm k, he',
    smul_comm a b, point_scale hu
      ((smul_ne_zero_iff_ne a).mpr ((smul_ne_zero_iff_ne k).mpr hv)) hb']

private theorem cube_multiplier (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    (hc : Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39)
    {a : Fˣ} (ha : a ∈ multipliers (stabilizer S x)) : a.val ^ 3 = 1 := by
  have he := eq_one_of_mem_upper_multipliers (multiplier_pow_index le_rfl hu hb ha)
  have hi := upper.relIndex_mul_card (stabilizer S x)
  rw [inf_eq_left.mpr hu, card_upper] at hi
  have hd : upper.relIndex (stabilizer S x) ∣ 3 := by
    have h : upper.relIndex (stabilizer S x) = 1 ∨ upper.relIndex (stabilizer S x) = 3 := by omega
    exact (Nat.dvd_prime Nat.prime_three).mpr h
  have h3 : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one he).trans hd)
  exact (Units.val_pow_eq_pow_val a 3).symm.trans (congrArg Units.val h3)

private theorem slope_image (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    (hp : ∀ y z, ∃ g : S, σ y = g • y ∧ σ z = g • z)
    (hfix : σ (point x axis) = point x axis) (t : F) :
    ∃ s : F, σ (point x (slope t)) = point x (slope s) := by
  obtain ⟨g, hg, he⟩ := hp (point x axis) (point x (slope t))
  have hn := (smul_ne_zero_iff_ne g).mpr (slope_ne_zero t)
  obtain ⟨a, ha, hd⟩ := area_of_pair hu hb axis_ne_zero (slope_ne_zero t) axis_ne_zero hn
    (hfix.symm.trans hg) (point_smul hu g (slope_ne_zero t))
  have h : (a • g • slope t) 1 = 1 := by
    simpa [area, axis, slope, Units.smul_def] using hd.symm
  have hs : slope ((a • g • slope t) 0) = a • g • slope t := by
    ext i
    fin_cases i
    · rfl
    · exact h.symm
  exact ⟨_, by rw [hs, point_scale hu hn ha, point_smul hu g (slope_ne_zero t), he]⟩

private theorem normalized_orbit (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel)
    (hc : Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39)
    (hp : ∀ y z, ∃ g : S, σ y = g • y ∧ σ z = g • z)
    (hfix : σ (point x axis) = point x axis)
    (hzero : σ (point x (slope 0)) = point x (slope 0)) :
    ∃ k : S, ∀ y ∈ orbit S x, σ y = k • y := by
  choose f hf using slope_image hu hb hp hfix
  have diff (s t : F) : ∃ a ∈ multipliers (stabilizer S x), s - t = a.val * (f s - f t) := by
    obtain ⟨g, hs, ht⟩ := hp (point x (slope s)) (point x (slope t))
    obtain ⟨a, ha, e⟩ := area_of_pair hu hb (slope_ne_zero s) (slope_ne_zero t)
      (slope_ne_zero (f s)) (slope_ne_zero (f t)) ((hf s).symm.trans hs) ((hf t).symm.trans ht)
    exact ⟨a, ha, by simpa [area, slope] using e⟩
  have f0 : f 0 = 0 := by
    obtain ⟨b, _, e⟩ := scale_of_point_eq hu hb (slope_ne_zero (f 0)) (slope_ne_zero 0)
      ((hf 0).symm.trans hzero)
    simpa [slope, Units.smul_def] using congrFun e 0
  obtain ⟨a, ha, h1⟩ := diff 1 0
  have a3 := cube_multiplier hu hb hc ha
  have hf' : ∀ t : F, a.val * f t = t := by
    refine rigid_cubes (fun t => a.val * f t) (by simp [f0]) (by simpa [f0] using h1.symm) ?_
    intro s t
    obtain ⟨b, hb', e⟩ := diff s t
    rw [← mul_sub, mul_pow, a3, one_mul, e, mul_pow, cube_multiplier hu hb hc hb', one_mul]
  let k := SpecialLinearGroup.diag2 a.val a.ne_zero
  have hex : σ (point x axis) = k • point x axis := by
    have he : k • axis = a • axis := SpecialLinearGroup.diag2_smul_single_i₁ a.ne_zero
    rw [hfix, ← point_smul hu k axis_ne_zero, he, point_scale hu axis_ne_zero ha]
  have hsl (t : F) : σ (point x (slope t)) = k • point x (slope t) := by
    have h : a • k • slope t = slope (f t) := by
      have h' : a.val * (a.val * t) = f t := by
        calc
          _ = a.val ^ 3 * f t := by rw [pow_succ, pow_two, mul_assoc, mul_assoc, hf' t]
          _ = _ := by rw [a3, one_mul]
      dsimp only [k]
      rw [Units.smul_def, SpecialLinearGroup.smul_def, SpecialLinearGroup.diag2_coe',
        Matrix.smul_eq_mulVec]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i
      · change a.val * (a.val * t + 0 * 1) = f t
        rwa [zero_mul, add_zero]
      · change a.val * (0 * t + a.val⁻¹ * 1) = 1
        rw [zero_mul, zero_add, mul_one, mul_inv_cancel₀ a.ne_zero]
    rw [hf, ← h, point_scale hu ((smul_ne_zero_iff_ne k).mpr (slope_ne_zero t)) ha,
      point_smul hu k (slope_ne_zero t)]
  refine ⟨k, ?_⟩
  rintro _ ⟨g, rfl⟩
  change σ (g • x) = k • (g • x)
  rw [← point_smul_axis hu g]
  rcases axis_or_slope ((smul_ne_zero_iff_ne g).mpr axis_ne_zero) with ⟨b, e⟩ | ⟨b, t, e⟩
  · rw [e]
    exact scale_agreement hu hb hp axis_ne_zero hex b
  · rw [e]
    exact scale_agreement hu hb hp (slope_ne_zero t) (hsl t) b

/-- On an orbit whose basepoint stabilizer contains the upper transvections and has order
thirteen or thirty-nine, a map realized on every ordered pair by some element of
`SL(2, ZMod 13)` is realized on the orbit by a single element. -/
public theorem vector_orbit_agreement (hu : upper ≤ stabilizer S x)
    (hc : Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39)
    (hp : ∀ y z, ∃ g : S, σ y = g • y ∧ σ z = g • z) :
    ∃ k : S, ∀ y ∈ orbit S x, σ y = k • y := by
  have hn : stabilizer S x ≠ ⊤ := by
    intro he
    rw [he, card_top, card_sl] at hc
    omega
  obtain ⟨g, he, hf⟩ := hp (point x axis) (point x (slope 0))
  let τ := fun y => g⁻¹ • σ y
  have ht (y z : Ω) : ∃ k : S, τ y = k • y ∧ τ z = k • z := by
    obtain ⟨k, h, e⟩ := hp y z
    exact ⟨g⁻¹ * k, by simp [τ, h, mul_smul], by simp [τ, e, mul_smul]⟩
  obtain ⟨k, hk⟩ := normalized_orbit hu (le_borel_of_upper_le hu hn) hc ht
    (by simp [τ, he]) (by simp [τ, hf])
  exact ⟨g * k, fun y hy => by rw [mul_smul, ← hk y hy, show τ y = g⁻¹ • σ y from rfl,
    smul_inv_smul]⟩

end MathlibExt.GroupTheory.TwoClosedSL
