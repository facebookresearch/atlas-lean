/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The phase equation for the finite square well

## i. Overview

Write the matching angle as `arcsin (z / q)`, where `q` is the depth phase. On the
physical interval `0 < z < q` the accumulated phase `z + arcsin (z / q)` is strictly
increasing. The admissible half-periods can thus be counted without evaluating a tangent
or a cotangent at a pole.
-/

open Set Filter Topology Real

namespace FiniteSquareWell

private theorem phase_strictMono {q : ℝ} (hq : 0 < q) :
    StrictMono (fun z : ℝ => z + arcsin (z / q)) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (monotone_arcsin (div_le_div_of_nonneg_right h.le hq.le))

private theorem exists_phase_root (i : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ z ∈ Icc ((i : ℝ) * π / 2) (((i : ℝ) + 1) * π / 2),
      z + arcsin (z / q) = ((i : ℝ) + 1) * π / 2 := by
  let a := (i : ℝ) * π / 2
  let b := ((i : ℝ) + 1) * π / 2
  let f := fun z : ℝ => z + arcsin (z / q)
  have hab : b = a + π / 2 := by dsimp [a, b]; ring
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : Continuous f := continuous_id.add (continuous_id.div_const q).arcsin
  change b ∈ f '' Icc a b
  apply intermediate_value_Icc (show a ≤ b by linarith [Real.pi_pos]) hc.continuousOn
  exact ⟨by change a + arcsin (a / q) ≤ b; linarith [arcsin_le_pi_div_two (a / q)],
    by change b ≤ b + arcsin (b / q); linarith [arcsin_nonneg.mpr (div_nonneg hb.le hq.le)]⟩

/-- For `q > 0`, `levelPhase i q` is the unique real `z` satisfying
`z + Real.arcsin (z / q) = (i + 1) π / 2`. A bound level requires `0 < z < q`.
At `z = q` the level is at threshold. For `z > q` no real angle has sine `z / q`,
but Lean's `Real.arcsin` takes the value `π / 2`, extending the equation beyond the
physical interval. Neither case gives a bound level. For `q ≤ 0` the value is defined as zero.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the phase form is derived here. -/
public noncomputable def levelPhase (i : ℕ) (q : ℝ) : ℝ :=
  if hq : 0 < q then (exists_phase_root i hq).choose else 0

private theorem levelPhase_spec (i : ℕ) {q : ℝ} (hq : 0 < q) :
    levelPhase i q ∈ Icc ((i : ℝ) * π / 2) (((i : ℝ) + 1) * π / 2) ∧
      levelPhase i q + arcsin (levelPhase i q / q) = ((i : ℝ) + 1) * π / 2 := by
  simpa only [levelPhase, dite_eq_left hq] using (exists_phase_root i hq).choose_spec

/-- The level lies strictly inside the well's allowed phase range precisely for indices
below `⌈2q/π⌉`. Equality at the well depth is not an additional level.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the endpoint count is derived here. -/
public theorem levelPhase_lt_depth_iff (i : ℕ) {q : ℝ} (hq : 0 < q) :
    levelPhase i q < q ↔ i < Nat.ceil (2 * q / π) := by
  rw [← (phase_strictMono hq).lt_iff_lt, Nat.lt_ceil, lt_div_iff₀ Real.pi_pos]
  rw [(levelPhase_spec i hq).2, div_self hq.ne', arcsin_one]
  constructor <;> intro h <;> linarith

/-- An admissible level phase lies strictly between its two successive half-period
endpoints; it is the unique solution of its phase equation there, or anywhere on the line.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; uniqueness in phase form is derived here. -/
public theorem levelPhase_characterization (i : ℕ) {q : ℝ} (hq : 0 < q)
    (hi : i < Nat.ceil (2 * q / π)) :
    levelPhase i q ∈ Ioo ((i : ℝ) * π / 2) (((i : ℝ) + 1) * π / 2) ∧
      ∀ z : ℝ, z + arcsin (z / q) = ((i : ℝ) + 1) * π / 2 ↔ z = levelPhase i q := by
  obtain ⟨hb, he⟩ := levelPhase_spec i hq
  have hlt := (levelPhase_lt_depth_iff i hq).2 hi
  have hangle := arcsin_lt_pi_div_two.mpr ((div_lt_one hq).mpr hlt)
  have hleft : (i : ℝ) * π / 2 < levelPhase i q := by linarith
  have hbase : 0 ≤ (i : ℝ) * π / 2 := by positivity
  have hz := lt_of_le_of_lt hbase hleft
  refine ⟨⟨hleft, by linarith [arcsin_pos.mpr (div_pos hz hq)]⟩, fun z => ?_⟩
  exact ⟨fun h => (phase_strictMono hq).injective (h.trans he.symm), fun h => h ▸ he⟩

/-- At increasing depth phase, each fixed level phase tends to the upper endpoint
of its half-period.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the limit follows from the phase equation. -/
public theorem tendsto_levelPhase (i : ℕ) :
    Tendsto (levelPhase i) atTop (𝓝 (((i : ℝ) + 1) * π / 2)) := by
  let b := ((i : ℝ) + 1) * π / 2
  have hbound : Tendsto (fun q : ℝ => b / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun q : ℝ => levelPhase i q / q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      exact div_nonneg (le_trans (by positivity) (levelPhase_spec i hq).1.1) hq.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      exact div_le_div_of_nonneg_right (levelPhase_spec i hq).1.2 hq.le
  have hang : Tendsto (fun q : ℝ => arcsin (levelPhase i q / q)) atTop (𝓝 0) := by
    simpa only [arcsin_zero] using hratio.arcsin
  have hlim : Tendsto (fun q : ℝ => b - arcsin (levelPhase i q / q)) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hang
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  exact sub_eq_iff_eq_add.mpr (levelPhase_spec i hq).2.symm

private theorem phase_components {q z : ℝ} (hz : z ∈ Ioo 0 q) :
    q * sin (arcsin (z / q)) = z ∧ q * cos (arcsin (z / q)) = √(q ^ 2 - z ^ 2) := by
  have hq := hz.1.trans hz.2
  have h₁ : q * sin (arcsin (z / q)) = z := by
    rw [sin_arcsin (by linarith [div_pos hz.1 hq]) ((div_lt_one hq).mpr hz.2).le]
    field_simp
  refine ⟨h₁, ?_⟩
  have h₂ : (q * cos (arcsin (z / q))) ^ 2 = q ^ 2 - z ^ 2 := by
    calc
      _ = q ^ 2 - (q * sin (arcsin (z / q))) ^ 2 := by
        linear_combination q ^ 2 * sin_sq_add_cos_sq (arcsin (z / q))
      _ = _ := by rw [h₁]
  rw [← h₂, Real.sqrt_sq (mul_nonneg hq.le (cos_arcsin_nonneg _))]

/-- For an interior phase `0 < z < q`, even matching is equivalent to the vanishing of
`cos (z + arcsin (z / q))`, and odd matching to the vanishing of its sine. Both matching
conditions exclude their poles.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the angle-addition form is derived here. -/
public theorem matching_iff_phase {q z : ℝ} (hz : z ∈ Ioo 0 q) :
    ((cos z ≠ 0 ∧ z * tan z = √(q ^ 2 - z ^ 2)) ↔ cos (z + arcsin (z / q)) = 0) ∧
    ((sin z ≠ 0 ∧ -z * cot z = √(q ^ 2 - z ^ 2)) ↔ sin (z + arcsin (z / q)) = 0) := by
  have hq := hz.1.trans hz.2
  obtain ⟨hs, hc⟩ := phase_components hz
  have he : q * cos (z + arcsin (z / q)) = cos z * √(q ^ 2 - z ^ 2) - z * sin z := by
    rw [cos_add]
    linear_combination cos z * hc - sin z * hs
  have ho : q * sin (z + arcsin (z / q)) = sin z * √(q ^ 2 - z ^ 2) + z * cos z := by
    rw [sin_add]
    linear_combination sin z * hc + cos z * hs
  rw [tan_eq_sin_div_cos, cot_eq_cos_div_sin]
  constructor
  · constructor
    · rintro ⟨h, hm⟩
      field_simp [h] at hm
      have hzero : q * cos (z + arcsin (z / q)) = 0 := by linarith only [he, hm]
      exact (mul_eq_zero.mp hzero).resolve_left hq.ne'
    · intro h
      rw [h, mul_zero] at he
      have hn : cos z ≠ 0 := by
        intro hc₀
        rw [hc₀, zero_mul, zero_sub, eq_neg_iff_add_eq_zero] at he
        have hs₀ : sin z = 0 := by
          apply (mul_eq_zero.mp (by linarith only [he] : z * sin z = 0)).resolve_left hz.1.ne'
        simpa [hs₀, hc₀] using sin_sq_add_cos_sq z
      exact ⟨hn, by field_simp [hn]; linarith only [he]⟩
  · constructor
    · rintro ⟨h, hm⟩
      field_simp [h] at hm
      have hzero : q * sin (z + arcsin (z / q)) = 0 := by linarith only [ho, hm]
      exact (mul_eq_zero.mp hzero).resolve_left hq.ne'
    · intro h
      rw [h, mul_zero] at ho
      have hn : sin z ≠ 0 := by
        intro hs₀
        rw [hs₀, zero_mul, zero_add] at ho
        have hc₀ := (mul_eq_zero.mp ho.symm).resolve_left hz.1.ne'
        simpa [hs₀, hc₀] using sin_sq_add_cos_sq z
      exact ⟨hn, by field_simp [hn]; linarith only [ho]⟩

/-- For `0 < z < q`, the cosine or sine of `z + arcsin (z / q)` vanishes exactly when
`z = levelPhase i q` for some index `i < ⌈2q/π⌉`. Neither endpoint is included.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the index characterization is derived here. -/
public theorem phase_is_level_iff {q z : ℝ} (hz : z ∈ Ioo 0 q) :
    (cos (z + arcsin (z / q)) = 0 ∨ sin (z + arcsin (z / q)) = 0) ↔
      ∃ i : Fin (Nat.ceil (2 * q / π)), z = levelPhase i q := by
  have hq := hz.1.trans hz.2
  let u := z + arcsin (z / q)
  have hu : 0 < u := add_pos hz.1 (arcsin_pos.mpr (div_pos hz.1 hq))
  constructor
  · intro h
    have h₂ : sin (2 * u) = 0 := by rcases h with h | h <;> simp [sin_two_mul, u, h]
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h₂
    have hnpos : 0 < (n : ℝ) :=
      pos_of_mul_pos_left (by linarith only [hn, hu] : 0 < (n : ℝ) * π) pi_pos.le
    have hn₀ : 0 ≤ n := by exact_mod_cast hnpos.le
    lift n to ℕ using hn₀
    norm_cast at hnpos
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    push_cast at hn
    have eqn : z + arcsin (z / q) = ((i : ℝ) + 1) * π / 2 := by dsimp [u] at hn; linarith
    have eqr := (phase_strictMono hq).injective (eqn.trans (levelPhase_spec i hq).2.symm)
    exact ⟨⟨i, (levelPhase_lt_depth_iff i hq).mp (eqr ▸ hz.2)⟩, eqr⟩
  · rintro ⟨i, rfl⟩
    have h := (levelPhase_spec i hq).2
    rw [h]
    have hs := sin_nat_mul_pi (i.val + 1)
    push_cast at hs
    rw [show ((i : ℝ) + 1) * π = 2 * (((i : ℝ) + 1) * π / 2) by ring, sin_two_mul] at hs
    rcases mul_eq_zero.mp hs with hs | hs
    · exact Or.inr ((mul_eq_zero.mp hs).resolve_left (by norm_num))
    · exact Or.inl hs

/-- For `q > 0`, put `z = levelPhase i q` and `u = z + arcsin (z / q)`. For even `i`,
`cos u = 0`; for odd `i`, `sin u = 0`. These identities hold for every index, but express
even or odd bound-state matching only in the physical interval `0 < z < q`.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; the half-period indexing is derived here. -/
public theorem levelPhase_parity (i : ℕ) {q : ℝ} (hq : 0 < q) :
    let u := levelPhase i q + arcsin (levelPhase i q / q)
    (i % 2 = 0 → cos u = 0) ∧ (i % 2 = 1 → sin u = 0) := by
  dsimp only
  rw [(levelPhase_spec i hq).2]
  constructor
  · intro hi
    have he : i = 2 * (i / 2) := by omega
    have he' : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) := by exact_mod_cast he
    rw [show ((i : ℝ) + 1) * π / 2 = π / 2 + ((i / 2 : ℕ) : ℝ) * π by
      linarith [congrArg (· * π) he'],
      cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
  · intro hi
    have ho : i + 1 = 2 * (i / 2 + 1) := by omega
    have ho' : (i : ℝ) + 1 = 2 * ((i / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast ho
    rw [show ((i : ℝ) + 1) * π / 2 = ((i / 2 + 1 : ℕ) : ℝ) * π by
      linarith [congrArg (· * π) ho'],
      sin_nat_mul_pi]

/-- At a fixed positive depth phase, the level phases strictly increase with the index.

Sources: D. Tong, *Lectures on Quantum Mechanics*, §2.3.1, Eqs. (2.32)–(2.38),
https://davidtong.org/teaching/quantum-mechanics/; monotonicity follows from the phase equation. -/
public theorem strictMono_levelPhase {q : ℝ} (hq : 0 < q) :
    StrictMono (fun i => levelPhase i q) := by
  intro i j hij
  apply (phase_strictMono hq).lt_iff_lt.mp
  change levelPhase i q + _ < levelPhase j q + _
  rw [(levelPhase_spec i hq).2, (levelPhase_spec j hq).2]
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) pi_pos) (by norm_num)

end FiniteSquareWell
