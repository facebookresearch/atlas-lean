/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting centers of large energy

On a sufficiently short time segment the off-diagonal contribution can be absorbed.
Partition the full interval into such segments. If the set of centers is nonempty, the
one-point estimate controls the cost of the last, possibly incomplete, segment.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real

private lemma absorb {C L R G T : ℝ} (hC : 0 < C) (hL : 0 < L) (hR : 0 ≤ R) (hG : 0 < G)
    (hT : 0 < T) (hg : 4 * C * L ^ 2 ≤ G)
    (h : (R * L) ^ 2 ≤ C * (T / G ^ 2) * L ^ 3 * R *
      (L / G + R * ((G * L + √(G * (G ^ 3 / (4 * C * L) ^ 2))) / T))) :
    R * G ^ 3 ≤ 2 * C * T * L ^ 2 := by
  rcases hR.eq_or_lt with hR | hR
  · rw [← hR, zero_mul]; positivity
  have he : √(G * (G ^ 3 / (4 * C * L) ^ 2)) = G ^ 2 / (4 * C * L) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    ring
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ G ^ 3 / (R * L ^ 2))
  have h₁ : (R * L) ^ 2 * (G ^ 3 / (R * L ^ 2)) = R * G ^ 3 := by field_simp
  have h₂ : C * (T / G ^ 2) * L ^ 3 * R * (L / G + R *
      ((G * L + G ^ 2 / (4 * C * L)) / T)) * (G ^ 3 / (R * L ^ 2)) =
      C * T * L ^ 2 + C * R * G ^ 2 * L ^ 2 + R * G ^ 3 / 4 := by
    field_simp
    ring
  rw [h₁, h₂] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ R * G ^ 2)]

/-- **Counting by short intervals.** Suppose `T,D > 0` and the values of `f` on the finite
index set `S` lie in `[T/2,3T]`. If each subset of `S` on which the values have diameter
at most `D` has cardinality at most `B ≥ 0`, then `#S ≤ (3 T / D + 1) B`. -/
public lemma partition {T D B : ℝ} (hT : 0 < T) (hD : 0 < D) (hB : 0 ≤ B)
    {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ i ∈ S, f i ∈ Set.Icc (T / 2) (3 * T))
    (hc : ∀ s : Finset ℕ, s ⊆ S → (∀ i ∈ s, ∀ j ∈ s, |f j - f i| ≤ D) → (s.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (3 * T / D + 1) * B := by
  let k := fun i ↦ ⌊f i / D⌋₊
  let N := ⌊3 * T / D⌋₊
  have hk : Set.MapsTo k ↑S ↑(range (N + 1)) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hf i hi).2 hD.le)))
  have hlow (i) (hi : i ∈ S) : (k i : ℝ) * D ≤ f i := by
    have h0 : 0 < f i := by linarith [(hf i hi).1]
    exact (le_div_iff₀ hD).mp (Nat.floor_le (by positivity))
  have hu (i) : f i < ((k i : ℝ) + 1) * D :=
    (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  rw [card_eq_sum_card_fiberwise hk, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro m _
    refine hc _ (filter_subset _ _) ?_
    intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    have e := hi'.trans hj'.symm
    have h₁ := hlow i hi
    have h₂ := hu i
    rw [e] at h₁ h₂
    rw [abs_le]
    constructor <;> linarith [hlow j hj, hu j]
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (by positivity)) _) hB

/-- **Large packet counts.** For some fixed positive threshold factor `A`, minimum-scale
factor `B ≥ 4`, and constant `C > 0`, let `T ≥ 1`, `L = 1 + log (512 T)` and
`B L² ≤ G ≤ T`. If grid indices `i` in `S` are at most `⌊64 T⌋`, the heights `y + iG` lie
in `[T/2, 3T]`, and the corresponding packet energies all exceed `A L`, then
`#S · G⁶ ≤ C T² L⁴`. -/
public theorem large_count :
    ∃ A B C : ℝ, 0 < A ∧ 4 ≤ B ∧ 0 < C ∧ ∀ (T G y : ℝ) (S : Finset ℕ),
      1 ≤ T → B * logScale T ^ 2 ≤ G → G ≤ T → (∀ i ∈ S, i ≤ ⌊64 * T⌋₊) →
      (∀ i ∈ S, height y G i ∈ Set.Icc (T / 2) (3 * T)) →
      (∀ i ∈ S, A * logScale T < energy T G (height y G i)) →
      S.card * G ^ 6 ≤ C * T ^ 2 * logScale T ^ 4 := by
  obtain ⟨A, C, hA, hC, he⟩ := large_energy
  refine ⟨A, 4 * (C + 1), 2 * C * (48 * C ^ 2 + 2 * C), hA, by linarith, by positivity, ?_⟩
  intro T G y S hT hg hG hi ht hb
  have ht0 := zero_lt_one.trans_le hT
  let L := logScale T
  have hl : 1 ≤ L := one_le_logScale hT
  have hl0 := zero_lt_one.trans_le hl
  change 4 * (C + 1) * L ^ 2 ≤ G at hg
  have h4 : 4 ≤ G := by nlinarith [one_le_pow₀ hl (n := 2), mul_pos hC (sq_pos_of_pos hl0)]
  have hg0 : 0 < G := by linarith
  let D := G ^ 3 / (4 * C * L) ^ 2
  have hd : 0 < D := by unfold D; positivity
  have local_bound (s : Finset ℕ) (hs : s ⊆ S)
      (h : ∀ i ∈ s, ∀ j ∈ s, |height y G j - height y G i| ≤ D) :
      s.card * G ^ 3 ≤ 2 * C * T * L ^ 2 := by
    refine absorb hC hl0 (Nat.cast_nonneg _) hg0 ht0 (by nlinarith) ?_
    exact he T G D y s hT h4 hG hd.le (fun i h ↦ hi i (hs h))
      (fun i h ↦ ht i (hs h)) h (fun i h ↦ hb i (hs h))
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, his⟩
  · simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  have h1 : G ^ 3 ≤ 2 * C * T * L ^ 2 := by
    have h := local_bound {i} (singleton_subset_iff.mpr his) (by simp [hd.le])
    simpa using h
  have h2 := partition ht0 hd (by positivity : 0 ≤ 2 * C * T * L ^ 2 / G ^ 3)
    (height y G) ht (fun s hs h ↦ (le_div_iff₀ (by positivity)).mpr (local_bound s hs h))
  calc
    _ ≤ (3 * T / D + 1) * (2 * C * T * L ^ 2 / G ^ 3) * G ^ 6 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (48 * C ^ 2 * T * L ^ 2 + G ^ 3) * (2 * C * T * L ^ 2) := by
      unfold D
      field_simp
      ring
    _ ≤ (48 * C ^ 2 * T * L ^ 2 + 2 * C * T * L ^ 2) * (2 * C * T * L ^ 2) := by gcongr
    _ = _ := by unfold L; ring

end MetaMathlibExt.ZetaTwelfthMoment
