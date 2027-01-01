/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutoffs on word balls

For a finite inverse-closed set `S` containing the identity and width `r > 0`, the tent changes
by at most `1 / r` along each step in `S`. If `T ⊆ S` and `|S ^ n| ≤ K * (n + 1)^2` for every
natural `n`, then for every natural `m` there is a function supported on `S ^ (2^m - 1)` with
value `m` at the identity and energy along `T` at most `9 * m * K * |T|` on each finite domain.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {S T : Finset G} {r : ℕ}

/-- For `r > 0`, the average of the indicators of `S ^ (r + i)` over `0 ≤ i < r`. For `r = 0`,
the function is zero. -/
def tent (S : Finset G) (r : ℕ) (x : G) : ℝ :=
  (∑ i ∈ range r, if x ∈ S ^ (r + i) then (1:ℝ) else 0) / r

private theorem tent_inside (hs : Steps S) (hr : 0 < r) {x : G} (hx : x ∈ S ^ r) :
    tent S r x = 1 := by
  have he (i : ℕ) : x ∈ S ^ (r+i) := pow_subset_pow_right hs.one (by omega) hx
  simp [tent, he, (by positivity : (r:ℝ) ≠ 0)]

private theorem tent_outside (hs : Steps S) {x : G} (hx : x ∉ S ^ (2 * r - 1)) :
    tent S r x = 0 := by
  rw [tent, sum_eq_zero, zero_div]
  intro i hi
  rw [mem_range] at hi
  exact ite_eq_right fun he ↦ hx (pow_subset_pow_right hs.one (by omega) he)

private lemma tent_step (hr : 0 < r) (x : G) {s : G} (ha : s ∈ S) :
    tent S r x - tent S r (x * s) ≤ 1 / (r:ℝ) := by
  let g := fun i : ℕ ↦ if x * s ∈ S ^ (r+i) then (1:ℝ) else 0
  rw [tent, tent, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := sum_le_sum (s := range r) (f := fun i ↦ if x ∈ S ^ (r+i) then (1:ℝ) else 0)
    (g := fun i ↦ g (i+1)) (by
      intro i _
      dsimp [g]
      rw [← add_assoc, pow_succ]
      split
      · rename_i hx
        rw [ite_eq_left (mul_mem_mul hx ha)]
      · split <;> norm_num)
  have he := sum_range_succ' g r
  rw [sum_range_succ] at he
  have h0 : 0 ≤ g 0 := by unfold g; split <;> norm_num
  have h1 : g r ≤ 1 := by unfold g; split <;> norm_num
  change _ - (∑ i ∈ range r, g i) ≤ 1
  linarith

private theorem tent_slope (hs : Steps S) (hr : 0 < r) (x : G) {s : G} (ha : s ∈ S) :
    |tent S r x - tent S r (x * s)| ≤ 1 / (r:ℝ) := by
  exact abs_sub_le_iff.mpr ⟨tent_step hr x ha, by simpa using tent_step hr (x * s) (hs.inv ha)⟩

private lemma edge_inside (hs : Steps S) (hr : 0 < r) {x s : G} (ha : s ∈ S)
    (hx : x ∈ S ^ (r - 1) ∨ x * s ∈ S ^ (r - 1)) : x ∈ S ^ r ∧ x * s ∈ S ^ r := by
  have h (y b : G) (hy : y ∈ S ^ (r-1)) (hb : b ∈ S) : y*b ∈ S ^ r := by
    convert mul_mem_mul hy hb using 2
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have sub := pow_subset_pow_right hs.one (Nat.sub_le r 1)
  rcases hx with hx|hx
  · exact ⟨sub hx, h x s hx ha⟩
  · exact ⟨by simpa using h (x * s) s⁻¹ hx (hs.inv ha), sub hx⟩

private theorem tent_energy (hs : Steps S) (ht : T ⊆ S) (hr : 0 < r)
    {K : ℕ} (hk : #(S ^ (2 * r)) ≤ K * (2 * r + 1) ^ 2) (B : Finset G) :
    energy T B (tent S r) ≤ (9:ℝ) * K * T.card := by
  let C := S ^ (2 * r)
  have hv (x : G) (hx : x ∉ C) (s : G) (hs' : s ∈ T) : tent S r x = tent S r (x * s) := by
    have hn : ¬(x ∈ S ^ (2 * r-1) ∨ x * s ∈ S ^ (2 * r-1)) :=
      fun he ↦ hx (edge_inside hs (by omega : 0 < 2 * r) (ht hs') he).1
    rw [tent_outside hs (not_or.mp hn).1, tent_outside hs (not_or.mp hn).2]
  have hle : energy T B (tent S r) ≤ energy T C (tent S r) := by
    refine (energy_mono T (subset_union_left (s₂ := C)) (tent S r)).trans_eq ?_
    symm
    apply sum_subset subset_union_right
    intro x _ hx
    exact sum_eq_zero fun s ha ↦ by rw [hv x hx s ha]; simp
  refine hle.trans ?_
  have hb (x : G) : (∑ s ∈ T, (tent S r x - tent S r (x * s))^2) ≤
      (T.card:ℝ) * (1/(r:ℝ))^2 := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro s ha
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (tent_slope hs hr x (ht ha)) _
  refine (sum_le_card_nsmul _ _ _ fun i _ ↦ hb i).trans ?_
  rw [nsmul_eq_mul]
  have hn : (C.card:ℝ) ≤ (K:ℝ) * (3*r:ℝ)^2 := by
    exact_mod_cast hk.trans (Nat.mul_le_mul_left K
      (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 3 * r) 2))
  calc
    _ ≤ (K:ℝ) * (3*r:ℝ)^2 * ((T.card:ℝ) * (1/(r:ℝ))^2) := by gcongr
    _ = _ := by field_simp; ring

/-- Let the finite set `S` contain the identity and be inverse-closed, and let `T ⊆ S`. Suppose
`|S ^ n| ≤ K * (n + 1)^2` for every natural `n`, with `K` a natural number. For each natural `m`
there is a real function `f` supported on `S ^ (2^m - 1)` with `f 1 = m` and
`energy T B f ≤ m * 9 * K * |T|` for every finite set `B`. -/
theorem nested_tents (hs : Steps S) (ht : T ⊆ S) {K : ℕ}
    (hk : ∀ n : ℕ, #(S ^ n) ≤ K * (n + 1) ^ 2) (m : ℕ) :
    ∃ f : G → ℝ, f 1 = m ∧ (∀ x ∉ S ^ (2 ^ m - 1), f x = 0) ∧
      ∀ B, energy T B f ≤ (m:ℝ) * (9 * K * T.card) := by
  induction m with
  | zero => exact ⟨0,by simp,by simp,by simp [energy]⟩
  | succ m ih =>
    obtain ⟨f,hf,ho,hb⟩ := ih
    let r := 2^m
    have hr : 0 < r := by unfold r; positivity
    have he : 2^(m+1) = 2 * r := pow_succ' 2 m
    refine ⟨f + tent S r, ?_, ?_, ?_⟩
    · rw [Pi.add_apply, hf, tent_inside hs hr (hs.pow _).one, Nat.cast_succ]
    · rw [he]
      intro x hx
      rw [Pi.add_apply, tent_outside hs hx, ho x (fun h ↦ hx
        (pow_subset_pow_right hs.one (by change r-1 ≤ 2 * r-1; omega) h)), add_zero]
    · intro B
      have hed (x : G) (s : G) (ha : s ∈ T) :
          ((f + tent S r) x - (f + tent S r) (x * s))^2 =
          (f x - f (x * s))^2 + (tent S r x - tent S r (x * s))^2 := by
        simp only [Pi.add_apply]
        by_cases hx : x ∈ S ^ (r-1) ∨ x * s ∈ S ^ (r-1)
        · obtain ⟨u,v⟩ := edge_inside hs hr (ht ha) hx
          rw [tent_inside hs hr u, tent_inside hs hr v]; ring
        · rw [ho x (not_or.mp hx).1, ho (x * s) (not_or.mp hx).2]; ring
      have heq : energy T B (f + tent S r) = energy T B f + energy T B (tent S r) := by
        unfold energy
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [← sum_add_distrib]
        exact sum_congr rfl (hed x)
      rw [heq, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (hb B) (tent_energy hs ht hr (hk _) _)

end

end MathlibExt.GraphTheory.CayleyReturn
