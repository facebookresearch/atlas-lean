/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.RunWeights
public import MathlibExt.NumberTheory.BoundedTernary.ForbiddenRun
import MathlibExt.NumberTheory.BoundedTernary.TailCover
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Finite covers for cylinders avoiding a run

Keep a record of the consecutive ones since crossing the width threshold.
At each subdivision the loss in the sum of the weights pays both for the grid
at the tail and for an extra center in every child retained. The depth bound
only serves to terminate the recursion.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.Cylinder

open Real Finset

variable {R ρ σ : ℝ} {M : Cylinder} {j : ℕ}

private def History (M : Cylinder) (R : ℝ) (j : ℕ) : Prop :=
  j = 0 ∨ ∃ N : Cylinder, N.width * R ≤ 1 ∧ M = N.ones j

private lemma History.step (h : History M R j) (hj : j < 11) (k : ℕ) :
    History (M.child k) R (M.advance R j k) ∧ M.advance R j k ≤ 11 := by
  unfold advance
  split
  · rename_i hk
    obtain ⟨rfl, hw⟩ := hk
    refine ⟨Or.inr ?_, hj⟩
    rcases h with rfl | ⟨N, hn, rfl⟩
    · exact ⟨M, hw, rfl⟩
    · exact ⟨N, hn, rfl⟩
  · exact ⟨Or.inl rfl, by decide⟩

private noncomputable def cost (M : Cylinder) (R ρ σ : ℝ) (j : ℕ) :=
  1 + 100 * M.weight R j * (M.width / ρ) ^ σ

private def Contracts (σ : ℝ) : Prop :=
  ∀ (M : Cylinder) (R : ℝ) (j m : ℕ), 0 ≤ R → j ≤ 11 → 0 < m →
    (∑ k ∈ range m, (M.child k).weight R (M.advance R j k) * M.ratio k ^ σ) + 1/4 ≤
      M.weight R j

private lemma cost_sum (hc : Contracts σ) (hs : 1 / 2 < σ) (hr : 0 ≤ R) (hρ : 0 < ρ)
    (hj : j ≤ 11) (hl : ρ < M.width) {m : ℕ}
    (hm : 0 < m) (hu : (m : ℝ) ≤ 2 * √(M.width / ρ)) :
    (∑ k ∈ range m, (M.child k).cost R ρ σ (M.advance R j k)) + (8 * (m : ℝ) + 1) ≤
      M.cost R ρ σ j := by
  have h₁ : 1 ≤ M.width / ρ := (one_le_div hρ).mpr hl.le
  have h₂ : (m : ℝ) ≤ 2 * (M.width / ρ) ^ σ := by
    rw [sqrt_eq_rpow] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h₁ hs.le)
      (by norm_num))
  have he (k : ℕ) : (M.child k).cost R ρ σ (M.advance R j k) =
      1 + 100 * ((M.child k).weight R (M.advance R j k) * M.ratio k ^ σ) *
        (M.width / ρ) ^ σ := by
    have h : M.ratio k * (M.width / ρ) = (M.child k).width / ρ := by
      unfold ratio
      have := M.width_pos
      field_simp
    unfold cost
    rw [← h, mul_rpow (show 0 ≤ M.ratio k from (div_pos (M.child k).width_pos M.width_pos).le)
      (div_pos M.width_pos hρ).le]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← sum_mul, ← mul_sum]
  have hp : 0 ≤ (M.width / ρ) ^ σ := rpow_nonneg (div_pos M.width_pos hρ).le _
  unfold cost
  linarith [mul_le_mul_of_nonneg_right (hc M R j m hr hj hm) hp]

variable {X : ℝ → Prop}

private lemma cover_aux (hc : Contracts σ) (hs : 1 / 2 < σ) (hr : 0 ≤ R) (hρ : 0 < ρ)
    (hi : ∀ x, X x → Irrational x)
    (ha : ∀ N : Cylinder, N.width * R ≤ 1 → ∀ x, X x → ¬ (N.ones 11).Contains x)
    (d : ℕ) (hd : M.width * (1/2) ^ d ≤ ρ) (hj : j ≤ 11) (hh : M.History R j) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ M.cost R ρ σ j ∧
      ∀ x, X x → M.Contains x → ∃ y ∈ S, |x - y| ≤ ρ := by
  induction d generalizing M j
  all_goals
    have h₀ : 1 ≤ M.cost R ρ σ j := by
      have := M.weight_nonneg R j hr hj
      have := M.width_pos
      unfold cost
      exact le_add_of_nonneg_right (by positivity)
    by_cases hl : M.width ≤ ρ
    · exact ⟨{M.center}, by simpa using h₀,
        fun x _ h => ⟨M.center, mem_singleton_self _, (M.dist_center h).trans hl⟩⟩
  · exact (hl (by simpa using hd)).elim
  · rename_i d ih
    by_cases hj' : j = 11
    · subst j
      obtain ⟨N, hn, rfl⟩ := hh.resolve_left (by decide)
      exact ⟨∅, by simpa using (zero_le_one.trans h₀),
        fun x hx h => (ha N hn x hx h).elim⟩
    have h₁ : 1 ≤ √(M.width / ρ) := one_le_sqrt.mpr ((one_le_div hρ).mpr (le_of_not_ge hl))
    let m := ⌈√(M.width / ρ)⌉₊
    have h₂ : √(M.width / ρ) ≤ m := Nat.le_ceil _
    have hm : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
    have hu : (m : ℝ) ≤ 2 * √(M.width / ρ) :=
      (Nat.ceil_lt_add_one (sqrt_nonneg _)).le.trans (by linarith)
    obtain ⟨T, ht, ht'⟩ := M.tail_cover hρ hm (sqrt_le_iff.mp h₂).2
    have hchild (k : ℕ) : (M.child k).width * (1/2) ^ d ≤ ρ := by
      refine (mul_le_mul_of_nonneg_right (M.half_width k) (by positivity :
        0 ≤ (1/2 : ℝ) ^ d)).trans ?_
      rw [pow_succ] at hd
      linarith
    choose S hS hS' using fun k => ih (hchild k) (hh.step (by omega) k).2 (hh.step (by omega) k).1
    refine ⟨(range m).biUnion S ∪ T, ?_, fun x hx h => ?_⟩
    · have hcard := (card_union_le ((range m).biUnion S) T).trans
        (Nat.add_le_add card_biUnion_le ht)
      refine (Nat.cast_le (α := ℝ)).mpr hcard |>.trans ?_
      push_cast
      exact (add_le_add_left (sum_le_sum fun k _ => hS k) _).trans
        (cost_sum hc hs hr hρ hj (lt_of_not_ge hl) hm hu)
    · obtain ⟨k, hk⟩ := M.exists_child h (hi _ hx)
      rcases lt_or_ge k m with hkm | hkm
      · obtain ⟨y, hy, he⟩ := hS' k x hx hk
        exact ⟨y, mem_union_left _ (mem_biUnion.mpr ⟨k, mem_range.mpr hkm, hy⟩), he⟩
      · obtain ⟨y, hy, he⟩ := ht' k hkm x hk
        exact ⟨y, mem_union_right _ hy, he⟩

private lemma start_cost (a : ℤ) {W : ℝ} (hw : 1 ≤ W) (hr : 1 ≤ R) (hs : 1 / 2 < σ) :
    (start a).cost R (1 / W) σ 0 ≤ 4000000000 * R * W ^ σ := by
  have hp := one_le_rpow hw (show 0 ≤ σ by linarith)
  simp only [cost, weight, start, width, Int.cast_one, Int.cast_zero, one_mul, add_zero,
    div_one, one_div, inv_inv, pow_zero]
  nlinarith [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ W ^ σ)]

/-- Some fixed `1 / 2 < σ < 1` has the following property. For any positive irrational
square root `t` of `n` with no odd split of `n`, and any `R, W ≥ 1`, all roots at
`t` from moduli in the band at `R` lie within `1/W` of a set of at most
`30000000000 R² W^σ` real numbers. -/
public theorem exists_cover_exponent :
    ∃ σ : ℝ, 1 / 2 < σ ∧ σ < 1 ∧ ∀ {n : ℕ} {t R W : ℝ},
      t ^ 2 = n → 0 < t → Irrational t → ¬ OddSplit n → 1 ≤ R → 1 ≤ W →
      ∃ S : Finset ℝ, (S.card : ℝ) ≤ 30000000000 * R ^ 2 * W ^ σ ∧
        ∀ p : RootDatum n, p.InBand t R → ∃ y ∈ S, |p.root t - y| ≤ 1 / W := by
  obtain ⟨σ, hs, hu, hc⟩ := exists_weight_exponent
  refine ⟨σ, hs, hu, ?_⟩
  intro n t R W ht ht' hi hn hr hw
  let X (x : ℝ) := ∃ p : RootDatum n, p.InBand t R ∧ p.root t = x
  have hX (x) (h : X x) : Irrational x := by
    obtain ⟨p, _, rfl⟩ := h
    exact p.irrational_root hi
  have ha (M : Cylinder) (hm : M.width * R ≤ 1) (x) (hx : X x) : ¬(M.ones 11).Contains x := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact fun h => hn (oddSplit_of_eleven p M ht ht' hr hp hm h)
  have hρ : 0 < 1 / W := by positivity
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hρ (by norm_num : (1/2 : ℝ) < 1)
  have hd' (a) : (start a).width * (1/2) ^ d ≤ 1 / W := by simpa [width, start] using hd.le
  choose S hS he using fun a => cover_aux hc hs (by linarith : 0 ≤ R) hρ hX ha d (hd' a)
    (Nat.zero_le 11) (Or.inl rfl)
  let m := ⌈2 * R⌉₊
  let I := Icc (-(m : ℤ)) m
  refine ⟨I.biUnion S, ?_, fun p hp => ?_⟩
  · have hm : (I.card : ℝ) ≤ 7 * R := by
      have h : I.card = 2 * m + 1 := by rw [Int.card_Icc]; omega
      rw [h]
      push_cast
      unfold m
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * R)]
    refine ((Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := I) (t := S))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun a _ => (hS a).trans (start_cost a hw hr hs)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ R * W ^ σ),
      show 0 ≤ R ^ 2 * W ^ σ by positivity]
  · have hx : X (p.root t) := ⟨p, hp, rfl⟩
    have hm : ⌊p.root t⌋ ∈ I :=
      floor_mem_box ((hp.root_bounds ht'.le hr).1.trans (Nat.le_ceil _))
    obtain ⟨y, hy, hy'⟩ := he _ _ hx (contains_start (hX _ hx))
    exact ⟨y, mem_biUnion.mpr ⟨_, hm, hy⟩, hy'⟩

end MathlibExt.NumberTheory.BoundedTernary.Cylinder
