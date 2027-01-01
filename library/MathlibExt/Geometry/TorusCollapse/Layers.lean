/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Separated
import MathlibExt.Geometry.TorusCollapse.EllipsoidPacking
import Mathlib.Tactic.Linarith

/-!
# Packing translates on several levels

Choose equally spaced heights and use the largest displacement
ball count among them. The selected translates at all levels lie
in one metric ball. Their heights guarantee separation between
levels, so the packing estimate bounds their total number.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

variable {m : ℕ} {r : ℝ}

private theorem spacing (hr : 0 < r) {i j : Fin m} (hne : i ≠ j) :
    r ≤ |i.val * r - j.val * r| := by
  have aux (a b : Fin m) (h : a < b) : r ≤ b.val * r - a.val * r := by
    have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Fin.lt_def.mp h
    linarith only [mul_le_mul_of_nonneg_right h' hr.le]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (aux i j h).trans (le_abs_self _)
  · exact (aux j i h).trans (le_abs_self _)

private theorem within {s t : ℝ} (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Icc 0 l)
    (hs' : s ≤ m * r) (ht' : t ≤ m * r) {k : D(n)} (hk : k ∈ A.ball s (2 * m * r)) :
    A.G.distance (A.σ s) (A.σ t + shift k) ≤ 4 * m * r := by
  apply (A.G.distance_triangle _ (A.σ s + shift k) _).trans
  rw [A.periodic.translate]
  have hst : |s - t| ≤ m * r := by
    rw [abs_le]
    constructor <;> linarith [hs.1, ht.1]
  have hd := A.mem_ball.mp hk
  unfold displacement at hd
  linarith only [hd, hst, A.travel hs ht, hs.1, hs']

/-- Suppose `m = 3 ^ a` levels fit with `0 < r`, `m * r ≤ l`, and
`4 * m * r ≤ 1 / (100 * m)`. If at every height in the interval each
residue has a representative of displacement at most `r`, then
`m ≤ 32 ^ n`. -/
public theorem layers {a : ℕ} (hm : m = 3 ^ a) (hr : 0 < r) (hl : m * r ≤ l)
    (hR : 4 * m * r ≤ 1 / (100 * m))
    (hu : ∀ t ∈ Set.Icc 0 l, ∀ v : Fin n → ZMod 3, ∃ k, reduce k = v ∧ A.displacement t k ≤ r) :
    m ≤ 32 ^ n := by
  classical
  have hm' : 0 < m := by rw [hm]; positivity
  let t := fun i : Fin m => (i.val : ℝ) * r
  have hb (i : Fin m) : t i ≤ m * r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hr.le
  have ht (i : Fin m) : t i ∈ Set.Icc 0 l := ⟨by unfold t; positivity, (hb i).trans hl⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => (A.ball (t i) r).card)
    ⟨⟨0, hm'⟩, Finset.mem_univ _⟩
  choose T hT hc hs using fun i : Fin m =>
    A.separated hr hm (hu _ (ht j)) (hj i (Finset.mem_univ _))
  let S := Finset.univ.sigma T
  let u := fun p : Σ _ : Fin m, D(n) => A.σ (t p.1) + shift p.2
  have hcard : m * m ^ n ≤ S.card := by
    rw [show S.card = ∑ i, (T i).card from Finset.card_sigma _ _]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  have hpack := SmoothMetric.packing A.bounds A.lower (A.σ (t j)) S u hm' hr rfl hR
    (fun p hp => A.within (ht j) (ht p.1) (hb j) (hb p.1)
      (hT p.1 (Finset.mem_sigma.mp hp).2))
  have hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ A.G.distance (u p) (u q) := by
    rintro ⟨i, k⟩ hi ⟨i', k'⟩ hi' hne
    by_cases h : i = i'
    · subst i'
      exact hs i k (Finset.mem_sigma.mp hi).2 k' (Finset.mem_sigma.mp hi').2
        (fun he => hne (by rw [he]))
    · apply le_trans _ (A.move _ _)
      simp only [u, A.invariant, A.level (ht _)]
      exact spacing hr h
  have h := hcard.trans (hpack hsep)
  rw [finrank_euclideanSpace, Fintype.card_fin, mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hm' _)

end MathlibExt.Geometry.TorusCollapse.Axis
