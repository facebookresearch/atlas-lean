/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Crossings
public import MathlibExt.Geometry.MotionIncidences.ScaleBound
import MathlibExt.Geometry.MotionIncidences.Subdivision
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A power bound for affine crossings outside the exceptional families

Fix an exponent `p > 1/2`. Sum the linear cell estimates at the scale
chosen for `p`. The occupancy bound leaves one quarter of the original
crossing count and one quarter of the target bound. The error terms
are controlled by the cutoff of the parent family.
-/

namespace MathlibExt.Geometry.MotionIncidences

private theorem cutoff_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 / 2 < p) :
    (cutoff n : ℝ) ≤ 8 * (n : ℝ) ^ p := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ := Real.nat_sqrt_le_real_sqrt (a := n)
  have h₂ := Real.rpow_le_rpow_of_exponent_le h hp.le
  rw [← Real.sqrt_eq_rpow] at h₂
  have h₃ : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr h
  unfold cutoff
  push_cast
  linarith

private theorem combine {q N k e M p : ℝ} (hq : 8 ≤ q) (hN : 0 < N)
    (hk : k ≤ 8 * N ^ p) (he : e ≤ 45 * q * N * k + M)
    (hm : 40 * q * N * M ≤ 10 * q * N *
      (e + 1360 * q * N * N ^ p + 160 * q * N * k)) :
    e ≤ 1360 * q * N * N ^ p := by
  have h : 4 * M ≤ e + 1360 * q * N * N ^ p + 160 * q * N * k := by
    have : 0 < q := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < 10 * q * N by positivity)
    linarith only [hm]
  have h' := mul_le_mul_of_nonneg_left hk (mul_nonneg (by linarith : 0 ≤ q) hN.le)
  linarith only [h, h', he]

private theorem step {p : ℝ} (hp : 1 / 2 < p) {r : ℕ}
    (hq : 8 ≤ (2 : ℝ) ^ r)
    (hs : 40 * (2 : ℝ) ^ r * (40 : ℝ) ^ p ≤ (((2 : ℝ) ^ r) ^ 2) ^ p)
    (S : Finset Line) (hS : 0 < S.card)
    (ih : ∀ T : Finset Line, T.card < S.card →
      ((edges T).card : ℝ) ≤ 1360 * (2 : ℝ) ^ r * T.card * (T.card : ℝ) ^ p) :
    ((edges S).card : ℝ) ≤ 1360 * (2 : ℝ) ^ r * S.card * (S.card : ℝ) ^ p := by
  obtain ⟨B, T, m, ht, he, hc⟩ := subdivision S r
  let q := (2 : ℝ) ^ r
  let N := (S.card : ℝ)
  let e := ((edges S).card : ℝ)
  let k := (cutoff S.card : ℝ)
  let D := e + 1360 * q * N * N ^ p + 160 * q * N * k
  have hn : 0 < N := by unfold N; exact_mod_cast hS
  have hcell (s) (h : s ∈ B) : 40 * q * N * m s ≤ (T s).card * D := by
    refine cell_estimate hp hq hs (Nat.cast_nonneg _) hn (by unfold q; positivity)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_
    · unfold q e
      exact_mod_cast (hc s h).1
    · intro hl
      have hm : (m s : ℝ) ≤ ((edges (T s)).card : ℝ) + 4 * (T s).card * k := by
        unfold k
        exact_mod_cast (hc s h).2
      exact hm.trans (add_le_add_left (ih (T s) (by unfold N at hl; exact_mod_cast hl)) _)
  refine combine hq hn (cutoff_le hS hp) (M := ∑ s ∈ B, (m s : ℝ)) ?_ ?_
  · exact_mod_cast he
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast ht
    · unfold D e q k N
      positivity

/-- For every real `p > 1/2` there is a positive constant `C` such that
each finite family of `N` projective lines has at most `C N N^p` ordered
affine crossings satisfying both the point and surface cutoffs. -/
public theorem crossing_bound {p : ℝ} (hp : 1 / 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Line,
      ((edges S).card : ℝ) ≤ C * S.card * (S.card : ℝ) ^ p := by
  obtain ⟨r, hq, hs⟩ := choose_scale hp
  refine ⟨1360 * (2 : ℝ) ^ r, by positivity, ?_⟩
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    subst n
    by_cases he : S = ∅
    · simp [he, edges, pairs]
    apply step hp hq hs S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    exact fun T ht => ih T.card ht T rfl

end MathlibExt.Geometry.MotionIncidences
