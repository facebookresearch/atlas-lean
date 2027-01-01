/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphHalfBudgets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Joint half-exposure estimate for the graph walk

The endpoint, all balances, all collision counts, and the cumulative oversized jumps concern the
same deletion. Only first-stage data about the graph occur in the hypotheses.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem bounded_mult {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Finset (Fin n)} (hx : x.card ≤ k) (v : Fin n) : |multiDegree G x v| ≤ (k : ℝ) := by
  rw [multiDegree, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (card_filter_le ..).trans hx

open Classical in
/-- Given the first-stage petal profile, separate candidates on `R`, `s ≤ √m`, and enough
sample size for the offset cost (`8u √m ≤ v m`), at least one third of half samples of the
`2m` reservoir `R` have all five actual induced-walk controls in `InnerFrame.HalfGood`. -/
public theorem graph_half_good_count {n k m d e : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {δ g μ w : ℝ} (c : InnerConstants k δ g) (hk : 0 < k) (hm : 0 < m)
    (hR : F.R.card = 2 * m) (hp : WalkProfile F G k d e μ w (Real.sqrt m) c.u c.A)
    (hs : (F.s : ℝ) ≤ Real.sqrt m) (hlarge : 8 * c.u * Real.sqrt m ≤ c.v * m)
    (hsep : (F.Y : Set (Finset (Fin n))).Pairwise
      (fun x y => δ * m ≤ (disagreements G F.R x y).card)) :
    (F.R.powersetCard m).card ≤ 3 * ((F.R.powersetCard m).filter (F.HalfGood G c m μ)).card := by
  let z := Real.sqrt m
  let I := range (F.s+1)
  let J := range F.s
  let a i := switchOffset G F.W F.U (F.C i) (F.path.enter i) (F.path.leave i)
  let w' i v := -(petalWeight G (F.path.enter i) (F.path.leave i) v : ℝ)
  obtain ⟨hu,hA,hQ,hh,hH,hv,hB,hB',_⟩ := c.positive
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hrow (i : ℕ) (hi : i ∈ J) : 4*c.u*z ≤ a i + (∑ v ∈ F.R, w' i v)/2 :=
    (hp.step_mean (mem_range.mp hi)).1
  have hspan : 4*c.u*F.s*z ≤ (∑ i ∈ J, a i) + (∑ v ∈ F.R, ∑ i ∈ J, w' i v)/2 := by
    have h := sum_le_sum hrow
    simp only [J, sum_const, card_range, nsmul_eq_mul, sum_add_distrib, div_eq_mul_inv,
      ← sum_mul] at h ⊢
    rw [sum_comm (t := F.R)] at h
    linarith only [h]
  have hsize (x : Finset (Fin n)) (hx : x ∈ F.Y) := (hp.petal x (mem_union_right _ hx)).1
  have hweight (i : ℕ) (hi : i ∈ J) (v : Fin n) : |w' i v| ≤ (k : ℝ) := by
    obtain ⟨hx,hy,_⟩ := F.path.step i (mem_range.mp hi)
    have h₁ := abs_le.mp (bounded_mult G (hp.petal _ (mem_union_left _ (mem_union_left _ hx))).1 v)
    have h₂ := abs_le.mp (bounded_mult G (hp.petal _ (mem_union_left _ (mem_union_right _ hy))).1 v)
    simp only [w',petalWeight,abs_neg,Int.cast_sub,Int.cast_natCast,abs_le]
    dsimp only [multiDegree] at h₁ h₂
    have h₃ := Nat.cast_nonneg (α := ℝ) ((F.path.enter i).filter (G.Adj v)).card
    have h₄ := Nat.cast_nonneg (α := ℝ) ((F.path.leave i).filter (G.Adj v)).card
    constructor <;> linarith only [h₁.2,h₂.2,h₃,h₄]
  obtain ⟨hbal,hcan⟩ := graph_balance_budgets hp hs
  have h := half_joint_controls G F.R I J F.Y hm hR hk hsize hh (mul_pos hB (Nat.cast_pos.mpr hm))
    (mul_pos hB' hz) hv hH hQ hu (fun v => ∑ i ∈ J, w' i v) _ _ hspan
    (fun i => multiDegree G (F.V i)) (fun _ => -(F.s * μ))
    (fun i hi v _ => by
      have hb := bounded_mult G (F.state_card_le (Nat.le_of_lt_succ (mem_range.mp hi))
        (fun x hx => (hp.petal x hx).1)) v
      simpa only [Nat.cast_mul] using hb)
    (fun i hi => hbal i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (fun i => petalOffset G F.W F.U (F.V i))
    (fun i hi _ hx _ hy hxy => graph_collision_budget hp hlarge hsep
      (Nat.le_of_lt_succ (mem_range.mp hi)) hx hy hxy)
    c.collision (multiDegree G) (fun _ => -μ) (fun x hx v _ => bounded_mult G (hsize x hx) v)
    hcan w' a (fun i hi v _ => hweight i hi v)
    (fun i hi => (hp.step_mean (mem_range.mp hi)).2) c.step
  apply h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro D hD
  obtain ⟨hDR,hsp,hb,hc,he,ht⟩ := mem_filter.mp hD
  have hDU := (mem_powersetCard.mp hDR).1.trans F.sample_sub
  have h₁ := graph_span_affine G F.W F.U D F.V F.C F.path.enter F.path.leave F.s hDU
    F.reservoir_disjoint (fun i hi => F.step_geometry hi)
  refine mem_filter.mpr ⟨hDR, ?_, ?_, hc, ?_, ?_⟩
  · exact hsp.trans_eq h₁.symm
  · simpa only [sum_multiDegree, neg_add_eq_sub] using hb
  · simpa only [sum_multiDegree, neg_add_eq_sub] using he
  · simp only [J, card_range] at ht
    apply le_trans _ ht
    apply le_of_eq (sum_congr rfl (fun i hi => ?_))
    rw [F.height_step G hDU (mem_range.mp hi)]

end MathlibExt.GraphTheory.RamseyInducedSizes
