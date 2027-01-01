/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphHalfRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Yield of a favorable graph half sample

Separated base counts retain an explicit fraction of the original rows. When no switch is
made, the single good row itself supplies the required values.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The normalized yield per petal per square-root unit, accounting for losses in both
index separation and label-window packing, including the case of a single petal. -/
@[expose] public noncomputable def InnerConstants.yieldRate {k : ℕ} {δ g : ℝ}
    (c : InnerConstants k δ g) : ℝ :=
  min c.β (c.β * c.u ^ 2 / (2 * (c.Q + 1) * (2 * (2 * c.u + c.B₂) + c.u)))

/-- The normalized yield is positive. -/
public theorem inner_yield_pos {k : ℕ} {δ g : ℝ} (c : InnerConstants k δ g) : 0 < c.yieldRate := by
  obtain ⟨hu,_,hq,_,_,_,_,hb,hβ⟩ := c.positive
  exact lt_min hβ (by positivity)

private theorem budget {u h Q s z : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hQ : 0 < Q)
    (hh : 0 < h) (hs : 1 ≤ s) (hz : 0 < z) (ht : 4 * h * (Q + 1) ≤ u) :
    (u / (2 * (Q + 1)) * (s + 1)) * (Q * z + u * z) + 2 * h * (s + 1) * (Q * z + u * z) +
      u * s * z ≤ 4 * u * s * z := by
  have hsp : 0 ≤ s := by linarith
  have h₁ : u / (2*(Q+1)) * (s+1) ≤ u / (Q+1) * s := by
    field_simp
    linarith only [hs]
  have h₂ : 2*h*(s+1) ≤ 4*h*s := by nlinarith only [mul_le_mul_of_nonneg_left hs hh.le]
  have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg hsp hz.le)
  have hq : Q*z + u*z ≤ (Q+1)*z := by linarith only [mul_le_mul_of_nonneg_right hu1 hz.le]
  have ha := mul_le_mul h₁ hq (by positivity) (by positivity)
  have hb := mul_le_mul h₂ hq (by positivity) (by positivity)
  have he : u/(Q+1)*s*((Q+1)*z) = u*s*z := by field_simp
  rw [he] at ha
  linarith only [ha,hb,ht',mul_nonneg hu.le (mul_nonneg hsp hz.le)]

/-- Every favorable half sample produces `yieldRate (s+1) √m` distinct balanced induced edge
counts by adding exactly `s+1` petals. The balance target is `(s+1)(d-μ)` and tolerance is
`(B₁+B₂)m`. The original candidate pool has size between `√m/2` and `2√m`. -/
public theorem graph_half_yield {n k m d e : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {δ g μ w : ℝ} (c : InnerConstants k δ g) (hk : 0 < k) (hm : 0 < m)
    (hp : WalkProfile F G k d e μ w (Real.sqrt m) c.u c.A) (D : Finset (Fin n)) (hD : D ⊆ F.U)
    (hgood : F.HalfGood G c m μ D) (hY₁ : Real.sqrt m ≤ 2 * F.Y.card)
    (hY₂ : (F.Y.card : ℝ) ≤ 2 * Real.sqrt m) :
    c.yieldRate * (F.s + 1 : ℕ) * Real.sqrt m ≤ (augmentationValues G F.W (F.U \ D) F.M (F.s + 1)
      ((F.s + 1 : ℕ) * (d - μ)) ((c.B₁ + c.B₂) * m)).card := by
  classical
  let z := Real.sqrt m
  let I := range (F.s+1)
  let A := augmentationValues G F.W (F.U \ D) F.M (F.s+1) ((F.s+1 : ℕ)*(d-μ)) ((c.B₁+c.B₂)*m)
  obtain ⟨J,hJ,T,hT,hbad,hrows⟩ := graph_half_rows F G c hk hm hp D hD hgood hY₁ hY₂
  obtain ⟨hu,_,hQ,hh,_,_,_,hB,hβ⟩ := c.positive
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have ht := c.trim
  have hprop (i : ℕ) (hi : i ∈ J) := F.path.state i (Nat.le_of_lt_succ (mem_range.mp (hJ hi)))
  have hrow' (i : ℕ) (hi : i ∈ J) : F.path.chosen i ⊆ F.M ∧ (F.path.chosen i).card + 1 = F.s+1 ∧
      T ⊆ F.M ∧ Disjoint T (F.path.chosen i) := by
    obtain ⟨h₁,h₂⟩ := hprop i hi
    exact ⟨h₁.trans (subset_union_left.trans F.active_sub),by omega,
      hT.trans (subset_union_right.trans F.active_sub),F.fresh.mono hT h₁⟩
  change c.yieldRate * (F.s+1 : ℕ) * z ≤ A.card
  by_cases hs : F.s = 0
  · have hbad' : ((I \ J).card : ℝ) < 1 := by
      have htrim := c.trim
      change ((I \ J).card : ℝ) ≤ 2*c.h*(range (F.s+1)).card at hbad
      simp only [hs, zero_add, card_range, Nat.cast_one, mul_one] at hbad
      nlinarith only [hbad,htrim,c.drift.1,mul_pos hh hQ]
    have he : I \ J = ∅ := card_eq_zero.mp (Nat.cast_lt_one.mp hbad')
    have hj : 0 ∈ J := (sdiff_eq_empty_iff_subset.mp he) (by simp [I,hs])
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hrow' 0 hj
    have hsub := augmentation_row_subset G F.W (F.U \ D) F.M (F.path.chosen 0) T (F.s+1) _ _
      h₁ h₂ h₃ h₄ (fun x hx => ((hrows 0 hj).2 x hx).1)
    have hsize : c.β * z ≤ A.card := ((hrows 0 hj).1).trans (Nat.cast_le.mpr (card_le_card hsub))
    rw [hs, zero_add, Nat.cast_one, mul_one]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hz.le).trans hsize
  · have hs' : (1 : ℝ) ≤ F.s := by exact_mod_cast Nat.pos_of_ne_zero hs
    let L := c.u / (2*(c.Q+1))*((F.s:ℝ)+1)
    let r := (2*c.u+c.B₂)*z
    have hdata := augmentation_from_windows G F.W (F.U \ D) F.M F.s (F.s+1) _ _ F.path.chosen
      (fun _ => T) J ((e+d+w)-μ) (σ := c.u*z) (ρ := c.Q*z) (r := r) (b := c.β*z) (L := L)
      (mul_pos hu hz) (mul_pos hQ hz).le (show 0 ≤ r by dsimp only [r]; positivity)
      (mul_pos hβ hz).le
      hrow' (fun i hi x hx => ((hrows i hi).2 x hx).1) hbad (by
        obtain ⟨hsp,_,_,_,hcost⟩ := hgood
        refine ⟨?_, ?_, fun i hi => ⟨(hrows i hi).1, fun x hx => ((hrows i hi).2 x hx).2⟩⟩
        · change F.height G D 0 + c.u*z ≤ F.height G D F.s
          change 4*c.u*F.s*z ≤ F.height G D F.s - F.height G D 0 at hsp
          linarith only [hsp,mul_le_mul_of_nonneg_right hs' (mul_pos hu hz).le,mul_pos hu hz]
        · change L * _ + 2*c.h*(range (F.s+1)).card*_ + _ ≤ F.height G D F.s - F.height G D 0
          rw [card_range, Nat.cast_add_one]
          exact ((add_le_add le_rfl hcost).trans
            (budget hu c.drift.1 hQ hh hs' hz ht)).trans hsp)
    change (c.β*z)*L*(c.u*z) ≤ (A.card : ℝ)*(2*r+c.u*z) at hdata
    let den := 2 * (c.Q+1) * (2*(2*c.u+c.B₂)+c.u)
    have hd : 0 < den := by dsimp only [den]; positivity
    have hM : c.yieldRate ≤ c.β*c.u^2/den := min_le_right ..
    have hlim : c.β*c.u^2/den * ((F.s:ℝ)+1)*z ≤ A.card := by
      apply le_of_mul_le_mul_right (a := den*z) _ (mul_pos hd hz)
      have heq : c.β*c.u^2/den*((F.s:ℝ)+1)*z*(den*z) =
          ((c.β*z)*L*(c.u*z)) * (2*(c.Q+1)) := by dsimp only [L,den]; field_simp
      rw [heq]
      have hm' := mul_le_mul_of_nonneg_right hdata (show 0 ≤ 2*(c.Q+1) by positivity)
      dsimp only [r,den] at hm' ⊢
      linarith only [hm']
    rw [Nat.cast_add_one]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) hz.le).trans
      hlim

end MathlibExt.GraphTheory.RamseyInducedSizes
