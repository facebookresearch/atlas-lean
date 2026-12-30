/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.InnerGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Offset and balance estimates along the petal walk

A common population degree fixes the balance target. Degree variation into the background and
the bounded size of the switching union control all the deterministic offsets.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- The numerical information on all the petals of a switching frame. Each petal has at most
`k` vertices, the same internal size `e` and reservoir degree `d`; its background degree is near
`w`, and half of its degree into the first sample is near `μ`. The absolute error bounds are
`u z` and `A z`, respectively, and the low-to-high first-sample gap is at least `16 u z`. -/
public structure WalkProfile {n : ℕ} (F : InnerFrame n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k d e : ℕ) (μ w z u A : ℝ) : Prop where
  /-- Positive square-root scale. -/
  scale_pos : 0 < z
  /-- Positive normalized drift parameter. -/
  drift_pos : 0 < u
  /-- The within-switch interactions fit the drift budget. -/
  small : (k : ℝ) ^ 2 * F.s ≤ u * z
  /-- Uniform fixed and approximate degrees of every active petal. -/
  petal : ∀ x ∈ F.active, x.card ≤ k ∧ edgesIn G x = e ∧ entries G.Adj x F.U = d ∧
    |(entries G.Adj x F.W : ℝ) - w| ≤ u * z ∧ |(entries G.Adj x F.R : ℝ) / 2 - μ| ≤ A * z
  /-- Separation of degrees into the first reservoir sample. -/
  gap : ∀ x ∈ F.L, ∀ y ∈ F.H, 16 * u * z ≤ (entries G.Adj y F.R : ℝ) - entries G.Adj x F.R

namespace WalkProfile

variable {n k d e : ℕ} {F : InnerFrame n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {μ w z u A : ℝ} (h : WalkProfile F G k d e μ w z u A)

include h

/-- For an active petal, the degree contribution into a set of at most `s k` vertices lies
between zero and `u z`. -/
public theorem interaction {x C : Finset (Fin n)} (hx : x ∈ F.active) (hc : C.card ≤ F.s * k) :
    (entries G.Adj x C : ℝ) ≤ u * z := by
  have hh := (Rel.card_interedges_le_mul G.Adj x C).trans (Nat.mul_le_mul (h.petal x hx).1 hc)
  have hr : (entries G.Adj x C : ℝ) ≤ k * ((F.s : ℝ) * k) := by exact_mod_cast hh
  linarith only [hr,h.small]

/-- The offset of an active petal into `C` is within `2 u z` of the common centre `e+d+w`
whenever `C` has at most `s k` vertices. -/
public theorem offset_window {x C : Finset (Fin n)} (hx : x ∈ F.active) (hc : C.card ≤ F.s * k) :
    |(petalOffset G F.W F.U C x : ℝ) - (e + d + w)| ≤ 2 * u * z := by
  obtain ⟨_,he,hd,hw,_⟩ := h.petal x hx
  have h0 := Nat.cast_nonneg (α := ℝ) (entries G.Adj x C)
  have hi := h.interaction hx hc
  dsimp only [petalOffset]
  rw [he,hd]
  push_cast
  obtain ⟨hl,hr⟩ := abs_le.mp hw
  apply abs_le.mpr
  constructor <;> linarith only [hl,hr,h0,hi,mul_pos h.drift_pos h.scale_pos]

/-- On a valid step, the mean of the induced-edge increment after deleting half the first
sample is between `4 u z` and `(4u+2A)z`. -/
public theorem step_mean {i : ℕ} (hi : i < F.s) :
    let C := F.C i
    let x := F.path.enter i
    let y := F.path.leave i
    let a := switchOffset G F.W F.U C x y
    let v j := -(petalWeight G x y j : ℝ)
    4 * u * z ≤ a + (∑ j ∈ F.R, v j) / 2 ∧
      |a + (∑ j ∈ F.R, v j) / 2| ≤ (4 * u + 2 * A) * z := by
  intro C x y a v
  obtain ⟨hL,hH,_,_,_,_⟩ := F.path.step i hi
  have hx : x ∈ F.active := mem_union_left _ (mem_union_left _ hL)
  have hy : y ∈ F.active := mem_union_left _ (mem_union_right _ hH)
  have hCs : C.card ≤ F.s * k := by
    apply le_trans _ (F.state_card_le hi.le (fun t ht => (h.petal t ht).1))
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨p,F.kept_sub hi hp,hv⟩
  obtain ⟨_,he₁,hd₁,hw₁,hr₁⟩ := h.petal x hx
  obtain ⟨_,he₂,hd₂,hw₂,hr₂⟩ := h.petal y hy
  have hxC := h.interaction hx hCs
  have hyC := h.interaction hy hCs
  have hx0 := Nat.cast_nonneg (α := ℝ) (entries G.Adj x C)
  have hy0 := Nat.cast_nonneg (α := ℝ) (entries G.Adj y C)
  have hg := h.gap x hL y hH
  dsimp only [a, v, switchOffset, petalOffset]
  rw [sum_neg_distrib, ← Int.cast_sum, sum_petalWeight, he₁, he₂, hd₁, hd₂]
  push_cast
  obtain ⟨hxW,hXW⟩ := abs_le.mp hw₁
  obtain ⟨hyW,hYW⟩ := abs_le.mp hw₂
  obtain ⟨hxR,hXR⟩ := abs_le.mp hr₁
  obtain ⟨hyR,hYR⟩ := abs_le.mp hr₂
  have hu := mul_pos h.drift_pos h.scale_pos
  constructor
  · linarith only [hxW,hYW,hg,hyC,hx0,hu]
  · apply abs_le.mpr
    constructor <;> linarith only [hxW,hXW,hyW,hYW,hxR,hXR,hyR,hYR,hxC,hyC,hx0,hy0,hu]

/-- The switching union has deviation at most `s A z` from its expected half-sample total.
Its reservoir degree is exactly `s d`. -/
public theorem union_mean {i : ℕ} (hi : i ≤ F.s) :
    |(entries G.Adj (F.V i) F.R : ℝ) / 2 - F.s * μ| ≤ F.s * (A * z) ∧
      entries G.Adj (F.V i) F.U = F.s * d := by
  let T := F.path.chosen i
  have hT : T ⊆ F.active := F.chosen_sub hi
  have hdT : (T : Set (Finset (Fin n))).Pairwise Disjoint :=
    fun _ hx _ hy => F.matching (F.active_sub (hT hx)) (F.active_sub (hT hy))
  have hc : T.card = F.s := (F.path.state i hi).2
  have he (D : Finset (Fin n)) : entries G.Adj (F.V i) D = ∑ x ∈ T, entries G.Adj x D :=
    entries_petal_union G T D hdT
  constructor
  · have heq : (entries G.Adj (F.V i) F.R : ℝ) / 2 - F.s * μ =
        ∑ x ∈ T, ((entries G.Adj x F.R : ℝ) / 2 - μ) := by
      rw [he, Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
      simp only [div_eq_mul_inv, ← sum_mul]
    rw [heq]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _x ∈ T, A*z := sum_le_sum fun x hx => (h.petal x (hT hx)).2.2.2.2
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
  · rw [he, sum_congr rfl (fun x hx => (h.petal x (hT hx)).2.2.1), sum_const, smul_eq_mul, hc]

end WalkProfile

end MathlibExt.GraphTheory.RamseyInducedSizes
