/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Tiny
import Mathlib.Tactic.Linarith

/-! # Propagating a cut of a preferred set along the base interval -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b p q : M.Node} {i : I} {x y : X}
  {blue : M.Node → Prop}

private def Tint (a b : M.Node) (blue : M.Node → Prop) : Prop :=
  ∀ p ∈ preferred a b, ∀ q ∈ preferred a b, dist p q ≤ 2000000000 → (blue p ↔ blue q)

private theorem Tint.swap (h : Tint a b blue) : Tint b a blue := by
  unfold Tint; rw [preferred_comm]; exact h

private theorem Tint.vertical (h : Tint a b blue) (hi : Active i a b) {n : ℕ}
    (hn : start i a ≤ n) (he : n ≤ roof i a b) : blue (arm i a (start i a)) ↔ blue (arm i a n) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h₀ := (Nat.le_succ n).trans he
    have h₁ := he.trans (roof_le i a b)
    exact (ih h₀).trans (h _ (hi.member hn h₀) _ (hi.member (hn.trans (Nat.le_succ n)) he)
      ((arm_step _ _ (by omega)).trans (by norm_num)))

private theorem Tint.ends (h : Tint a b blue) (hi : Active i a b) :
    blue (arm i a (start i a)) ↔ blue (arm i b (start i b)) := by
  have h₁ := h.vertical hi (floor_le _ _ _) le_rfl
  have h₂ := h.swap.vertical hi.symm (floor_le _ _ _) le_rfl
  rw [roof_comm i b a] at h₂
  have h₃ : arm i b (roof i a b) ∈ preferred a b := by
    rw [preferred_comm, roof_comm]
    exact hi.symm.member (floor_le _ _ _) le_rfl
  exact h₁.trans ((h _ (hi.member (floor_le _ _ _) le_rfl) _ h₃
    ((across_roof i a b).trans (by norm_num))).trans h₂.symm)

private def Mark (a b : M.Node) (u : X) (p : M.Node) : Prop :=
  (Visible a b u ∧ p = ground u) ∨ ∃ i, Deep i a b u ∧ p = arm i a (start i a)

private theorem mark_exists (a b : M.Node) (x : X) : ∃ p, Mark a b x p := by
  by_cases hv : Visible a b x
  · exact ⟨ground x, Or.inl ⟨hv, rfl⟩⟩
  unfold Visible at hv
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  exact ⟨_, Or.inr ⟨i, hi, rfl⟩⟩

private theorem transition (geo : Geometry M) (h : Tint a b blue) (hx : Chord a b x)
    (hy : Chord a b y) (he : dist x y ≤ 1) (hv : Visible a b x) (hi : Deep i a b y) :
    blue (ground x) ↔ blue (arm i a (start i a)) := by
  obtain ⟨hd, ht⟩ := hi.controls geo hy
  have hn : dist x (M.gate i x) ≤ 200000 := by linarith [M.move_gate i x y]
  have hm : ground x ∈ preferred a b := Or.inl ⟨x, hx, hv, rfl⟩
  by_cases hf : Far i a x
  · have h₀ := near_start hn (show ¬ Far i b x from fun e => hv i ⟨hf, e⟩)
    have hb : arm i b (start i b) ∈ preferred a b := by
      rw [preferred_comm]; exact ht.symm.member le_rfl (floor_le _ _ _)
    exact (h _ hm _ hb (h₀.trans (by norm_num))).trans (h.ends ht).symm
  exact h _ hm _ (ht.member le_rfl (floor_le _ _ _)) ((near_start hn hf).trans (by norm_num))

private theorem adjacent (geo : Geometry M) (h : Tint a b blue) (hx : Chord a b x)
    (hy : Chord a b y) (he : dist x y ≤ 1) (hp : Mark a b x p) (hq : Mark a b y q) :
    blue p ↔ blue q := by
  rcases hp with ⟨hu, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hq with ⟨hv, rfl⟩ | ⟨j, hj, rfl⟩
  · exact h _ (Or.inl ⟨x, hx, hu, rfl⟩) _ (Or.inl ⟨y, hy, hv, rfl⟩)
      ((M.ground_dist _ _).trans (he.trans (by norm_num)))
  · exact transition geo h hx hy he hu hj
  · exact (transition geo h hy hx (by rwa [dist_comm]) hv hi).symm
  · rw [hi.same geo hx hy hj he]

private theorem end_tint (h : Tint a b blue) (hv : Visible a b (shadow a)) :
    blue a ↔ blue (ground (shadow a)) := by
  by_cases ha : 0 < level a
  · obtain ⟨i, hi⟩ := (tag_iff a).mp ha
    have e : Active i a b := Or.inl hi
    have hn : ¬ Far i b (shadow a) := fun he => hv i ⟨Or.inl hi, he⟩
    have ht : dist (shadow a) (M.gate i (shadow a)) ≤ 200000 := by rw [gate_tag hi]; simp
    have hm : ground (shadow a) ∈ preferred a b := Or.inl ⟨_, by simp [Chord], hv, rfl⟩
    have hb : arm i b (start i b) ∈ preferred a b := by
      rw [preferred_comm]; exact e.symm.member le_rfl (floor_le _ _ _)
    have H := h.ends e
    rw [own_arm hi] at H
    exact H.trans (h _ hm _ hb ((near_start ht hn).trans (by norm_num))).symm
  have he : level a = 0 := le_antisymm (not_lt.mp ha) (Nat.cast_nonneg _)
  unfold level at he
  exact iff_of_eq (congrArg blue (height_zero (by exact_mod_cast he : height a = 0)))

private theorem mark_first (h : Tint a b blue) (hp : Mark a b (shadow a) p) : blue a ↔ blue p := by
  rcases hp with ⟨hv, rfl⟩ | ⟨i, hi, rfl⟩
  · exact end_tint h hv
  rcases hi.1 with ha | ha
  · rw [own_arm ha]
  · norm_num [gap] at ha

private theorem mark_last (geo : Geometry M) (h : Tint a b blue) (hp : Mark a b (shadow b) p) :
    blue b ↔ blue p := by
  rcases hp with ⟨hv, rfl⟩ | ⟨i, hi, rfl⟩
  · exact end_tint h.swap hv.symm
  have he := (hi.controls geo (by simp)).2
  have H := h.ends he
  rcases hi.2 with hb | hb
  · rw [own_arm hb] at H; exact H.symm
  · norm_num [gap] at hb

private theorem propagate (geo : Geometry M) (h : Tint a b blue) (hx : Chord a b x)
    (hp : Mark a b x p) : blue a ↔ blue p := by
  obtain ⟨n, hn⟩ := M.vertex.integer (shadow a) x
  induction n generalizing x p with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; subst x; exact mark_first h hp
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := M.vertex.cut (shadow a) x n (by rw [hn]; exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ] at hn
    have hc : Chord a b y := by
      unfold Chord at *
      linarith [dist_triangle y x (shadow b), dist_triangle (shadow a) y (shadow b)]
    obtain ⟨q, hq⟩ := mark_exists a b y
    exact (ih hc hq hy).trans (adjacent geo h hc hx (by linarith) hq hp)

/-- Under `Geometry M`, the preferred set realises every coordinate between zero and the
endpoint distance to within `1000000000000`. -/
private theorem coordinates (geo : Geometry M) (a b : M.Node) (t : ℝ) (ht : 0 ≤ t)
    (he : t ≤ dist a b) : ∃ p ∈ preferred a b, |dist a p - t| ≤ 1000000000000 := by
  by_contra! hm
  let blue := fun p : M.Node => dist a p ≤ t
  have H : Tint a b blue := by
    intro p hp q hq hd
    have h₁ := hm p hp
    have h₂ := hm q hq
    rw [lt_abs] at h₁ h₂
    unfold blue
    constructor <;> intro h <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      linarith [dist_triangle a p q, dist_triangle a q p, dist_comm p q]
  obtain ⟨p, hp⟩ := mark_exists a b (shadow b)
  have e := (propagate geo H (by simp [Chord]) hp).trans (mark_last geo H hp).symm
  have h₁ : dist a b ≤ t := e.mp (by unfold blue; rwa [dist_self])
  have hb : b ∈ preferred a b := by
    rw [preferred_comm]
    by_cases hh : 0 < level b
    · obtain ⟨i, hi⟩ := (tag_iff b).mp hh
      have hei : Active i b a := Or.inl hi
      have hm := hei.member le_rfl (floor_le i b a)
      rwa [own_arm hi] at hm
    have h₀ : level b = 0 := le_antisymm (not_lt.mp hh) (Nat.cast_nonneg _)
    unfold level at h₀
    have hb := height_zero (by exact_mod_cast h₀ : height b = 0)
    refine Or.inl ⟨shadow b, by simp [Chord], ?_, hb⟩
    intro i hi
    rcases hi.1 with e | e
    · have H' := (tag_iff b).mpr ⟨i, e⟩; exact hh H'
    · norm_num [gap] at e
  have h₂ := hm b hb
  rw [le_antisymm h₁ he, sub_self, abs_zero] at h₂
  norm_num at h₂

/-- Cone graphs satisfying `Geometry` have a common hyperbolicity bound independent of cone
height. -/
public theorem uniform : UniformCones := by
  refine ⟨2 * Slim.cost 1000000000000 + 3 * 1000000000000, ?_, ?_⟩
  · norm_num [Slim.cost, Slim.allowance]
  · intro X I m M geo
    exact (preferred_slim geo).hyperbolic M.cuts (coordinates geo)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
