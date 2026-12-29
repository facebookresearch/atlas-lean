/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.BaseSlim
import Mathlib.Tactic.Linarith

/-! # Preferred sets for adjacent vertices -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b p : M.Node} {i : I} {x y : X} {j : ℕ}

private def Tiny (a b : M.Node) : Prop := ∀ p ∈ preferred a b,
  dist a p ≤ 2000000000 ∨ dist b p ≤ 2000000000

private theorem Tiny.symm (h : Tiny a b) : Tiny b a := by
  intro p hp
  rw [preferred_comm] at hp
  exact Or.symm (h p hp)

private theorem ground_tiny (h : Geometry M) (he : dist x y ≤ 1) :
    Tiny (ground (M := M) x) (ground y) := by
  rintro p (⟨u, hu, _, rfl⟩ | ⟨i, hi, _⟩)
  · change dist x u + dist u y = dist x y at hu
    exact Or.inl ((M.ground_dist _ _).trans (by linarith [dist_nonneg (x := u) (y := y)]))
  · have H : M.gap i x y ≤ 63001 := by linarith [gap_bound h i x y]
    rcases hi with e | e | e
    · contradiction
    · contradiction
    · exact (not_lt_of_ge (H.trans (by norm_num : (63001 : ℝ) ≤ 1000000000)) e).elim

private structure Here (i : I) (a : M.Node) : Prop where
  lies : shadow a ∈ M.Y i
  index : tag a = none ∨ tag a = some i

private theorem here_post (hx : x ∈ M.Y i) (j : ℕ) : Here i (post i x hx j) := by
  by_cases hj : j = 0
  · subst j; exact ⟨hx, Or.inl rfl⟩
  have h := post_tag hx (Nat.pos_of_ne_zero hj)
  exact ⟨on_set h, Or.inr h⟩

private theorem Here.height_eq (h : Here i a) : start i a = height a := by
  rcases h.index with e | e
  · rw [start_zero (by rw [e]; simp)]
    cases a <;> first | rfl | contradiction
  · simp [start, e]

private theorem Here.begin (h : Here i a) : arm i a (start i a) = a := by
  by_cases e : tag a = some i
  · exact own_arm e
  have hx := h.index.resolve_right e
  rw [start_zero e, arm, post_zero, gate_eq h.lies]
  cases a <;> first | rfl | contradiction

private theorem Here.only (h : Geometry M) (ha : Here i a) (hb : Here i b)
    {k : I} (hk : Active k a b) : i = k := by
  by_contra hne
  have he : M.gap k (shadow a) (shadow b) ≤ 8000000 :=
    h.separate i k hne ha.lies hb.lies (M.foot _ _) (M.foot _ _)
  rcases hk with e | e | e
  · rcases ha.index with ht | ht
    · rw [ht] at e; contradiction
    · exact hne (Option.some.inj (ht.symm.trans e))
  · rcases hb.index with ht | ht
    · rw [ht] at e; contradiction
    · exact hne (Option.some.inj (ht.symm.trans e))
  · linarith

private theorem Here.short_arm (ha : Here i a) (hn : start i a ≤ j)
    (hj : j ≤ M.depth + 1) (he : j ≤ start i a + 1) : dist a (arm i a j) ≤ 2000000000 := by
  have H : dist (arm i a (start i a)) (arm i a j) ≤ (j : ℝ) - start i a :=
    vertical (M.foot _ _).1 hn hj
  rw [ha.begin] at H
  have h₁ : (j : ℝ) ≤ (start i a : ℝ) + 1 := by exact_mod_cast he
  linarith

private theorem both_tiny (h : Geometry M) (ha : Here i a) (hb : Here i b)
    (ra : roof i a b ≤ start i a + 1) (rb : roof i a b ≤ start i b + 1) : Tiny a b := by
  rintro p (⟨u, hu, hv, rfl⟩ | ⟨k, hk, hp⟩)
  · obtain ⟨w, hw, he⟩ := h.thick i ha.lies hb.lies hu
    have hd : dist u (M.gate i u) ≤ 200000 := ((M.foot i u).2 w hw).trans (by linarith)
    by_cases hf : Far i a u
    · have H := near_start hd (show ¬ Far i b u from fun e => hv i ⟨hf, e⟩)
      rw [hb.begin, dist_comm] at H
      exact Or.inr (H.trans (by norm_num))
    have H := near_start hd hf
    rw [ha.begin, dist_comm] at H
    exact Or.inl (H.trans (by norm_num))
  · obtain rfl := ha.only h hb hk
    rcases hp with ⟨n, hn, hm, rfl⟩ | ⟨n, hn, hm, rfl⟩
    · exact Or.inl (ha.short_arm hn (hm.trans (roof_le _ _ _)) (hm.trans ra))
    · rw [roof_comm] at hm
      exact Or.inr (hb.short_arm hn (hm.trans (roof_le _ _ _)) (hm.trans rb))

private theorem step_tiny (h : Geometry M) (he : Step a b) : Tiny a b := by
  cases he with
  | base e => exact ground_tiny h e
  | @across i x y hx hy n hn he =>
    have ha := here_post hx n
    have hb := here_post hy n
    have ea := ha.height_eq.trans (post_height hx (by omega : n ≤ M.depth + 1))
    have eb := hb.height_eq.trans (post_height hy (by omega : n ≤ M.depth + 1))
    have H : Joins i (post i x hx n) (post i y hy n) n := by
      refine ⟨ea.le, eb.le, by omega, Or.inr ?_⟩
      rw [post_shadow hx hn, post_shadow hy hn, gap, gate_eq hx, gate_eq hy]; exact he
    exact both_tiny h ha hb (by rw [ea]; exact H.bound.trans (Nat.le_succ _))
      (by rw [eb]; exact H.bound.trans (Nat.le_succ _))
  | @up i x hx n hn =>
    have ha := here_post hx n
    have hb := here_post hx (n+1)
    have ea := ha.height_eq.trans (post_height hx (by omega : n ≤ M.depth + 1))
    have eb := hb.height_eq.trans (post_height hx (by omega : n+1 ≤ M.depth + 1))
    have H : Joins i (post i x hx n) (post i x hx (n+1)) (n+1) := by
      refine ⟨ea.le.trans (Nat.le_succ n), eb.le, by omega, ?_⟩
      rcases hn.eq_or_lt with e | e
      · exact Or.inl (by omega)
      · right
        rw [post_shadow hx hn, post_shadow hx e, gap, dist_self]; positivity
    exact both_tiny h ha hb (by rw [ea]; exact H.bound)
      (by rw [eb]; exact H.bound.trans (Nat.le_succ _))

private theorem one_tiny (h : Geometry M) (a : M.Node) : Tiny a a := by
  by_cases ha : 0 < level a
  · obtain ⟨i, hi⟩ := (tag_iff a).mp ha
    have H : Here i a := ⟨on_set hi, Or.inr hi⟩
    have hr : Joins i a a (start i a) := by
      refine ⟨le_rfl, le_rfl, start_le _ _, Or.inr ?_⟩
      rw [gap, dist_self]; positivity
    exact both_tiny h H H (hr.bound.trans (Nat.le_succ _)) (hr.bound.trans (Nat.le_succ _))
  have he : level a = 0 := le_antisymm (not_lt.mp ha) (Nat.cast_nonneg _)
  unfold level at he
  rw [height_zero (by exact_mod_cast he : height a = 0)]
  exact ground_tiny h (by simp)

/-- Under `Geometry M`, the preferred sets satisfy `Slim` with constant `1000000000000`. -/
public theorem preferred_slim (h : Geometry M) : Slim (preferred (M := M)) 1000000000000 := by
  refine ⟨by norm_num, preferred_comm, ?_, fun c hp => preferred_split h c hp⟩
  intro a b z hab hz
  have H : Tiny a b := by
    obtain ⟨n, hn⟩ := M.cuts.integer a b
    have h₀ : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e, Nat.cast_zero, dist_eq_zero] at hn; subst b; exact one_tiny h a
    rw [show n = 1 by omega, Nat.cast_one] at hn
    exact (edge hn).elim (step_tiny h) (fun he => (step_tiny h he).symm)
  rcases H z hz with he | he <;> linarith [dist_triangle a b z]

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
