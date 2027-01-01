/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Arms
import Mathlib.Tactic.Linarith

/-! # Slimness along vertical excursions -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b c p q : M.Node} {i : I}

private theorem roof_max (a b c : M.Node) (i : I) :
    roof i a b ≤ max (roof i a c) (roof i c b) + 1 := by
  let n := max (roof i a c) (roof i c b)
  have h₁ : roof i a c ≤ n := le_max_left _ _
  have h₂ : roof i c b ≤ n := le_max_right _ _
  by_cases hn : n < M.depth + 1
  swap
  · exact (roof_le _ _ _).trans (by change M.depth + 1 ≤ n + 1; omega)
  have hu := (joins i a c).2.2.2.resolve_left (by omega)
  have hv := (joins i c b).2.2.2.resolve_left (by omega)
  have hd : M.gap i (shadow a) (shadow b) ≤ 2 ^ (n+1) := by
    rw [pow_succ, mul_two]
    exact (M.gap_triangle i _ (shadow c) _).trans (add_le_add
      (hu.trans (pow_le_pow_right₀ (by norm_num) h₁))
      (hv.trans (pow_le_pow_right₀ (by norm_num) h₂)))
  exact Joins.bound ⟨(floor_le i a c).trans (h₁.trans (Nat.le_succ _)),
    (joins i c b).2.1.trans (h₂.trans (Nat.le_succ _)), hn, Or.inr hd⟩

private theorem arm_close {n : ℕ} (hn : start i a ≤ n) (hm : n ≤ roof i a b) (c : M.Node) :
    ∃ q, dist (arm i a n) q ≤ 2 ∧ (PathIn i a c q ∨ PathIn i c b q) := by
  by_cases he : n ≤ roof i a c
  · exact ⟨_, by rw [dist_self]; norm_num, Or.inl (Or.inl ⟨n, hn, he, rfl⟩)⟩
  have ht := hm.trans (roof_le i a b)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have e : roof i a c ≤ j := by omega
  have H := (joins i a c).2.2.2.resolve_left (by omega)
  have h₀ := across (n := j) a c i (by omega)
    (Or.inr (H.trans (pow_le_pow_right₀ (by norm_num) e)))
  have h₁ := arm_step i a (show j ≤ M.depth by omega)
  refine ⟨arm i c j, by linarith [dist_triangle_left (arm i a (j+1)) (arm i c j) (arm i a j)], ?_⟩
  by_cases h : j ≤ roof i a c
  · exact Or.inl (Or.inr ⟨j, (joins _ _ _).2.1.trans e, by rwa [roof_comm], rfl⟩)
  have H' := roof_max a b c i
  exact Or.inr (Or.inl ⟨j, (joins _ _ _).2.1.trans e, by omega, rfl⟩)

/-- The projected broken paths have slim triangles without any activation threshold. -/
private theorem PathIn.split (h : PathIn i a b p) (c : M.Node) :
    ∃ q, dist p q ≤ 2 ∧ (PathIn i a c q ∨ PathIn i c b q) := by
  rcases h with ⟨n, hn, hm, rfl⟩ | ⟨n, hn, hm, rfl⟩
  · exact arm_close hn hm c
  obtain ⟨q, hq, he⟩ := arm_close hn hm c
  exact ⟨q, hq, he.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)⟩

private theorem arm_short (h : ¬ Active i a b) {n : ℕ} (hn : n ≤ roof i a b) :
    dist (arm i a n) (ground (M.gate i (shadow a))) ≤ 40 := by
  have H := vertical (M.foot i (shadow a)).1 (Nat.zero_le n) (hn.trans (roof_le _ _ _))
  rw [post_zero, Nat.cast_zero, sub_zero, dist_comm] at H
  exact H.trans (by exact_mod_cast hn.trans (inactive_roof h))

/-- An inactive projected path stays uniformly near the first ground projection. -/
private theorem PathIn.inactive (hp : PathIn i a b p) (h : ¬ Active i a b) :
    dist p (ground (M.gate i (shadow a))) ≤ 1000000040 := by
  rcases hp with ⟨n, _, hn, rfl⟩ | ⟨n, _, hn, rfl⟩
  · exact (arm_short h hn).trans (by norm_num)
  have H := arm_short (fun he : Active i b a => h he.symm) hn
  have hg : M.gap i (shadow a) (shadow b) ≤ 1000000000 :=
    le_of_not_gt fun e => h (Or.inr (Or.inr e))
  have he := (M.ground_dist _ _).trans hg
  linarith [dist_triangle_right (arm i b n) (ground (M.gate i (shadow a)))
    (ground (M := M) (M.gate i (shadow b)))]

private theorem omitted (h : Geometry M) (ha : Active i a b) (h₁ : ¬ Active i a c)
    (h₂ : ¬ Active i c b) :
    ∃ q, dist (ground (M.gate i (shadow c))) q ≤ 64000 ∧
      (q ∈ preferred a c ∨ q ∈ preferred c b) := by
  have hx : tag c ≠ some i := fun e => h₂ (Or.inl e)
  have d : 1000000000 < M.gap i (shadow a) (shadow b) := by
    rcases ha with e | e | e
    · exact (h₁ (Or.inl e)).elim
    · exact (h₂ (Or.inr (Or.inl e))).elim
    exact e
  by_cases e : 500000000 < M.gap i (shadow c) (shadow a)
  · obtain ⟨u, hu, hv, he⟩ := visible_gate (b := a) h e hx
    exact ⟨ground u, (M.ground_dist _ _).trans he, Or.inl (Or.inl ⟨u, hu.symm, hv.symm, rfl⟩)⟩
  have e' : 500000000 < M.gap i (shadow c) (shadow b) := by
    linarith [M.gap_triangle i (shadow a) (shadow c) (shadow b),
      M.gap_comm i (shadow c) (shadow a)]
  obtain ⟨u, hu, hv, he⟩ := visible_gate (b := b) h e' hx
  exact ⟨ground u, (M.ground_dist _ _).trans he, Or.inr (Or.inl ⟨u, hu, hv, rfl⟩)⟩

private theorem replace_arm (h : Geometry M) (ha : Active i a b) (hp : PathIn i a c p) :
    ∃ q, dist p q ≤ 2000000000 ∧ (q ∈ preferred a c ∨ q ∈ preferred c b) := by
  by_cases h₁ : Active i a c
  · exact ⟨p, by simp, Or.inl (Or.inr ⟨i, h₁, hp⟩)⟩
  have he := hp.symm.inactive (fun e => h₁ e.symm)
  by_cases h₂ : Active i c b
  · exact ⟨_, he.trans (by norm_num), Or.inr (h₂.first (fun e => h₁ (Or.inr (Or.inl e))))⟩
  obtain ⟨q, hq, hq'⟩ := omitted h ha h₁ h₂
  exact ⟨q, (dist_triangle _ _ _).trans ((add_le_add he hq).trans (by norm_num)), hq'⟩

/-- Under `Geometry M`, each point of an active excursion is close to one of the other two
preferred sets. -/
public theorem PathIn.near (h : Geometry M) (ha : Active i a b) (hp : PathIn i a b p)
    (c : M.Node) : ∃ q, dist p q ≤ 1000000000000 ∧ (q ∈ preferred a c ∨ q ∈ preferred c b) := by
  obtain ⟨u, hu, he⟩ := hp.split c
  rcases he with he | he
  · obtain ⟨q, hq, hq'⟩ := replace_arm h ha he
    exact ⟨q, (dist_triangle _ _ _).trans ((add_le_add hu hq).trans (by norm_num)), hq'⟩
  obtain ⟨q, hq, hq'⟩ := replace_arm h ha.symm he.symm
  rw [preferred_comm b c, preferred_comm c a] at hq'
  exact ⟨q, (dist_triangle _ _ _).trans ((add_le_add hu hq).trans (by norm_num)), Or.symm hq'⟩

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
