/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.ConeOff

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.SmallCancellation.Internal.Orbits
import MathlibExt.GroupTheory.SmallCancellation.Internal.Scales

/-!
# Walks and distances in the cone-off

This file bounds distances in the cone-off of a space over a family of axes by following the feet of
the vertices of a walk. The cone height satisfies `r₀ ≥ 1`. Main results:

* `GSpace.rotation_exact`: if `g ⟨R⟩ x₀` belongs to the family of axes, `k ≤ ρ d(x₀, Rᵏ x₀)` for
  every `k : ℕ` and `n > 4 (r₀ + 1) 2 ^ r₀ ρ`, then `g R^(n m) g⁻¹` with `m ≠ 0` moves each vertex
  within `r₀ / 5` of the apex of the axis `g ⟨R⟩ x₀` by exactly twice the distance of this vertex to
  the apex;
* `GSpace.walk_pieces`: a walk between base points gives a sequence, with no more steps than the
  walk, whose steps join two points at distance at most `1` or two points of one axis;
* `foot_disp` and `high_stab`: let an element move a vertex by at most `L`. If the level of the
  vertex is at most `L` and `2 L ≤ r₀`, the element moves the foot of the vertex by at most
  `2 ^ (2 L) L`; if the level is more than `L`, it stabilises the axis below the vertex.

## References

* R. Coulon, *Small cancellation theory and Burnside problem*, arXiv:1302.6933
* D. Groves, J. F. Manning, *Dehn filling in relatively hyperbolic groups*, Israel J. Math. 168
  (2008), arXiv:math/0601311
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- A vertex at distance less than `r₀ + 1` from an apex lies in its cone, at level at least
`r₀ + 1` minus this distance. -/
private theorem near_apex {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Y : Set S.V}
    (hY : S.CVvalid x₀ Rel r₀ (.apex Y)) (x : {v // S.CVvalid x₀ Rel r₀ v})
    (hx : (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ x < r₀ + 1) :
    S.coneOf x.1 = some Y ∧
      r₀ + 1 ≤ S.lvl r₀ x.1 + (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ x := by
  classical
  obtain ⟨p, hp⟩ := (S.coneGraph_connected hr₀).exists_walk_length_eq_dist
    (⟨.apex Y, hY⟩ : {v // S.CVvalid x₀ Rel r₀ v}) x
  have hlv : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 := by
    intro w hw
    have h1 : r₀ + 1 ≤ S.lvl r₀ w.1 + (p.takeUntil w hw).length := (S.lvl_walk (p.takeUntil w hw)).1
    have h2 : (p.takeUntil w hw).length ≤ p.length := by
      have := congrArg SimpleGraph.Walk.length (p.take_spec hw)
      rw [SimpleGraph.Walk.length_append] at this; omega
    omega
  refine ⟨?_, ?_⟩
  · have := S.coneOf_walk p hlv
    rw [← this]; rfl
  · have h3 : r₀ + 1 ≤ S.lvl r₀ x.1 + p.length := (S.lvl_walk p).1
    omega

/-- A conjugate of a power of `R` preserves the conjugate axis. -/
private theorem rot_axis {x₀ : S.V} (g R : Γ) (k : ℤ) :
    S.act (g * R ^ k * g⁻¹) '' (S.act g '' S.axisOf x₀ R) = S.act g '' S.axisOf x₀ R := by
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨k + j, rfl⟩, ?_⟩
    simp only [← S.act_mul, zpow_add]; congr 1; group
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨S.act g (S.act (R ^ (j - k)) x₀), ⟨_, ⟨j - k, rfl⟩, rfl⟩, ?_⟩
    simp only [← S.act_mul]; congr 1
    rw [show j = k + (j - k) by ring, zpow_add]; group

/-- The element `g Rᵏ g⁻¹` moves every point of the axis `g ⟨R⟩ x₀` by `d(x₀, Rᵏ x₀)`. -/
private theorem rot_foot_dist {x₀ : S.V} (g R : Γ) (k j : ℤ) :
    S.d (S.act g (S.act (R ^ j) x₀)) (S.act (g * R ^ k * g⁻¹) (S.act g (S.act (R ^ j) x₀))) =
      S.d x₀ (S.act (R ^ k) x₀) := by
  have e : S.act (g * R ^ k * g⁻¹) (S.act g (S.act (R ^ j) x₀)) =
      S.act g (S.act (R ^ j) (S.act (R ^ k) x₀)) := by
    simp only [← S.act_mul]; congr 1
    rw [← zpow_add, add_comm, zpow_add]; group
  rw [e, S.act_iso, S.act_iso]

/-- The element `g Rᵏ g⁻¹` fixes the apex of the axis `g ⟨R⟩ x₀`. -/
theorem rot_fix_apex {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (g R : Γ) (k : ℤ)
    (hY : S.CVvalid x₀ Rel r₀ (.apex (S.act g '' S.axisOf x₀ R))) :
    S.CVactV (g * R ^ k * g⁻¹) (⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ :
      {v // S.CVvalid x₀ Rel r₀ v}) = ⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ := by
  apply Subtype.ext
  change CVraw.apex (S.act (g * R ^ k * g⁻¹) '' (S.act g '' S.axisOf x₀ R)) = _
  rw [S.rot_axis]

/-- A walk without base points from a vertex of the cone over `Y` that avoids the apex of this cone
avoids all apices. -/
private theorem walk_in_cone {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {Y : Set S.V}
    (hY : S.CVvalid x₀ Rel r₀ (.apex Y)) {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (q : (S.coneGraph x₀ Rel r₀).Walk u v) (hu : S.coneOf u.1 = some Y)
    (hl : ∀ w ∈ q.support, 1 ≤ S.lvl r₀ w.1)
    (hcq : (⟨.apex Y, hY⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ∉ q.support) :
    ∀ w ∈ q.support, 1 ≤ S.lvl r₀ w.1 ∧ ¬ S.isApex w.1 := by
  classical
  intro w hw
  refine ⟨hl w hw, fun hap => hcq ?_⟩
  have hcw := S.coneOf_walk (q.takeUntil w hw)
    (fun w' hw' => hl w' (q.support_takeUntil_subset_support hw hw'))
  obtain ⟨w, hwv⟩ := w
  cases w with
  | base _ => exact hap.elim
  | cone _ _ _ => exact hap.elim
  | apex Y'' =>
    rw [hu] at hcw
    simp only [coneOf, Option.some.injEq] at hcw
    have : (⟨.apex Y'', hwv⟩ : {v // S.CVvalid x₀ Rel r₀ v}) = ⟨.apex Y, hY⟩ := by
      apply Subtype.ext; change CVraw.apex Y'' = CVraw.apex Y; rw [hcw]
    rw [← this]; exact hw

/-- Along a walk from a vertex of level `ℓ`, levels stay at least `ℓ - length`. -/
private theorem lvl_support {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (q : (S.coneGraph x₀ Rel r₀).Walk u v) :
    ∀ w ∈ q.support, S.lvl r₀ u.1 ≤ S.lvl r₀ w.1 + q.length := by
  classical
  intro w hw
  have h1 := (S.lvl_walk (q.takeUntil w hw)).1
  have h2 : (q.takeUntil w hw).length ≤ q.length := by
    have := congrArg SimpleGraph.Walk.length (q.take_spec hw)
    rw [SimpleGraph.Walk.length_append] at this; omega
  omega

/-- A walk through a base point is at least as long as the sum of the levels of its ends. -/
private theorem lvl_split {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (q : (S.coneGraph x₀ Rel r₀).Walk u v) (w : {v // S.CVvalid x₀ Rel r₀ v})
    (hw : w ∈ q.support) (hw0 : S.lvl r₀ w.1 = 0) :
    S.lvl r₀ u.1 + S.lvl r₀ v.1 ≤ q.length := by
  classical
  have hsplit := q.take_spec hw
  have hlen : (q.takeUntil w hw).length + (q.dropUntil w hw).length = q.length := by
    rw [← SimpleGraph.Walk.length_append, hsplit]
  have h1 := S.lvl_walk (q.takeUntil w hw)
  have h2 := S.lvl_walk (q.dropUntil w hw)
  rw [hw0] at h1 h2
  omega

/-- The cone points above `y` at levels `i ≤ j` of one cone are at distance at most `j - i`. -/
theorem cone_up {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (Y : Set S.V) (y : S.V)
    (i : ℕ) (hi : S.CVvalid x₀ Rel r₀ (.cone Y y i)) :
    ∀ j (hj : S.CVvalid x₀ Rel r₀ (.cone Y y j)), i ≤ j →
      (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, hi⟩ ⟨.cone Y y j, hj⟩ ≤ j - i := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  intro j hj hij
  induction j, hij using Nat.le_induction with
  | base => rw [SimpleGraph.dist_self]; exact Nat.zero_le _
  | succ j hij ih =>
    have hj' : S.CVvalid x₀ Rel r₀ (.cone Y y j) :=
      ⟨hj.1, hj.2.1, le_trans hi.2.2.1 hij, by have := hj.2.2.2; omega⟩
    have h1 := ih hj'
    have h2 := S.coneOff_d_le_adj hr₀ (a := ⟨.cone Y y j, hj'⟩) (b := ⟨.cone Y y (j + 1), hj⟩)
      (by exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
    have t := hc.dist_triangle (u := (⟨.cone Y y i, hi⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := ⟨.cone Y y j, hj'⟩) (w := ⟨.cone Y y (j + 1), hj⟩)
    change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ 1 at h2
    omega

/-- An apex is at distance `r₀ + 1 - i` from each cone point at level `1 ≤ i ≤ r₀` in its cone. -/
theorem apex_cone_dist {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (Y : Set S.V) (y : S.V)
    (i : ℕ) (hi : S.CVvalid x₀ Rel r₀ (.cone Y y i)) (hY : S.CVvalid x₀ Rel r₀ (.apex Y)) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ ⟨.cone Y y i, hi⟩ = r₀ + 1 - i := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have htop : S.CVvalid x₀ Rel r₀ (.cone Y y r₀) := ⟨hi.1, hi.2.1, hr₀, le_rfl⟩
  apply le_antisymm
  · have h1 := S.cone_up hr₀ Y y i hi r₀ htop hi.2.2.2
    have h2 := S.coneOff_d_le_adj hr₀ (a := ⟨.cone Y y r₀, htop⟩) (b := ⟨.apex Y, hY⟩)
      (by exact ⟨rfl, rfl⟩)
    change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ 1 at h2
    have t := hc.dist_triangle (u := (⟨.apex Y, hY⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := ⟨.cone Y y r₀, htop⟩) (w := ⟨.cone Y y i, hi⟩)
    have e1 : (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ ⟨.cone Y y r₀, htop⟩ =
        (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y r₀, htop⟩ ⟨.apex Y, hY⟩ := SimpleGraph.dist_comm
    have e2 : (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y r₀, htop⟩ ⟨.cone Y y i, hi⟩ =
        (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, hi⟩ ⟨.cone Y y r₀, htop⟩ := SimpleGraph.dist_comm
    have := hi.2.2.2
    omega
  · have := S.lvl_dist hr₀ ⟨.apex Y, hY⟩ ⟨.cone Y y i, hi⟩
    change r₀ + 1 ≤ i + _ at this
    omega

/-- **Shortcuts in a cone**: two points at level `i` of a cone above points at distance at most
`2 ^ j`, with `i ≤ j ≤ r₀`, are within `2 (j - i) + 1` of each other. -/
private theorem cone_shortcut {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (Y : Set S.V)
    (y y' : S.V) (i j : ℕ) (hi : S.CVvalid x₀ Rel r₀ (.cone Y y i))
    (hi' : S.CVvalid x₀ Rel r₀ (.cone Y y' i)) (hij : i ≤ j) (hjr : j ≤ r₀)
    (hd : S.d y y' ≤ 2 ^ j) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, hi⟩ ⟨.cone Y y' i, hi'⟩ ≤ 2 * (j - i) + 1 := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hj : S.CVvalid x₀ Rel r₀ (.cone Y y j) := ⟨hi.1, hi.2.1, le_trans hi.2.2.1 hij, hjr⟩
  have hj' : S.CVvalid x₀ Rel r₀ (.cone Y y' j) := ⟨hi'.1, hi'.2.1, le_trans hi'.2.2.1 hij, hjr⟩
  have h1 := S.cone_up hr₀ Y y i hi j hj hij
  have h3 := S.cone_up hr₀ Y y' i hi' j hj' hij
  have h2 : (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y j, hj⟩ ⟨.cone Y y' j, hj'⟩ ≤ 1 := by
    by_cases hyy : y = y'
    · subst hyy; rw [SimpleGraph.dist_self]; exact Nat.zero_le _
    · exact S.coneOff_d_le_adj hr₀ (a := ⟨.cone Y y j, hj⟩) (b := ⟨.cone Y y' j, hj'⟩)
        (by exact ⟨rfl, Or.inr ⟨rfl, hyy, hd⟩⟩)
  have t1 := hc.dist_triangle (u := (⟨.cone Y y i, hi⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨.cone Y y j, hj⟩) (w := ⟨.cone Y y' i, hi'⟩)
  have t2 := hc.dist_triangle (u := (⟨.cone Y y j, hj⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨.cone Y y' j, hj'⟩) (w := ⟨.cone Y y' i, hi'⟩)
  have e : (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y' j, hj'⟩ ⟨.cone Y y' i, hi'⟩ =
      (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y' i, hi'⟩ ⟨.cone Y y' j, hj'⟩ := SimpleGraph.dist_comm
  omega

/-- Along a walk that avoids base points and apices and stays at levels at most `J`, the foot moves
by at most `2 ^ J` per step. -/
theorem foot_walk_le {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (J : ℕ) {u v : {v // S.CVvalid x₀ Rel r₀ v}}
    (p : (S.coneGraph x₀ Rel r₀).Walk u v)
    (hp : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 ∧ S.lvl r₀ w.1 ≤ J ∧ ¬ S.isApex w.1) :
    S.d (S.foot x₀ u.1) (S.foot x₀ v.1) ≤ 2 ^ J * p.length := by
  induction p with
  | nil => simp [S.d_self]
  | cons h p ih =>
    rename_i a b c
    have hb := hp b (by simp [SimpleGraph.Walk.support_cons])
    have ha := hp a (by simp)
    have ih' := ih (fun w hw => hp w (by simp [SimpleGraph.Walk.support_cons, hw]))
    have step : S.d (S.foot x₀ a.1) (S.foot x₀ b.1) ≤ 2 ^ J := by
      obtain ⟨-, h⟩ := h
      obtain ⟨a, ha'⟩ := a
      obtain ⟨b, hb'⟩ := b
      have pw : ∀ i, i ≤ J → 2 ^ i ≤ 2 ^ J := fun i hi => Nat.pow_le_pow_right (by norm_num) hi
      cases a <;> cases b <;> simp only [lvl, isApex] at ha hb <;> try omega
      all_goals try exact absurd trivial ha.2.2
      all_goals try exact absurd trivial hb.2.2
      rename_i Y y i Y' y' i'
      rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -, hd⟩⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -, hd⟩⟩
      · simp [foot, S.d_self]
      · exact le_trans hd (pw _ ha.2.1)
      · simp [foot, S.d_self]
      · rw [S.d_comm]; exact le_trans hd (pw _ hb.2.1)
    have t := S.d_tri (S.foot x₀ a.1) (S.foot x₀ b.1) (S.foot x₀ c.1)
    rw [SimpleGraph.Walk.length_cons, Nat.mul_succ]
    omega

/-- A walk that avoids base points and apices, stays at levels at most `J` and reaches level `J` has
length at least `d / 2 ^ J` and at least `(J - i) + (J - i')`, where `i`, `i'` are the levels of its
ends and `d` is the distance of their feet. -/
private theorem horoball_lower {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (J : ℕ)
    {u v : {v // S.CVvalid x₀ Rel r₀ v}} (p : (S.coneGraph x₀ Rel r₀).Walk u v)
    (hp : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 ∧ S.lvl r₀ w.1 ≤ J ∧ ¬ S.isApex w.1)
    (w : {v // S.CVvalid x₀ Rel r₀ v}) (hw : w ∈ p.support) (hwJ : S.lvl r₀ w.1 = J) :
    S.d (S.foot x₀ u.1) (S.foot x₀ v.1) ≤ 2 ^ J * p.length ∧
      (J - S.lvl r₀ u.1) + (J - S.lvl r₀ v.1) ≤ p.length := by
  classical
  refine ⟨S.foot_walk_le J p hp, ?_⟩
  have hsplit := p.take_spec hw
  have hlen : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hsplit]
  have h1 := S.lvl_walk (p.takeUntil w hw)
  have h2 := S.lvl_walk (p.dropUntil w hw)
  rw [hwJ] at h1 h2
  omega

private theorem lvl_le {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (w : {v // S.CVvalid x₀ Rel r₀ v}) :
    S.lvl r₀ w.1 ≤ r₀ + 1 := by
  obtain ⟨w, hw⟩ := w
  cases w with
  | base _ => simp [lvl]
  | cone _ _ i => have := hw.2.2.2; simp only [lvl]; omega
  | apex _ => simp [lvl]

/-- If a walk of length `L` avoids base points and apices, the feet of its ends, at levels `i` and
`i'`, are at distance at most `L · 2 ^ ((L + i + i') / 2)`. -/
private theorem excursion_bound {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}
    {u v : {v // S.CVvalid x₀ Rel r₀ v}} (p : (S.coneGraph x₀ Rel r₀).Walk u v)
    (hp : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 ∧ ¬ S.isApex w.1) :
    S.d (S.foot x₀ u.1) (S.foot x₀ v.1) ≤
      p.length * 2 ^ ((p.length + S.lvl r₀ u.1 + S.lvl r₀ v.1) / 2) := by
  classical
  let P : ℕ → Prop := fun j => ∃ w ∈ p.support, S.lvl r₀ w.1 = j
  have Pu : P (S.lvl r₀ u.1) := ⟨u, p.start_mem_support, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Nat.findGreatest P (r₀ + 1) := ⟨_, rfl⟩
  have hPJ : P J := hJ ▸ Nat.findGreatest_spec (S.lvl_le u) Pu
  have hle : ∀ w ∈ p.support, S.lvl r₀ w.1 ≤ J := fun w hw =>
    hJ ▸ Nat.le_findGreatest (S.lvl_le w) ⟨w, hw, rfl⟩
  obtain ⟨w, hw, hwJ⟩ := hPJ
  obtain ⟨h1, h2⟩ := S.horoball_lower J p
    (fun w' hw' => ⟨(hp w' hw').1, hle w' hw', (hp w' hw').2⟩) w hw hwJ
  have hu := hle u p.start_mem_support
  have hv := hle v p.end_mem_support
  have hJL : J ≤ (p.length + S.lvl r₀ u.1 + S.lvl r₀ v.1) / 2 := by omega
  calc S.d (S.foot x₀ u.1) (S.foot x₀ v.1) ≤ 2 ^ J * p.length := h1
    _ = p.length * 2 ^ J := Nat.mul_comm _ _
    _ ≤ p.length * 2 ^ ((p.length + S.lvl r₀ u.1 + S.lvl r₀ v.1) / 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hJL)

/-- **Exact rotation near the apex** (axiom (R1) of Coulon, Definition 3.1): if `r₀ ≥ 1`, `g ⟨R⟩ x₀`
is one of the axes of the cone-off, `k ≤ ρ d(x₀, Rᵏ x₀)` for every `k : ℕ`, and
`4 (r₀ + 1) 2 ^ r₀ ρ < n`, then for `m : ℤ` with `m ≠ 0` the element `g R^(n m) g⁻¹` moves every
vertex `x` with `5 d(c, x) ≤ r₀` by exactly `2 d(c, x)`, where `c` is the apex of the axis
`g ⟨R⟩ x₀`. -/
theorem rotation_exact {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (g R : Γ) {ρ n : ℕ}
    (hgap : ∀ k : ℕ, k ≤ ρ * S.d x₀ (S.act (R ^ k) x₀))
    (hY : S.CVvalid x₀ Rel r₀ (.apex (S.act g '' S.axisOf x₀ R)))
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (m : ℤ) (hm : m ≠ 0)
    (x : {v // S.CVvalid x₀ Rel r₀ v})
    (hx : 5 * (S.coneGraph x₀ Rel r₀).dist ⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ x ≤ r₀) :
    (S.coneGraph x₀ Rel r₀).dist x (S.CVactV (g * R ^ ((n : ℤ) * m) * g⁻¹) x) =
      2 * (S.coneGraph x₀ Rel r₀).dist ⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ x := by
  classical
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  set c : {v // S.CVvalid x₀ Rel r₀ v} := ⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ with hcdef
  set r := g * R ^ ((n : ℤ) * m) * g⁻¹ with hrdef
  change 5 * (S.coneGraph x₀ Rel r₀).dist c x ≤ r₀ at hx
  change (S.coneGraph x₀ Rel r₀).dist x (S.CVactV r x) = 2 * (S.coneGraph x₀ Rel r₀).dist c x
  have fix : S.CVactV r c = c := S.rot_fix_apex g R ((n : ℤ) * m) hY
  have hcrx : (S.coneGraph x₀ Rel r₀).dist c (S.CVactV r x) =
      (S.coneGraph x₀ Rel r₀).dist c x := by
    have := (S.coneOff x₀ Rel r₀ hr₀).act_iso r c x
    change (S.coneGraph x₀ Rel r₀).dist (S.CVactV r c) (S.CVactV r x) = _ at this
    rwa [fix] at this
  apply le_antisymm
  · have t := hc.dist_triangle (u := x) (v := c) (w := S.CVactV r x)
    have e := (SimpleGraph.dist_comm : (S.coneGraph x₀ Rel r₀).dist x c = _)
    omega
  · -- lower bound
    obtain ⟨hxY, hxl⟩ := S.near_apex hr₀ hY x
      (by change (S.coneGraph x₀ Rel r₀).dist c x < r₀ + 1; omega)
    change r₀ + 1 ≤ S.lvl r₀ x.1 + (S.coneGraph x₀ Rel r₀).dist c x at hxl
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x (S.CVactV r x)
    rw [← hp]
    by_cases hcp : c ∈ p.support
    · have h1 := SimpleGraph.dist_le (p.takeUntil c hcp)
      have h2 := SimpleGraph.dist_le (p.dropUntil c hcp)
      have hlen : (p.takeUntil c hcp).length + (p.dropUntil c hcp).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, p.take_spec hcp]
      have e := (SimpleGraph.dist_comm : (S.coneGraph x₀ Rel r₀).dist x c = _)
      omega
    · by_contra hlt
      push Not at hlt
      by_cases hb : ∃ w ∈ p.support, S.lvl r₀ w.1 = 0
      · obtain ⟨w, hw, hw0⟩ := hb
        have hsplit := S.lvl_split p w hw hw0
        have hrl : S.lvl r₀ (S.CVactV r x).1 = S.lvl r₀ x.1 := by
          obtain ⟨xr, hxv⟩ := x
          cases xr <;> rfl
        omega
      · push Not at hb
        have hpl : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 := fun w hw =>
          Nat.one_le_iff_ne_zero.2 (hb w hw)
        have hp' := S.walk_in_cone hY p hxY hpl hcp
        -- `x` is a cone vertex of the axis
        obtain ⟨xr, hxv⟩ := x
        cases xr with
        | base u => simp [coneOf] at hxY
        | apex Y'' =>
          exfalso
          simp only [coneOf, Option.some.injEq] at hxY
          have : (⟨.apex Y'', hxv⟩ : {v // S.CVvalid x₀ Rel r₀ v}) = c := by
            apply Subtype.ext; change CVraw.apex Y'' = _; rw [hxY]
          exact hcp (this ▸ p.start_mem_support)
        | cone Yx yx ix =>
          simp only [coneOf, Option.some.injEq] at hxY
          subst hxY
          obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hxv.2.1
          beta_reduce at hxl hx hlt hp' p hcp ⊢
          have hd := S.apex_cone_dist hr₀ _ _ ix hxv hY
          change (S.coneGraph x₀ Rel r₀).dist c _ = _ at hd
          change p.length < 2 * (S.coneGraph x₀ Rel r₀).dist c _ at hlt
          have hexc := S.excursion_bound p hp'
          change S.d (S.act g (S.act (R ^ j) x₀))
            (S.foot x₀ (S.CVact r (CVraw.cone (S.act g '' S.axisOf x₀ R)
              (S.act g (S.act (R ^ j) x₀)) ix))) ≤ _ at hexc
          have hfoot : S.foot x₀ (S.CVact r (CVraw.cone (S.act g '' S.axisOf x₀ R)
              (S.act g (S.act (R ^ j) x₀)) ix)) = S.act r (S.act g (S.act (R ^ j) x₀)) := rfl
          rw [hfoot, S.rot_foot_dist] at hexc
          have hl1 : S.lvl r₀ (CVraw.cone (S.act g '' S.axisOf x₀ R)
              (S.act g (S.act (R ^ j) x₀)) ix) = ix := rfl
          have hl2 : S.lvl r₀ (S.CVact r (CVraw.cone (S.act g '' S.axisOf x₀ R)
              (S.act g (S.act (R ^ j) x₀)) ix)) = ix := rfl
          change _ ≤ p.length * 2 ^ ((p.length + ix + ix) / 2) at hexc
          have hix := hxv.2.2.2
          have hgi := S.gap_int hgap ((n : ℤ) * m)
          have hnm : n ≤ ((n : ℤ) * m).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hm)
          -- the walk is short, so its excursion bound is small
          have hL : p.length < 2 * (r₀ + 1 - ix) := by rw [← hd]; exact hlt
          have hexp : (p.length + ix + ix) / 2 ≤ r₀ + 1 := by omega
          have hpow : 2 ^ ((p.length + ix + ix) / 2) ≤ 2 ^ (r₀ + 1) :=
            Nat.pow_le_pow_right (by norm_num) hexp
          have hb1 : p.length * 2 ^ ((p.length + ix + ix) / 2) ≤ (2 * (r₀ + 1)) * 2 ^ (r₀ + 1) :=
            Nat.mul_le_mul (by omega) hpow
          set Dd := S.d x₀ (S.act (R ^ ((n : ℤ) * m)) x₀)
          have h2 : ρ * Dd ≤ ρ * ((2 * (r₀ + 1)) * 2 ^ (r₀ + 1)) :=
            Nat.mul_le_mul_left _ (le_trans hexc hb1)
          have e2 : ρ * ((2 * (r₀ + 1)) * 2 ^ (r₀ + 1)) = 4 * (r₀ + 1) * 2 ^ r₀ * ρ := by
            rw [pow_succ]; ring
          omega

end GSpace

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)
variable {S} {Y : Set S.V} {Q : ℕ}

/-- A cone point at level `i` above `y` is within `i + d(y, u) + 1` of the base point `u`. -/
theorem cd_cone_base {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Y : Set S.V} {y : S.V}
    {i : ℕ} (h : S.CVvalid x₀ Rel r₀ (.cone Y y i)) (u : S.V) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, h⟩ ⟨.base u, trivial⟩ ≤ i + S.d y u + 1 := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have t := hc.dist_triangle (u := (⟨.cone Y y i, h⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨.base y, trivial⟩) (w := ⟨.base u, trivial⟩)
  have h1 := S.coneOff_d_cone_base hr₀ Y y i h
  change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at h1
  have h2 := cd_base (x₀ := x₀) (Rel := Rel) hr₀ y u
  omega

/-- Two points at level `i` of a cone above points at distance at most `2 ^ (i + t)` are within
`2 t + 1` of each other. -/
theorem cd_cone_cone {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Y : Set S.V} {y y' : S.V}
    {i : ℕ} (h : S.CVvalid x₀ Rel r₀ (.cone Y y i)) (h' : S.CVvalid x₀ Rel r₀ (.cone Y y' i))
    (t : ℕ) (hd : S.d y y' ≤ 2 ^ (i + t)) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, h⟩ ⟨.cone Y y' i, h'⟩ ≤ 2 * t + 1 := by
  by_cases hle : i + t ≤ r₀
  · have := S.cone_shortcut hr₀ Y y y' i (i + t) h h' (by omega) hle hd
    omega
  · have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
    have hY : S.CVvalid x₀ Rel r₀ (.apex Y) := h.1
    have h1 := S.apex_cone_dist hr₀ Y y i h hY
    have h2 := S.apex_cone_dist hr₀ Y y' i h' hY
    have e : (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, h⟩ ⟨.apex Y, hY⟩ =
        (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ ⟨.cone Y y i, h⟩ := SimpleGraph.dist_comm
    have tr := hc.dist_triangle (u := (⟨.cone Y y i, h⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := ⟨.apex Y, hY⟩) (w := ⟨.cone Y y' i, h'⟩)
    omega

end GSpace

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ Q B i₀ : ℕ}

/-- Given a walk from a non-base vertex to a base point, there is a walk with the same ends and
length using only vertices of the given walk, formed by a walk without base points, a step to a base
point and a walk between base points. -/
theorem first_base {y : S.V} {a c : {v // S.CVvalid x₀ Rel r₀ v}}
    (p : (S.coneGraph x₀ Rel r₀).Walk a c) (hc : c = ⟨.base y, trivial⟩)
    (ha : 1 ≤ S.lvl r₀ a.1) :
    ∃ (b : {v // S.CVvalid x₀ Rel r₀ v}) (w : S.V) (q₁ : (S.coneGraph x₀ Rel r₀).Walk a b)
      (q₂ : (S.coneGraph x₀ Rel r₀).Walk ⟨.base w, trivial⟩ ⟨.base y, trivial⟩),
      (S.coneGraph x₀ Rel r₀).Adj b ⟨.base w, trivial⟩ ∧ (∀ v ∈ q₁.support, 1 ≤ S.lvl r₀ v.1) ∧
      q₁.length + 1 + q₂.length = p.length ∧ q₁.support ⊆ p.support ∧ q₂.support ⊆ p.support := by
  induction p with
  | nil => subst hc; change 1 ≤ 0 at ha; omega
  | cons h p ih =>
    rename_i a b c
    by_cases hb : 1 ≤ S.lvl r₀ b.1
    · obtain ⟨b', w, q₁, q₂, h1, h2, h3, h4, h5⟩ := ih hc hb
      refine ⟨b', w, .cons h q₁, q₂, h1, ?_, by simp; omega, ?_, ?_⟩
      · intro v hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ha
        · exact h2 v hv
      · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
        exact List.cons_subset_cons _ h4
      · rw [SimpleGraph.Walk.support_cons]
        exact List.subset_cons_of_subset _ h5
    · obtain ⟨br, hbv⟩ := b
      cases br with
      | cone _ _ i => exact absurd hbv.2.2.1 hb
      | apex _ => exact absurd (by change 1 ≤ r₀ + 1; omega) hb
      | base w =>
        subst hc
        refine ⟨a, w, .nil, p, h, ?_, by simp; omega, by simp, ?_⟩
        · intro v hv
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          subst hv; exact ha
        · rw [SimpleGraph.Walk.support_cons]
          exact List.subset_cons_of_subset _ (List.Subset.refl _)

/-- A vertex adjacent to a base point `u` that is not a base point is a cone point above `u` at
level `1`. -/
theorem adj_base {u : S.V} {b : {v // S.CVvalid x₀ Rel r₀ v}}
    (h : (S.coneGraph x₀ Rel r₀).Adj ⟨.base u, trivial⟩ b) (hb : 1 ≤ S.lvl r₀ b.1) :
    ∃ Y, b.1 = .cone Y u 1 := by
  obtain ⟨-, h⟩ := h
  obtain ⟨br, hbv⟩ := b
  cases br with
  | base _ => change 1 ≤ 0 at hb; omega
  | apex _ => rcases h with h | h <;> exact h.elim
  | cone Y y i =>
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨Y, rfl⟩
    · exact h.elim

end GSpace

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ : ℕ}

/-- **Pieces of a walk in the cone-off**: a walk of length `ℓ` between base points `x` and `y` gives
a sequence of at most `ℓ` steps from `x` to `y`, each between two points at distance at most `1` or
between two points of one axis. -/
theorem walk_pieces (hr₀ : 1 ≤ r₀) : ∀ (ℓ : ℕ) (x y : S.V)
    (p : (S.coneGraph x₀ Rel r₀).Walk ⟨.base x, trivial⟩ ⟨.base y, trivial⟩), p.length = ℓ →
    ∃ (k : ℕ) (e : ℕ → S.V), k ≤ ℓ ∧ e 0 = x ∧ e k = y ∧ ∀ j < k,
      S.d (e j) (e (j + 1)) ≤ 1 ∨ ∃ Y ∈ S.axes x₀ Rel, e j ∈ Y ∧ e (j + 1) ∈ Y := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro x y p hp
    cases p with
    | nil => exact ⟨0, fun _ => x, by omega, rfl, rfl, by omega⟩
    | cons h p' =>
      rename_i b
      rw [SimpleGraph.Walk.length_cons] at hp
      by_cases hb : 1 ≤ S.lvl r₀ b.1
      · obtain ⟨c, w, q₁, q₂, h1, h2, h3, h4, h5⟩ := first_base p' rfl hb
        obtain ⟨k, e, hk, he0, hek, hpc⟩ := ih q₂.length (by omega) w y q₂ rfl
        obtain ⟨Y, hbY⟩ := adj_base h hb
        obtain ⟨Y', hcY⟩ := adj_base h1.symm (h2 _ q₁.end_mem_support)
        have hco := S.coneOf_walk q₁ h2
        obtain ⟨br, hbv⟩ := b
        obtain ⟨cr, hcv⟩ := c
        change br = _ at hbY
        change cr = _ at hcY
        subst hbY hcY
        simp only [coneOf, Option.some.injEq] at hco
        subst hco
        refine ⟨k + 1, fun j => if j = 0 then x else e (j - 1), by omega, by simp,
          by simp [hek], ?_⟩
        intro j hj
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          right
          refine ⟨Y, hbv.1, by simpa using hbv.2.1, ?_⟩
          simp only [Nat.zero_add, one_ne_zero, ite_false, Nat.sub_self, he0]
          exact hcv.2.1
        · have hj0 : j ≠ 0 := by omega
          have e1 : (if j = 0 then x else e (j - 1)) = e (j - 1) := by simp [hj0]
          have e2 : (if j + 1 = 0 then x else e (j + 1 - 1)) = e (j - 1 + 1) := by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
            congr 1; omega
          simp only [e1, e2]
          exact hpc (j - 1) (by omega)
      · obtain ⟨br, hbv⟩ := b
        cases br with
        | cone _ _ i => exact absurd hbv.2.2.1 hb
        | apex _ => exact absurd (by change 1 ≤ r₀ + 1; omega) hb
        | base w =>
          have hxw : S.d x w ≤ 1 := by
            obtain ⟨-, h⟩ := h
            rcases h with h | h
            · exact h
            · rw [S.d_comm]; exact h
          obtain ⟨k, e, hk, he0, hek, hpc⟩ := ih p'.length (by omega) w y p' rfl
          refine ⟨k + 1, fun j => if j = 0 then x else e (j - 1), by omega, by simp,
            by simp [hek], ?_⟩
          intro j hj
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0
            left
            simp only [Nat.zero_add, one_ne_zero, ite_false, Nat.sub_self, he0, ite_true]
            exact hxw
          · have hj0 : j ≠ 0 := by omega
            have e1 : (if j = 0 then x else e (j - 1)) = e (j - 1) := by simp [hj0]
            have e2 : (if j + 1 = 0 then x else e (j + 1 - 1)) = e (j - 1 + 1) := by
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
              congr 1; omega
            simp only [e1, e2]
            exact hpc (j - 1) (by omega)

end GSpace

section Feet
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V}

/-- Along a walk that stays at levels at most `J ≤ r₀`, the foot moves by at most `2 ^ J` per
step. -/
private theorem foot_walk_any {Rel : Set Γ} {r₀ : ℕ} (J : ℕ) (hJ : J ≤ r₀)
    {u v : {v // S.CVvalid x₀ Rel r₀ v}} (p : (S.coneGraph x₀ Rel r₀).Walk u v)
    (hp : ∀ w ∈ p.support, S.lvl r₀ w.1 ≤ J) :
    S.d (S.foot x₀ u.1) (S.foot x₀ v.1) ≤ 2 ^ J * p.length := by
  induction p with
  | nil => simp [S.d_self]
  | cons h p ih =>
    rename_i a b c
    have hb := hp b (by simp [SimpleGraph.Walk.support_cons])
    have ha := hp a (by simp)
    have ih' := ih (fun w hw => hp w (by simp [SimpleGraph.Walk.support_cons, hw]))
    have step : S.d (S.foot x₀ a.1) (S.foot x₀ b.1) ≤ 2 ^ J := by
      obtain ⟨-, h⟩ := h
      obtain ⟨a, ha'⟩ := a
      obtain ⟨b, hb'⟩ := b
      have pw : ∀ i, i ≤ J → 2 ^ i ≤ 2 ^ J := fun i hi => Nat.pow_le_pow_right (by norm_num) hi
      have p0 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
      cases a <;> cases b <;> simp only [GSpace.lvl, GSpace.foot] at ha hb ⊢ <;>
        rcases h with h | h <;> simp only [GSpace.CVadj₀] at h <;> try omega
      · rw [S.d_comm]; omega
      · rw [h.1, S.d_self]; omega
      · rw [h.1, S.d_self]; omega
      · obtain ⟨-, h | h⟩ := h
        · rw [h.1, S.d_self]; omega
        · exact le_trans h.2.2 (pw _ ha)
      · obtain ⟨-, h | h⟩ := h
        · rw [h.1, S.d_self]; omega
        · rw [S.d_comm]; exact le_trans h.2.2 (pw _ hb)
    have t := S.d_tri (S.foot x₀ a.1) (S.foot x₀ b.1) (S.foot x₀ c.1)
    rw [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- **Feet move little**: if `2 L ≤ r₀`, an element that moves a vertex of level at most `L` by at
most `L` in the cone-off moves its foot by at most `2 ^ (2 L) L`. -/
theorem foot_disp {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (L : ℕ) (hL : 2 * L ≤ r₀) (g : Γ)
    (x : {v // S.CVvalid x₀ Rel r₀ v}) (hx : S.lvl r₀ x.1 ≤ L)
    (hg : (S.coneGraph x₀ Rel r₀).dist x (S.CVactV g x) ≤ L) :
    S.d (S.foot x₀ x.1) (S.act g (S.foot x₀ x.1)) ≤ 2 ^ (2 * L) * L := by
  classical
  obtain ⟨p, hp⟩ := (S.coneGraph_connected hr₀).exists_walk_length_eq_dist x (S.CVactV g x)
  have hall : ∀ w ∈ p.support, S.lvl r₀ w.1 ≤ 2 * L := by
    intro w hw
    have h1 := (S.lvl_walk (p.takeUntil w hw)).2
    have h2 : (p.takeUntil w hw).length ≤ p.length := by
      have := congrArg SimpleGraph.Walk.length (p.take_spec hw)
      rw [SimpleGraph.Walk.length_append] at this; omega
    omega
  have h := foot_walk_any (2 * L) hL p hall
  have hf : S.foot x₀ (S.CVactV g x).1 = S.act g (S.foot x₀ x.1) := by
    obtain ⟨xr, hxv⟩ := x
    cases xr with
    | base u => rfl
    | cone Y y i => rfl
    | apex Y => simp only [GSpace.lvl] at hx; omega
  rw [hf] at h
  exact le_trans h (Nat.mul_le_mul_left _ (by omega))

/-- The distance from a vertex of level at most `r₀` to its foot is at most its level. -/
theorem foot_near {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (x : {v // S.CVvalid x₀ Rel r₀ v})
    (hx : S.lvl r₀ x.1 ≤ r₀) :
    (S.coneGraph x₀ Rel r₀).dist x ⟨.base (S.foot x₀ x.1), trivial⟩ ≤ S.lvl r₀ x.1 := by
  obtain ⟨xr, hxv⟩ := x
  cases xr with
  | base u => exact le_of_eq SimpleGraph.dist_self
  | cone Y y i => exact S.coneOff_d_cone_base hr₀ Y y i hxv
  | apex Y => simp only [GSpace.lvl] at hx; omega

/-- The distance between two vertices of level at most `r₀` is at most the distance of their feet
plus their levels plus `1`. -/
theorem dist_le_foot {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (x y : {v // S.CVvalid x₀ Rel r₀ v})
    (hx : S.lvl r₀ x.1 ≤ r₀) (hy : S.lvl r₀ y.1 ≤ r₀) :
    (S.coneGraph x₀ Rel r₀).dist x y ≤
      S.d (S.foot x₀ x.1) (S.foot x₀ y.1) + S.lvl r₀ x.1 + S.lvl r₀ y.1 + 1 := by
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have t1 := hc.dist_triangle (u := x) (v := ⟨.base (S.foot x₀ x.1), trivial⟩) (w := y)
  have t2 := hc.dist_triangle
    (u := (⟨.base (S.foot x₀ x.1), trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨.base (S.foot x₀ y.1), trivial⟩) (w := y)
  have h1 := foot_near hr₀ x hx
  have h2 := foot_near hr₀ y hy
  have h3 := S.cd_base (x₀ := x₀) (Rel := Rel) hr₀ (S.foot x₀ x.1) (S.foot x₀ y.1)
  have c := SimpleGraph.dist_comm (G := S.coneGraph x₀ Rel r₀) (u := y)
    (v := ⟨.base (S.foot x₀ y.1), trivial⟩)
  omega

/-- An element that moves a vertex of level more than `L` by at most `L` in the cone-off stabilises
the axis below it. -/
theorem high_stab {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (L : ℕ) (g : Γ)
    (x : {v // S.CVvalid x₀ Rel r₀ v}) (hx : L < S.lvl r₀ x.1)
    (hg : (S.coneGraph x₀ Rel r₀).dist x (S.CVactV g x) ≤ L) :
    ∃ Y, ∃ _hY : S.CVvalid x₀ Rel r₀ (.apex Y), S.coneOf x.1 = some Y ∧ S.act g '' Y = Y := by
  obtain ⟨p, hp⟩ := (S.coneGraph_connected hr₀).exists_walk_length_eq_dist x (S.CVactV g x)
  have hall : ∀ w ∈ p.support, 1 ≤ S.lvl r₀ w.1 := by
    intro w hw
    have := S.lvl_support p w hw
    omega
  have hco := S.coneOf_walk p hall
  obtain ⟨xr, hxv⟩ := x
  cases xr with
  | base u => simp [GSpace.lvl] at hx
  | cone Y y i =>
    refine ⟨Y, hxv.1, rfl, ?_⟩
    change some Y = some (S.act g '' Y) at hco
    injection hco with h; exact h.symm
  | apex Y =>
    refine ⟨Y, hxv, rfl, ?_⟩
    change some Y = some (S.act g '' Y) at hco
    injection hco with h; exact h.symm

end Feet

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V}

/-- The vertices `g 0, …, g ℓ` form a geodesic of the cone-off. -/
def GeoSeq (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (r₀ : ℕ)
    (g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}) (ℓ : ℕ) : Prop :=
  ∀ s t, s ≤ t → t ≤ ℓ → (S.coneGraph x₀ Rel r₀).dist (g s) (g t) = t - s

/-- Any two vertices of the cone-off are joined by a geodesic. -/
theorem exists_geoSeq {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (a b : {v // S.CVvalid x₀ Rel r₀ v}) :
    ∃ g, S.GeoSeq x₀ Rel r₀ g ((S.coneGraph x₀ Rel r₀).dist a b) ∧ g 0 = a ∧
      g ((S.coneGraph x₀ Rel r₀).dist a b) = b := by
  obtain ⟨p, h1, h2, h3⟩ := PGSpace.exists_geo (X := S.coneOff x₀ Rel r₀ hr₀) a b
  exact ⟨p, h1, h2, (S.coneGraph_connected hr₀).dist_eq_zero_iff.1 h3⟩

end GSpace

section Apices
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V}

/-- An element that moves an apex by less than `2 (r₀ + 1)` fixes it. -/
theorem apex_fixed {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (g : Γ)
    (v : {v // S.CVvalid x₀ Rel r₀ v}) (hv : ∃ Y, v.1 = .apex Y)
    (hlt : (S.coneGraph x₀ Rel r₀).dist v (S.CVactV g v) < 2 * (r₀ + 1)) : S.CVactV g v = v := by
  by_contra hne
  obtain ⟨Y, hY⟩ := hv
  obtain ⟨vr, hvv⟩ := v
  change vr = _ at hY
  subst hY
  have h1 : S.CVvalid x₀ Rel r₀ (.apex (S.act g '' Y)) := S.CVact_valid g _ hvv
  have := S.apex_sep hr₀ hvv h1 (fun h => hne (Subtype.ext (congrArg GSpace.CVraw.apex h.symm)))
  change (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hvv⟩ ⟨.apex (S.act g '' Y), _⟩ < _ at hlt
  omega

/-- Two different apices are at distance at least `2 (r₀ + 1)`. -/
theorem apex_dist {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (v w : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : ∃ Y, v.1 = .apex Y) (hw : ∃ Y, w.1 = .apex Y) (hvw : v ≠ w) :
    2 * (r₀ + 1) ≤ (S.coneGraph x₀ Rel r₀).dist v w := by
  obtain ⟨Y, hY⟩ := hv
  obtain ⟨vr, hvv⟩ := v
  change vr = _ at hY
  subst hY
  obtain ⟨Y', hY'⟩ := hw
  obtain ⟨wr, hwv⟩ := w
  change wr = _ at hY'
  subst hY'
  exact S.apex_sep hr₀ hvv hwv (fun h => hvw (by subst h; rfl))

/-- An apex is within `r₀ + 1` of the points of its cone and of its axis. -/
theorem apex_near {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Y : Set S.V}
    (hY : S.CVvalid x₀ Rel r₀ (.apex Y)) (y : {v // S.CVvalid x₀ Rel r₀ v})
    (hy : S.coneOf y.1 = some Y ∨ ∃ u ∈ Y, y.1 = .base u) :
    (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hY⟩ y ≤ r₀ + 1 := by
  obtain ⟨yr, hyv⟩ := y
  cases yr with
  | base u =>
    rcases hy with h | ⟨u', hu', h⟩
    · simp [GSpace.coneOf] at h
    · change GSpace.CVraw.base u = GSpace.CVraw.base u' at h
      injection h with h
      subst h
      have hv1 : S.CVvalid x₀ Rel r₀ (.cone Y u 1) := ⟨hY, hu', le_rfl, hr₀⟩
      have h1 := S.apex_cone_dist hr₀ Y u 1 hv1 hY
      have h2 := S.coneOff_d_cone_base hr₀ Y u 1 hv1
      change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ 1 at h2
      have t := (S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀).dist_triangle
        (u := (⟨.apex Y, hY⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := ⟨.cone Y u 1, hv1⟩)
        (w := ⟨.base u, hyv⟩)
      omega
  | cone Y' y' i =>
    rcases hy with h | ⟨u', hu', h⟩
    · change some Y' = some Y at h
      injection h with h
      subst h
      have h1 := S.apex_cone_dist hr₀ Y' y' i hyv hY
      omega
    · cases h
  | apex Y' =>
    rcases hy with h | ⟨u', hu', h⟩
    · change some Y' = some Y at h
      injection h with h
      subst h
      exact le_trans (le_of_eq SimpleGraph.dist_self) (Nat.zero_le _)
    · cases h

end Apices

end MathlibExt.GroupTheory.SmallCancellation.Internal
