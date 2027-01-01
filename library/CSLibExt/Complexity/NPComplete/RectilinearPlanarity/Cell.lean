/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Course
import Mathlib.Tactic.Abel

/-!
# Internal faces of the signed mesh

In a balanced mesh, the two headings at each corner of a mesh square
share the vertex offset, so the corner turn is one. Each link has at
most two bends, and zero circulation gives total rotation four.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

namespace Mesh

/-- Start a square at its southwest corner and follow its four routes. -/
def cell (q : Link → ℤ) (x y : ℕ) : List Step :=
  (route q (east x y)).walk ++ (route q (north (x + 1) y)).walk ++
    (route q (east x (y + 1))).back.walk ++ (route q (north x y)).back.walk

variable {q : Link → ℤ} {m : Mesh} {x y : ℕ}

private theorem four_simple {a b c d : Link} {p r s t : ℕ × ℕ}
    (hp : [p, r, s, t].Nodup) (ha : [a, b, c, d].Nodup) :
    ((node p :: (route q a).bends) ++ (node r :: (route q b).bends) ++
      (node s :: (route q c).bends) ++ (node t :: (route q d).bends)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
    and_true] at hp ha
  have hdis (e f : Link) (h : e ≠ f) (v) (hv : v ∈ (route q e).bends)
      (w) (hw : w ∈ (route q f).bends) : v ≠ w := by
    obtain ⟨i, rfl⟩ := route_mem hv
    obtain ⟨j, rfl⟩ := route_mem hw
    simp [h]
  have hn (u : ℕ × ℕ) (e : Link) : node u ∉ (route q e).bends := by
    intro h
    obtain ⟨_, he⟩ := route_mem h
    exact node_ne_joint he
  simp only [List.nodup_append, List.nodup_cons, route_nodup, hn, not_false_eq_true,
    List.forall_mem_append, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals grind [node_eq]

private theorem simple (b : m.Balanced q) (hx : x < m.w) (hy : y < m.h) :
    (bases (cell q x y)).Nodup := by
  have h₁ : |(route q (east x (y + 1))).t| ≤ 2 :=
    b.small _ (mem_east.mpr ⟨hx, hy⟩)
  have h₂ : |(route q (north x y)).t| ≤ 2 :=
    b.small _ (mem_north.mpr ⟨hx.le, hy⟩)
  have he : ∀ l r, bases (l ++ r) = bases l ++ bases r := by simp [bases]
  simp only [cell, he, Course.bases_walk]
  have h₃ := Multiset.coe_eq_coe.mp (Course.back_bends h₁)
  have h₄ := Multiset.coe_eq_coe.mp (Course.back_bends h₂)
  rw [List.Perm.nodup_iff (List.Perm.append
    (List.Perm.append (List.Perm.refl _) (.cons _ h₃)) (.cons _ h₄))]
  exact four_simple (p := (x,y)) (r := (x+1,y)) (s := (x+1,y+1)) (t := (x,y+1))
    (by simp) (by simp [east, north])

private theorem ends_east (b : m.Balanced q) (hx : x < m.w) (hy : y ≤ m.h) :
    (route q (east x y)).last = offset q (x + 1, y) := by
  simp [Course.last, route, east, b.right hx hy]

private theorem ends_north (q : Link → ℤ) (x y : ℕ) :
    (route q (north x y)).last = offset q (x, y + 1) + 1 := by
  simp only [Course.last, route, offset_up, north, ↓reduceIte]
  abel

/-- A square in a balanced mesh is a simple face of rotation four. -/
theorem Balanced.square (b : m.Balanced q) (hx : x < m.w) (hy : y < m.h) :
    Face (cell q x y) ∧ rotation (cell q x y) = 4 := by
  have hs {e : Link} (he : e ∈ m.links) : |(route q e).t| ≤ 2 := b.small _ he
  have ht {e : Link} (he : e ∈ m.links) : |(route q e).back.t| ≤ 2 := by
    rw [Course.back, abs_neg]
    exact b.small _ he
  obtain ⟨t₀, r₀⟩ := Course.turns (hs (mem_east.mpr ⟨hx, hy.le⟩))
  obtain ⟨t₁, r₁⟩ := Course.turns (hs (mem_north.mpr ⟨hx, hy⟩))
  obtain ⟨t₂, r₂⟩ := Course.turns (ht (mem_east.mpr ⟨hx, hy⟩))
  obtain ⟨t₃, r₃⟩ := Course.turns (ht (mem_north.mpr ⟨hx.le, hy⟩))
  have hr : rotation (cell q x y) = 4 := by
    rw [cell, rotation_append, rotation_append, rotation_append, r₀, r₁, r₂, r₃]
    have hh := b.balance _ hx _ hy
    simp only [Course.back, route, curl, Nat.succ_eq_add_one] at hh ⊢
    omega
  refine ⟨⟨?_, simple b hx hy, .inl hr⟩, hr⟩
  rw [ends_east b hx hy.le] at t₀
  rw [ends_north] at t₁
  rw [Course.back_last] at t₂ t₃
  have hi {r : Course} : r.back.i = r.last + 2 := rfl
  rw [hi, ends_east b hx hy] at t₂
  rw [hi, ends_north] at t₃
  have he : ∀ a : Fin 4, a + 2 - 1 = a + 1 ∧
      a + 1 + 2 - 1 = a + 2 ∧ a + 1 + 2 = a - 1 := by decide
  simp only [Course.back, route, east, north, tip, Bool.false_eq_true, ↓reduceIte,
    add_zero, add_sub_cancel_right, (he _).1, (he _).2.2] at t₀ t₁ t₂ t₃
  refine ⟨(node (x, y), offset q (x,y) - 1), trace_append.mpr
    ⟨(node (x,y+1), offset q (x,y+1) + 2), trace_append.mpr
    ⟨(node (x+1,y+1), offset q (x+1,y+1) + 1), trace_append.mpr
    ⟨(node (x+1,y), offset q (x+1,y)), ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · simpa only [route, east, Bool.false_eq_true, ↓reduceIte, add_zero, tip] using t₀
  · exact t₁
  · simpa only [Course.back, route, east, Bool.false_eq_true, ↓reduceIte,
      add_zero, tip] using t₂
  · rw [show ∀ a : Fin 4, a - 1 - 1 = a + 2 by decide] at t₃
    exact t₃

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
