/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Completeness
import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.ProdSigma

/-!
# Largest empty axis-aligned rectangle inside a bounding box

For each increasing pair of event columns retain one largest consecutive active-height
gap. Compare those strip winners by their exact geometric areas. A boundary segment
supplies a zero-area fallback even when the valid outer box is itself degenerate.
-/

public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle

/-- **Strictly increasing pairs of vertical sides.** The column grid is sorted once;
there is no loop over integer coordinate magnitudes or rational denominators.

Source: event-column enumeration here. -/
@[expose] def slabs (B : Frame ℚ) (P : Finset (ℚ × ℚ)) :=
  let xs := (columns B P).sort
  (xs ×ˢ xs).filter (fun q => q.1 < q.2)

/-- **The slab list contains exactly the ordered distinct column pairs.** Different
point occurrences with the same abscissa do not give different column values.

Source: list-product membership proved here. -/
theorem mem_slabs {B P l r} : (l,r) ∈ slabs B P ↔ l ∈ columns B P ∧ r ∈ columns B P ∧ l < r := by
  simp [slabs,List.mem_product,and_assoc]

private def key (R : Frame ℚ) := -area R

/-- **Select a maximum-area gap within one vertical strip.** Only one rectangle per
column pair is carried to the final maximization, even if several gaps tie in that strip.

Source: finite selection over adjacent active heights. -/
def stripWinner (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (s : ℚ × ℚ) :=
  (strip B P s.1 s.2).minOn? key

private theorem chosen {l : List (Frame ℚ)} {r} (ret : l.minOn? key = some r) : r ∈ l := by
  by_cases h : l = []
  · simp [h] at ret
  rw [List.minOn?_eq_some_minOn h,Option.some.injEq] at ret; exact ret ▸ List.minOn_mem

private theorem improves {l : List (Frame ℚ)} {r} (m : r ∈ l) :
    ∃ q, l.minOn? key = some q ∧ area r ≤ area q := by
  have ne := List.ne_nil_of_mem m
  exact ⟨_,List.minOn?_eq_some_minOn ne,neg_le_neg_iff.mp (List.apply_minOn_le_of_mem (f := key) m)⟩

private def seed (B : Frame ℚ) : Frame ℚ :=
  if B.1.1 = B.1.2 then B else (B.1,(B.2.1,B.2.1))

private theorem seed_ok {B P} (ok : Ordered B) :
    Feasible B P (lift (seed B)) ∧ area (seed B) = 0 := by
  unfold seed; split
  next eq => simp [Feasible,lift,Ordered,Encloses,Inside,area,eq,ok.2]; grind
  next => simp [Feasible,lift,Ordered,Encloses,Inside,area,ok.1,ok.2]; grind

/-- **An exact attaining rectangle, or no answer for reversed input bounds.** For an
ordered box, including a segment or a point, the result is expressed in the original
rational coordinates. Compare its width times height, not its perimeter or count of
coordinate-grid cells. `none` denotes malformed bounds, not an obstacle on a boundary.

Source: strip solver developed here for T. M. Chan, *Faster Algorithms for Largest
Empty Rectangles and Boxes*, arXiv:2103.08043v1 (2021), §1, p. 1,
https://arxiv.org/abs/2103.08043v1 (problem statement only; the faster algorithm in that paper
is not used). -/
def largest (B : Frame ℚ) (P : Finset (ℚ × ℚ)) : Option (Frame ℚ) :=
  if B.1.1 ≤ B.1.2 ∧ B.2.1 ≤ B.2.2 then
    ((seed B)::(slabs B P).filterMap (stripWinner B P)).minOn? key
  else none

/-- **Exact acceptance, feasibility and greatest area among all real competitors.**
Emptiness is against the original points with strict inequalities on all four sides.
The reported rational rectangle attains the continuum optimum; the competitors in
`IsGreatest` need not be represented by any input coordinates.

Source: real optimality proved here using outward rounding and strip completeness. -/
theorem largest_spec (B : Frame ℚ) (P : Finset (ℚ × ℚ)) :
    ((largest B P).isSome ↔ Ordered B) ∧ ∀ R, largest B P = some R →
      Feasible B P (lift R) ∧
      IsGreatest {v | ∃ T, Feasible B P T ∧ area T = v} (area (lift R)) := by
  by_cases valid : Ordered B
  · rw [largest,ite_eq_left (show B.1.1 ≤ B.1.2 ∧ B.2.1 ≤ B.2.2 from valid)]
    let F := (slabs B P).filterMap (stripWinner B P); let ls := seed B :: F
    have ne : ls ≠ [] := List.cons_ne_nil _ _; let win := ls.minOn key ne
    have eq : ls.minOn? key = some win := List.minOn?_eq_some_minOn ne
    change ((ls.minOn? key).isSome ↔ _) ∧ ∀ R, ls.minOn? key = some R → _
    rw [eq]; refine ⟨⟨fun _ => valid,fun _ => rfl⟩,?_⟩; rintro _ h; cases h
    have m : win ∈ ls := List.minOn_mem
    have sound : Feasible B P (lift win) := by
      rcases List.mem_cons.mp m with h|h
      · rw [h]; exact (seed_ok valid).1
      · obtain ⟨⟨l,r⟩,ms,ret⟩ := List.mem_filterMap.mp h
        obtain ⟨ml,mr,lt⟩ := mem_slabs.mp ms; exact strip_sound valid ml mr lt (chosen ret)
    have maximal {q : Frame ℚ} (mq : q ∈ ls) : area q ≤ area win :=
      neg_le_neg_iff.mp (List.apply_minOn_le_of_mem (f := key) mq)
    refine ⟨sound,⟨_,sound,rfl⟩,?_⟩; rintro _ ⟨T,feas,rfl⟩
    rw [area_lift]; by_cases pos : T.1.1 < T.1.2 ∧ T.2.1 < T.2.2
    · obtain ⟨l,ml,r,mr,lt,Q,mQ,inc⟩ := strip_complete feas pos.1 pos.2
      obtain ⟨q,ret,best⟩ := improves mQ
      have mq : q ∈ ls := .tail _ (List.mem_filterMap.mpr
        ⟨(l,r),mem_slabs.mpr ⟨ml,mr,lt⟩,ret⟩)
      have le := area_mono feas.1 inc; rw [area_lift] at le
      exact le.trans (by exact_mod_cast best.trans (maximal mq))
    · have z : area T = 0 := by obtain ⟨x,y⟩ := feas.1; unfold area; grind
      have bound := maximal (q := seed B) (.head _); rw [(seed_ok (P := P) valid).2] at bound
      rw [z]; exact_mod_cast bound
  · rw [largest,ite_eq_right (show ¬(B.1.1 ≤ B.1.2 ∧ B.2.1 ≤ B.2.2) from valid)]; simp [valid]

/-- **Real area threshold decision.** A real target is met by some allowable real
rectangle exactly when the computed result meets it. A box with reversed sides admits
no such ordered rectangle at any threshold, even a nonpositive one.

Source: decision form of the proved continuum optimum. -/
theorem threshold_iff (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (k : ℝ) :
    (∃ R, largest B P = some R ∧ k ≤ area (lift R)) ↔ ∃ T, Feasible B P T ∧ k ≤ area T := by
  obtain ⟨accept,spec⟩ := largest_spec B P; constructor
  · rintro ⟨R,ret,h⟩; exact ⟨_,(spec R ret).1,h⟩
  · rintro ⟨T,ok,le⟩; have intact := ok; obtain ⟨⟨x,y⟩,⟨a,b,c,d⟩,_⟩ := ok
    have valid : Ordered B := by
      constructor
      · exact Rat.cast_le.mp (a.trans (x.trans b) : (B.1.1:ℝ) ≤ B.1.2)
      · exact Rat.cast_le.mp (c.trans (y.trans d) : (B.2.1:ℝ) ≤ B.2.2)
    obtain ⟨R,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr valid)
    exact ⟨R,ret,le.trans ((spec R ret).2.2 ⟨T,intact,rfl⟩)⟩

end Cslib.Algorithms.Lean.EmptyRectangle
