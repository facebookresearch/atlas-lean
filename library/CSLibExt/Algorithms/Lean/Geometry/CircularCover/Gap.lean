/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover
public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Lift
import Mathlib.Data.Finset.Sort

/-!
# Replay a proposed cover and locate a genuine uncovered open interval

Failure at a right-neighborhood probe does not mean that the probe itself is missing:
it might be a closed arc's final endpoint. Return the next open cell instead. Every
real point strictly inside that cell, mapped to the additive circle, is outside every
selected arc. The midpoint gives an explicit rational uncovered point.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset
variable {n : ℕ}

private def misses (A : Fin n → Arc) (S : Finset (Fin n)) (u : ℚ) :=
  0 ≤ u ∧ u < 1 ∧ ∀ i ∈ S, ¬(A i).ahead u
private instance instDecidableArcAhead (a : Arc) (u : ℚ) : Decidable (a.ahead u) := by
  unfold Arc.ahead; split <;> infer_instance
private instance instDecidableMisses (A : Fin n → Arc) (S : Finset (Fin n)) (u : ℚ) :
    Decidable (misses A S u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ i ∈ S, ¬(A i).ahead u))

private def next (E : Finset ℚ) (u : ℚ) :=
  let F := E.filter (u < ·); if h : F.Nonempty then F.min' h else 1

/-- **Find an uncovered open cell, or verify the given subfamily.** Unlike an endpoint-
only check, this detects a positive gap whose two endpoints are both covered. The result
is independent of prices and does not run the optimizer.

Source: executable gap certificate given here. -/
def gap (A : Fin n → Arc) (S : Finset (Fin n)) : Option (ℚ × ℚ) :=
  let E := grid A
  (E.sort.find? (fun u => decide (misses A S u))).map (fun u => (u,next E u))

/-- **Exact gap detection and a continuum of failure witnesses.** The check returns no
gap exactly for a cover. When it returns `(u,v)`, `0 ≤ u < v ≤ 1` and *every* real
coordinate strictly between the two, not necessarily either endpoint, is uncovered.

Source: checked certificate proved here from constant membership on an open grid cell. -/
theorem gap_spec (A : Fin n → Arc) (S : Finset (Fin n)) :
    (gap A S = none ↔ Covers A S) ∧ ∀ u v, gap A S = some (u,v) →
      0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ ∀ x : ℝ, (u : ℝ) < x → x < (v : ℝ) →
        ∀ i ∈ S, (x : AddCircle (1:ℝ)) ∉ (A i).region := by
  let E := grid A; let found := E.sort.find? (fun u => decide (misses A S u))
  have none : found = .none ↔ Covers A S := by
    rw [Covers,covered_iff]; constructor
    · intro h u m lo hi; by_contra! missing
      have mem : u ∈ E.sort := by simpa [E] using m
      have no := List.find?_eq_none.mp h u mem
      exact no (decide_eq_true (show misses A S u from ⟨lo,hi,missing⟩))
    · intro cover; apply List.find?_eq_none.mpr; intro u mem yes
      obtain ⟨lo,hi,no⟩ := of_decide_eq_true yes
      obtain ⟨i,m,ok⟩ := cover u (by simpa [E] using mem) lo hi; exact no i m ok
  have defn : gap A S = found.map (fun u => (u,next E u)) := rfl
  refine ⟨by simpa [defn] using none,?_⟩
  intro u v ret; rw [defn] at ret
  obtain ⟨z,eq,h⟩ := Option.map_eq_some_iff.mp ret
  obtain ⟨hu,hv⟩ := Prod.mk.inj h; subst u; subst v
  have bad := List.find?_some eq; obtain ⟨uz,z1,miss⟩ := of_decide_eq_true bad
  let F := E.filter (z < ·); have one : (1:ℚ) ∈ F := mem_filter.mpr ⟨by simp [E,grid],z1⟩
  have row : next E z = F.min' ⟨1,one⟩ := by
    simp [next,F,dite_eq_left (show F.Nonempty from ⟨_,one⟩)]
  let t := F.min' ⟨1,one⟩; have zt : z < t := (mem_filter.mp (F.min'_mem ⟨1,one⟩)).2
  have t1 : t ≤ 1 := min'_le F _ one
  have empty (q : ℚ) (m : q ∈ E) (lt : z < q) : t ≤ q := min'_le F _ (mem_filter.mpr ⟨m,lt⟩)
  rw [row]; refine ⟨uz,zt,t1,?_⟩; intro x zx xt i mi reg
  have lo : (0:ℝ) ≤ x := (show (0:ℝ) ≤ z by exact_mod_cast uz).trans zx.le
  have hi : x < (1:ℝ) := xt.trans_le (by exact_mod_cast t1)
  obtain ⟨q,mq,lower,upper⟩ := reg
  have atX := AddCircle.equivIco_coe_eq (p := (1:ℝ)) (a := 0)
    (show x ∈ Set.Ico 0 (0+1) from ⟨lo,by simpa⟩)
  rw [atX] at lower upper
  have s : (A i).start ∈ E := by simp [E,grid]
  have b : (A i).stop ∈ E := by simp [E,grid]
  have cell {a b : ℚ} (ae : a ∈ E) (be : b ∈ E) (l : (a:ℝ) ≤ x) (r : x ≤ (b:ℝ)) :=
    (FiniteIntervalCover.closed_on_cell ae be empty zx xt).mp ⟨l,r⟩
  apply miss i mi; unfold Arc.pieces at mq; unfold Arc.ahead
  split <;> rename_i e
  · rw [ite_eq_left e] at mq; rcases mem_insert.mp mq with rfl|m
    · exact .inl (cell (by simp [E,grid] : (0:ℚ) ∈ E) b lower upper).2
    · obtain rfl := mem_singleton.mp m
      exact .inr (cell s (by simp [E,grid] : (1:ℚ) ∈ E) lower upper).1
  · rw [ite_eq_right e] at mq; obtain rfl := mem_singleton.mp mq; exact cell s b lower upper

end Cslib.Algorithms.Lean.CircularCover
