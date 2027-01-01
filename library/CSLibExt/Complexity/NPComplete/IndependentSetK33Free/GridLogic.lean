/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Packing
import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Propagation
import Mathlib.Tactic.Choose

/-!
# From tight selections to wire signals and back

Each seam forbids precisely the two mismatched settings. Extract the assignment
from the top row, and conversely assemble the independent set by decoding vertex
numbers into cell and local indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell TriangleFreeIndependentSet

variable {m n i j x : ℕ} {bits : List Bool}

/-- Row, column and local vertex number in a grid of width `n`. -/
@[expose] public def locate (n v : ℕ) : ℕ × ℕ × ℕ :=
  (v / 311 / n, v / 311 % n, v % 311)

/-- If `j < n` and `x < 311`, decoding the address in row `i`, column `j` recovers
`(i, j, x)` for every row `i`. -/
public theorem locate_addr (hj : j < n) (hx : x < 311) :
    locate n (addr n i j x) = (i, j, x) := by
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (a := addr n i j x) (b := 311)
    (d := i * n + j) (c := x) (by decide)).mpr ⟨by simp [addr, Nat.add_comm, Nat.mul_comm], hx⟩
  obtain ⟨hi, hj'⟩ := (Nat.div_mod_unique (a := i * n + j) (b := n) (d := i) (c := j)
    (Nat.zero_lt_of_lt hj)).mpr ⟨by simp [Nat.add_comm, Nat.mul_comm], hj⟩
  simp [locate, hq, hr, hi, hj']

private theorem read_wires (hn : 0 < n) {s : ℕ → Bool} (hf : Free m n bits s)
    (hh : ∀ i < m, ∀ j < n, ∀ g ∈ groups, ∃ x ∈ g, s (addr n i j x)) : Wired m n bits := by
  let t (i j x : ℕ) := s (addr n i j x)
  have ht (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      Tight (t i j) (present bits n i j) (negSlot bits n i j)
        (decide (j = 0)) (decide (j + 1 = n)) := by
    refine ⟨hh i hi j hj, fun e he h => hf _ _ ?_ h.1 h.2⟩
    exact mem_board.mpr ⟨i, hi, j, hj, mem_chunk.mpr (.inl ⟨e, he, rfl, rfl⟩)⟩
  choose! w a hs hl hr using fun i hi j hj => Cell.read (ht i hi j hj)
  have vert (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) : a i j = a 0 j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < m := by omega
      rw [← ih hi']
      by_contra h
      have he : a (i + 1) j = !(a i j) := by
        exact Bool.eq_not_of_ne h
      have hu := (hs i hi' j hj).2.2.1
      have hv := (hs (i + 1) hi j hj).2.1
      rw [he] at hv
      exact hf _ _ (mem_board.mpr ⟨i, hi', j, hj,
        mem_chunk.mpr (.inr (.inr ⟨hi, a i j, rfl, rfl⟩))⟩) hu hv
  refine ⟨a 0, fun i j => if j = n then true else w i j, ?_⟩
  intro i hi
  refine ⟨by simp [hn.ne, hl i hi 0 hn rfl], by simp, ?_⟩
  intro j hj
  simp only [ite_eq_right hj.ne, ← vert i hi j hj]
  split
  next h => exact (hr i hi j hj (by simp [h])).symm
  next h =>
    have hj' : j + 1 < n := by omega
    let e := east (w i j) (a i j) (present bits n i j) (negSlot bits n i j)
    change w i (j + 1) = e
    by_contra hne
    have he : w i (j + 1) = !e := by
      exact Bool.eq_not_of_ne hne
    have hu := (hs i hi j hj).2.2.2
    have hv := (hs i hi (j + 1) hj').1
    rw [he] at hv
    exact hf _ _ (mem_board.mpr ⟨i, hi, j, hj,
      mem_chunk.mpr (.inr (.inl ⟨hj', e, rfl, rfl⟩))⟩) hu hv

private theorem make_selection (hw : Wired m n bits) :
    TriangleFreeIndependentSetFeasible (grid m n bits) := by
  obtain ⟨a, w, hw⟩ := hw
  have aux (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :=
    realize (w i j) (a j) (present bits n i j) (negSlot bits n i j)
      (decide (j = 0)) (decide (j + 1 = n))
      (fun h => by rw [of_decide_eq_true h]; exact (hw i hi).1)
      (fun h => by rw [← (hw i hi).2.2 j hj, of_decide_eq_true h]; exact (hw i hi).2.1)
  choose! t ht hs using aux
  let s (v : ℕ) := t (locate n v).1 (locate n v).2.1 (locate n v).2.2
  have get (i j : ℕ) (hj : j < n) (x : ℕ) (hx : x < 311) :
      s (addr n i j x) = t i j x := by simp [s, locate_addr hj hx]
  apply packing_iff.mpr
  refine ⟨s, ?_, ?_⟩
  · intro x y he hx hy
    obtain ⟨i, hi, j, hj, h⟩ := mem_board.mp he
    have hsig := hs i hi j hj
    unfold Signals at hsig
    rw [← (hw i hi).2.2 j hj] at hsig
    rcases mem_chunk.mp h with ⟨⟨u,v⟩, he', rfl, rfl⟩ | ⟨hj', b, rfl, rfl⟩ | ⟨hi', b, rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := local_bounds he'
      rw [get i j hj u (hu.trans hv)] at hx
      rw [get i j hj v hv] at hy
      exact (ht i hi j hj).2 _ he' ⟨hx, hy⟩
    · rw [get i j hj _ (by cases b <;> decide)] at hx
      rw [get i _ hj' _ (by cases b <;> decide)] at hy
      have hb := exclusive (ht i hi j hj) (by decide +kernel) hx hsig.2.2.2
      have hb' := exclusive (ht i hi _ hj') (by decide +kernel) hy (hs i hi _ hj').1
      exact Bool.not_ne_self b (hb'.trans hb.symm)
    · rw [get i j hj _ (by cases b <;> decide)] at hx
      rw [get _ j hj _ (by cases b <;> decide)] at hy
      have hb := exclusive (ht i hi j hj) (by decide +kernel) hx hsig.2.2.1
      have hb' := exclusive (ht _ hi' j hj) (by decide +kernel) hy (hs _ hi' j hj).2.1
      exact Bool.not_ne_self b (hb'.trans hb.symm)
  · intro i hi j hj g hg
    obtain ⟨x, hx, ht'⟩ := (ht i hi j hj).1 _ hg
    have hx' : x ∈ groups.flatten := List.mem_flatten.mpr ⟨_, hg, hx⟩
    rw [RayIntersectionClique.Grid.cover.1, List.mem_range] at hx'
    exact ⟨x, hx, by rw [get i j hj x hx']; exact ht'⟩

/-- For any positive width and any bit list, grid feasibility is equivalent to
the existence of consistent wire signals. -/
public theorem feasible_iff_wired (hn : 0 < n) :
    TriangleFreeIndependentSetFeasible (grid m n bits) ↔ Wired m n bits := by
  refine ⟨fun h => ?_, make_selection⟩
  obtain ⟨s, hf, hh⟩ := packing_iff.mp h
  exact read_wires hn hf hh

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
