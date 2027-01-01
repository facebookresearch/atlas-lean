/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Sweep
import Mathlib.Tactic

/-!
# Dimensions and positions of the bins in the initial drawing
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open Finset

variable {d : Data} {xs : List Visit}

structure Ready (d : Data) (xs : List Visit) : Prop where
  route : Route d.bins 0 0 xs
  read : xs.map Prod.snd = d.waves
  count : xs.length = d.visits
  packed : ∀ b < d.bins, toll b xs = d.room b

def floorAt (d : Data) (xs : List Visit) (k : ℕ) : ℤ :=
  2 + ∑ b ∈ range k, ((d.core : ℤ) + load b xs + 2)

def initial (d : Data) (xs : List Visit) : Slots :=
  ⟨fun b => floorAt d xs b + 1, fun b => floorAt d xs (b+1) - 2⟩

theorem steps (d : Data) (xs : List Visit) (k : ℕ) :
    floorAt d xs (k+1) = floorAt d xs k + d.core + load k xs + 2 := by
  unfold floorAt
  rw [sum_range_succ]; ring

theorem growth (d : Data) (xs : List Visit) : StrictMono (floorAt d xs) := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [steps]; omega

theorem Route.costs {n i j : ℕ} (r : Route n i j xs) :
    (∑ b ∈ range n, load b xs) = (xs.map Prod.snd).sum + 2*xs.length ∧
      ∀ b, load b xs % 2 = 0 := by
  have go (b w : ℕ) (xs : List Visit) (hb : b < n) (hw : w%2 = 0)
      (ih : (∑ i ∈ range n, load i xs) = (xs.map Prod.snd).sum + 2*xs.length ∧
        ∀ i, load i xs % 2 = 0) :
      (∑ i ∈ range n, load i ((b,w) :: xs)) = (((b,w) :: xs).map Prod.snd).sum +
        2*((b,w) :: xs).length ∧ ∀ i, load i ((b,w) :: xs) % 2 = 0 := by
    have eq (i : ℕ) : load i ((b,w) :: xs) = (if b = i then w + 2 else 0) + load i xs := rfl
    constructor
    · simp only [eq, sum_add_distrib, sum_ite_eq, mem_range, hb, ↓reduceIte, ih.1,
        List.map_cons, List.sum_cons, List.length_cons]
      omega
    · intro i; rw [eq]; have := ih.2 i; split <;> omega
  induction r with
  | nil => simp [load]
  | up h w _ ih => exact go _ _ _ h w ih
  | down h w _ ih => exact go _ _ _ h w ih

theorem Ready.top (h : Ready d xs) : floorAt d xs d.bins = edge d := by
  have count (l : List ℕ) : (l.flatMap (fun b => [2,d.roof b])).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp; omega
  have hf : d.frame.length = 2*d.bins + 1 := by
    rw [Data.frame, List.length_append, count, List.length_reverse, List.length_range]; rfl
  have size : xs.length = d.waves.length := by rw [← h.read, List.length_map]
  have e := h.route.costs.1
  rw [h.read, size] at e
  have el : (∑ b ∈ range d.bins, (load b xs : ℤ)) = (d.waves.sum : ℤ) + 2*d.waves.length := by
    exact_mod_cast e
  simp only [floorAt, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, el,
    edge, Data.width, hf, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem Ready.even (h : Ready d xs) (b : ℕ) : floorAt d xs b % 2 = 0 := by
  induction b with
  | zero => simp [floorAt]
  | succ b ih =>
    rw [steps, Data.core]
    have := h.route.costs.2 b
    omega

theorem Ready.initialState (h : Ready d xs) : State d xs 0 0 (initial d xs) := by
  have lo (b) : 2 ≤ floorAt d xs b := by
    have h₁ := (growth d xs).monotone (Nat.zero_le b)
    simpa only [floorAt, range_zero, sum_empty, add_zero] using h₁
  have hi (b) (hb : b ≤ d.bins) : floorAt d xs b ≤ edge d := by
    rw [← h.top]; exact (growth d xs).monotone hb
  constructor
  · constructor
    · intro b hb; simp only [initial]; have := lo b; have := hi (b+1) hb; omega
    · intro b c hlt _
      have := (growth d xs).monotone (show b+1 ≤ c from hlt)
      simp only [initial]; omega
    · intro b _; simp only [initial, steps d xs b]; omega
    · intro b hb; rw [h.packed b hb, Data.room]; split <;> omega
  · have := lo d.bins; rw [h.top] at this; omega
  · rfl
  · intro b _ hb; omega
  · intro b _ _
    simp only [initial]
    have := lo b
    have := h.even b
    have := h.even (b+1)
    omega

theorem Ready.roofArc (h : Ready d xs) (b : ℕ) (hb : b < d.bins) :
    let a := floorAt d xs (b+1) - 1
    let z := floorAt d xs b
    ∃ r : ℤ, radius xs.length < r ∧ Draw (Cell (edge d)) (Dry (d.roof b)) (-1,a) (-1,z)
      (fun x i => Arc a z r r (-x) i) := by
  let a := floorAt d xs (b+1) - 1
  let z := floorAt d xs b
  let r := ((d.roof b : ℤ) - (a-z) + 1) / 2
  have gap : a - z = (d.core : ℤ) + load b xs + 1 := by unfold a z; rw [steps]; omega
  have gt : z < a := by omega
  have e : (d.roof b : ℤ) = (d.core : ℤ) + toll b xs + d.pad + 2 := by
    rw [h.packed b hb, Data.roof]; push_cast; rfl
  have pad : (d.pad : ℤ) = 12 * ((xs.length : ℤ) + 2) := by rw [h.count]; simp [Data.pad]
  have loaded := load_bound b xs
  have depth : radius xs.length < r := by unfold radius r; omega
  have he : (2*r + |z-a| - 1).toNat = d.roof b := by
    have ee := h.route.costs.2 b
    have et : toll b xs % 2 = 0 := by
      rw [h.packed b hb, Data.room, Data.scale]
      split
      · rw [mul_assoc]; omega
      · rfl
    rw [abs_of_neg (by omega)]
    unfold r
    omega
  have g := atLeft (m := edge d) (arch gt.ne' (show 2 ≤ r by unfold radius at depth; omega))
  rw [he] at g
  exact ⟨r,depth,g⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
