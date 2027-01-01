/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Cell
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.NPComplete.CubicTile.LogicCell

/-!
# Reading a dense formula along rows

Vertical wires carry a common assignment. The horizontal wire at column `j`
records whether a literal in a column strictly before `j` satisfied this clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction

/-- The second bit of a slot records a negative occurrence. -/
def negSlot (bits : List Bool) (n i j : ℕ) := bits.getD (i * (2 * n) + (2 * j + 1)) false

/-- Either of the two bits at a slot indicates an occurrence. -/
def present (bits : List Bool) (n i j : ℕ) :=
  bits.getD (i * (2 * n) + 2 * j) false || negSlot bits n i j

/-- There exist column bits and a prefix signal in each row `i < m` that starts false,
ends true at column `n` and updates at each `j < n` by `Cell.east` using the signal at `j`,
the shared column bit and the presence and negation bits at `(i, j)`. -/
def Wired (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ (a : ℕ → Bool) (w : ℕ → ℕ → Bool), ∀ i < m,
    w i 0 = false ∧ w i n = true ∧ ∀ j < n,
      w i (j + 1) = Cell.east (w i j) (a j) (present bits n i j) (negSlot bits n i j)

variable {φ : CNF} {n : ℕ}

private theorem next_bit (hlen : ∀ c ∈ φ, c.length ≤ n) {i j : ℕ}
    (hi : i < φ.length) (hj : j < n) (w x : Bool) :
    Cell.east w x (present (paddedBits n φ) n i j) (negSlot (paddedBits n φ) n i j) = true ↔
      w = true ∨ φ[i][j]? = some (some x) := by
  change (w || CubicTile.hit (CubicTile.flags n (paddedBits n φ) i j) x) = true ↔ _
  rw [Bool.or_eq_true, CubicTile.hit_paddedBits hlen hi hj]

/-- For a dense CNF with every clause of length at most `n`, its padded grid
admits the prescribed signals exactly when some finite assignment satisfies it. -/
theorem wired_iff (hlen : ∀ c ∈ φ, c.length ≤ n) :
    Wired φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  classical
  constructor
  · rintro ⟨a, w, hw⟩
    refine ⟨(List.range n).map a, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨h0, h1, hs⟩ := hw i hi
    have aux (k : ℕ) (hk : k ≤ n) :
        w i k = true ↔ ∃ j < k, φ[i][j]? = some (some (a j)) := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        rw [hs k hk, next_bit hlen hi hk, ih (by omega), Nat.exists_lt_succ_right]
    obtain ⟨j, hj, h⟩ := (aux n le_rfl).mp h1
    exact ⟨j, a j, h, by simp [hj]⟩
  · rintro ⟨a, ha⟩
    let x (j : ℕ) := a.getD j false
    let w (i k : ℕ) := decide (∃ j < k, (φ.getD i [])[j]? = some (some (x j)))
    refine ⟨x, w, fun i hi => ⟨by simp [w], ?_, ?_⟩⟩
    · have hc := List.getElem_mem hi
      obtain ⟨j, b, hj, hb⟩ := ha _ hc
      have hle := hlen _ hc
      have hj' := List.getElem?_eq_some_iff.mp hj
      have hx : x j = b := by simp [x, List.getD_eq_getElem?_getD, hb]
      unfold w
      rw [decide_eq_true_eq]
      refine ⟨j, lt_of_lt_of_le hj'.choose hle, ?_⟩
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        hx] using hj
    · intro j hj
      rw [Bool.eq_iff_iff, next_bit hlen hi hj]
      simp only [w, decide_eq_true_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some, Nat.exists_lt_succ_right]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
