/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Signals
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-!
# Reading the padded dense formula

Use the two flags for a slot to obtain presence and polarity. A partial assignment satisfying
the original formula can be padded by any default, since a witnessing literal already has a
value in that assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction

/-- The two flags at a raw grid position encode presence (their disjunction) and sign
(the positive flag). Missing bits are false. -/
@[expose] public def flags (n : ℕ) (bits : List Bool) (i j : ℕ) : Bool × Bool :=
  let t := i * (2 * n) + 2 * j
  let p := bits.getD t false
  (p || bits.getD (t + 1) false, p)

/-- Interpret a bit list as an `m` by `n` matrix of signed slots. -/
@[expose] public def matrix (m n : ℕ) (bits : List Bool) : Matrix m n :=
  fun z => flags n bits z.1.val z.2.val

private theorem read_slot {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (i : Fin φ.length) (j : Fin n) (b : Bool) :
    let s := matrix φ.length n (paddedBits n φ) (i, j)
    (s.1 = true ∧ b = s.2) ↔ φ[i.val][j.val]? = some (some b) := by
  let p := (paddedBits n φ).getD (i.val * (2 * n) + 2 * j.val) false
  let q := (paddedBits n φ).getD (i.val * (2 * n) + 2 * j.val + 1) false
  have hp : p = true ↔ φ[i.val][j.val]? = some (some true) := by
    simpa [p, Nat.mul_div_cancel_left, Nat.mul_mod_right] using
      getD_paddedBits hφ (i := i.val) (k := 2 * j.val) i.isLt (by omega)
  have hq : q = true ↔ φ[i.val][j.val]? = some (some false) := by
    have he := getD_paddedBits hφ (i := i.val) (k := 2 * j.val + 1) i.isLt (by omega)
    rw [show (2 * j.val + 1) / 2 = j.val by omega,
      show (2 * j.val + 1) % 2 = 1 by omega] at he
    simpa [q, Nat.add_assoc] using he
  change ((p || q) = true ∧ b = p) ↔ _
  cases b <;> cases h₁ : p <;> cases h₂ : q <;> simp [h₁, h₂] at hp hq ⊢ <;> grind

private theorem from_list {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    {a : List Bool} (h : cnfSat φ a) : Satisfied (matrix φ.length n (paddedBits n φ)) := by
  refine ⟨fun j => a.getD j.val false, fun i => ?_⟩
  have hi : φ[i.val] ∈ φ := List.getElem_mem i.isLt
  obtain ⟨j, b, hj, hb⟩ := h _ hi
  have hn := (List.getElem?_eq_some_iff.mp hj).choose.trans_le (hφ _ hi)
  refine ⟨⟨j, hn⟩, (read_slot hφ i ⟨j, hn⟩ _).mpr ?_⟩
  simpa [List.getD_eq_getElem?_getD, hb] using hj

private theorem to_list {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (h : Satisfied (matrix φ.length n (paddedBits n φ))) : ∃ a, cnfSat φ a := by
  obtain ⟨a, ha⟩ := h
  refine ⟨List.ofFn a, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j, hj⟩ := ha ⟨i, hi⟩
  exact ⟨j.val, a j, (read_slot hφ ⟨i, hi⟩ j _).mp hj, by simp⟩

/-- If all dense clauses have length at most the positive width and at least one clause
is present, the board of the padded matrix is satisfiable exactly when the formula is. -/
public theorem padded_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hm : 0 < φ.length) (hn : 0 < n) :
    (∃ f, (board (matrix φ.length n (paddedBits n φ))).Sat f) ↔ ∃ a, cnfSat φ a := by
  rw [board_iff _ hm hn]
  exact ⟨to_list hφ, fun ⟨_, ha⟩ => from_list hφ ha⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
