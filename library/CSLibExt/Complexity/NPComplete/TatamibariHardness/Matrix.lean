/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Margins
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-!
# Reading a padded dense formula

The padded matrix gives two bits per variable in each clause. Reading those bits
from left to right gives precisely the literal choices of a Tatamibari sweep.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction Block

/-- Select a gate from the two polarity flags at variable j of clause i, with
n variable positions per clause. -/
def polarity (n : ℕ) (bit : ℕ → Bool) (i j : ℕ) : Option Bool :=
  if bit (i * (2 * n) + 2 * j) then some true
  else if bit (i * (2 * n) + (2 * j + 1)) then some false else none

variable {n : ℕ} {φ : CNF} {bit : ℕ → Bool}

private theorem polarity_iff (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hb : ∀ k, ∀ hk : k < (paddedBits n φ).length, bit k = (paddedBits n φ)[k])
    {i j : ℕ} (hi : i < φ.length) (hj : j < n) (b : Bool) :
    polarity n bit i j = some b ↔ φ[i][j]? = some (some b) := by
  have len : (paddedBits n φ).length = φ.length * (2 * n) := by
    clear hi hb
    induction φ with
    | nil => simp [paddedBits]
    | cons c φ ih =>
      have hc := length_padClause (hφ c (by simp))
      rw [paddedBits, List.flatMap_cons, List.length_append, hc, List.length_cons,
        Nat.succ_mul φ.length, Nat.add_comm]
      exact congrArg (· + 2 * n) (ih (fun d hd => hφ d (by simp [hd])))
  have h (k : ℕ) (hk : k < 2 * n) :
      bit (i * (2 * n) + k) = true ↔ φ[i][k / 2]? = some (some (decide (k % 2 = 0))) := by
    have ht := Nat.mul_le_mul_right (2 * n) hi
    rw [Nat.succ_mul] at ht
    have hl : i * (2 * n) + k < (paddedBits n φ).length := by omega
    rw [hb _ hl, ← List.getD_eq_getElem _ false hl]
    exact getD_paddedBits hφ hi hk
  have hp := h (2 * j) (by omega)
  have hm := h (2 * j + 1) (by omega)
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at hp
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at hm
  unfold polarity
  simp only [hp, hm, decide_true]
  cases e : φ[i][j]? with
  | none => simp
  | some d =>
    cases d with
    | none => simp
    | some a => cases a <;> cases b <;> simp

/-- If each clause has length at most `n` and the bit reader is correct at every
padded matrix position, the enclosed board is well-formed. Its feasibility is then
equivalent to satisfiability of the dense formula. -/
theorem matrix_iff (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hb : ∀ k, ∀ hk : k < (paddedBits n φ).length, bit k = (paddedBits n φ)[k]) :
    WellFormed (board n (polarity n bit) φ.length).enclosed ∧
      (TatamibariFeasible (board n (polarity n bit) φ.length).enclosed ↔ ∃ v, cnfSat φ v) := by
  obtain ⟨hw, hf⟩ := board_enclosed n (polarity n bit) φ.length
  refine ⟨hw, hf.trans ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain h' | ⟨j, b, hbj, hp⟩ := (accumulate_iff ..).mp (h i hi)
    · contradiction
    have hj := (List.getElem?_eq_some_iff.mp hbj).choose
    rw [Nat.zero_add] at hp
    exact ⟨j, b, (polarity_iff hφ hb hi (by omega) b).mp hp, hbj⟩
  · rintro ⟨v, hv⟩
    refine ⟨List.ofFn (fun j : Fin n => v.getD j.val false), List.length_ofFn, ?_⟩
    intro i hi
    obtain ⟨j, b, hc, hbj⟩ := hv φ[i] (List.getElem_mem hi)
    have hj := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hc).choose
      (hφ φ[i] (List.getElem_mem hi))
    apply (accumulate_iff ..).mpr
    refine Or.inr ⟨j, b, ?_, ?_⟩
    · simp [hj, List.getD_eq_getElem?_getD, hbj]
    · rw [Nat.zero_add]
      exact (polarity_iff hφ hb hi hj b).mpr hc

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
