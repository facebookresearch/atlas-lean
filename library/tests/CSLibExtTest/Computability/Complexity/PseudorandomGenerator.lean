/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PseudorandomGenerator

/-!
# Tests for pseudorandom generators against circuits

* The generator `appendFalse`, which appends a false bit to its seed, has stretch one. It is a
  `(0, 0)`-pseudorandom generator, and an `(s, 1)`-pseudorandom generator for every size bound
  `s`.
* It is not a `(1, 1/4)`-pseudorandom generator, as the one-gate circuit that reads the input bit
  at `n = 1` shows.
* The identity family has no stretch, so it is not a pseudorandom generator for any `s` and `ε`.
* A family computable in time exponential in the seed length has an evaluator that outputs `Gₙ(z)`
  on the encoding of `(n, z)`.
-/

namespace CSLibExtTest.Computability.Complexity.PseudorandomGenerator

open Cslib.Complexity.Classes Cslib.Complexity.Derandomization
open Complexity.SeededDecisionSimulation (accept)

-- The generator that appends a false bit to its seed.
private def appendFalse (n : ℕ) (z : Fin (n - 1) → Bool) : Fin n → Bool :=
  fun i => if h : i.val < n - 1 then z ⟨i.val, h⟩ else false

private theorem stretch : ∀ n, 0 < n → n - 1 < n := fun _ hn => Nat.sub_lt hn one_pos

-- An acceptance probability lies in `[0, 1]`.
private theorem accept_mem_Icc {R : Type*} [Fintype R] [Nonempty R] (f : R → Bool) :
    accept f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [accept, div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

-- `appendFalse` has error at most `1` against every size bound.
example (s : ℕ → ℝ) : IsPseudorandomGenerator (fun n => n - 1) s (fun _ => 1) appendFalse := by
  refine ⟨stretch, fun n T _ => ?_⟩
  have h₁ := accept_mem_Icc (T ∘ appendFalse n)
  have h₂ := accept_mem_Icc T
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

-- Circuits of size `0` are empty and accept nothing.
example : IsPseudorandomGenerator (fun n => n - 1) (fun _ => 0) (fun _ => 0) appendFalse := by
  refine ⟨stretch, fun n T hT => ?_⟩
  obtain ⟨C, -, -, -, hsize, rfl⟩ := hT
  obtain rfl : C = [] := List.eq_nil_of_length_eq_zero (Nat.cast_nonpos.mp hsize)
  simp [circuitEval, accept]

-- The circuit reading the last input bit tells the generated strings from uniform ones.
example : ¬ IsPseudorandomGenerator (fun n => n - 1) (fun _ => 1) (fun _ => 1 / 4) appendFalse := by
  rintro ⟨-, h⟩
  have hmem : (fun x : Fin 1 → Bool => decide ((circuitEval [ACGate.var 0] x).getLast? = some true))
      ∈ {T : (Fin 1 → Bool) → Bool | ∃ C : List (ACGate 1), WellFormedCircuit C ∧ IsModFree C ∧
        IsFanInLeTwo C ∧ (C.length : ℝ) ≤ 1 ∧
        T = fun x => decide ((circuitEval C x).getLast? = some true)} :=
    ⟨[ACGate.var 0], fun j hj a ha => by simp [gateInputs] at ha, by simp [IsModFree],
      by simp [IsFanInLeTwo], by norm_num, rfl⟩
  have hadv := h 1 _ hmem
  have hgen : accept ((fun x : Fin 1 → Bool =>
      decide ((circuitEval [ACGate.var 0] x).getLast? = some true)) ∘ appendFalse 1) = 0 := by
    simp [accept, circuitEval, gateValue, appendFalse]
  have hunif : accept (fun x : Fin 1 → Bool =>
      decide ((circuitEval [ACGate.var 0] x).getLast? = some true)) = 1 / 2 := by
    have hc : (Finset.univ.filter fun x : Fin 1 → Bool => x 0 = true).card = 1 := by decide
    simp [accept, circuitEval, gateValue, hc]
  rw [hgen, hunif] at hadv
  norm_num [abs_of_neg] at hadv

-- The identity family has no stretch.
example (s ε : ℕ → ℝ) : ¬ IsPseudorandomGenerator id s ε (fun _ z => z) :=
  fun h => lt_irrefl 1 (h.1 1 one_pos)

-- A family computable in time exponential in the seed length has an evaluator.
example {ℓ : ℕ → ℕ} {G : (n : ℕ) → (Fin (ℓ n) → Bool) → Fin n → Bool}
    (h : ComputableInExpSeedTime ℓ G) :
    ∃ evalG : List Bool → List Bool, ∀ n, ∀ z : Fin (ℓ n) → Bool,
      evalG (MetaMathlibExt.BitstringEncoding.bitEncode (n, List.ofFn z)) = List.ofFn (G n z) := by
  obtain ⟨_, evalG, _, _, _, hG⟩ := h
  exact ⟨evalG, fun n z => (hG n z).1⟩

end CSLibExtTest.Computability.Complexity.PseudorandomGenerator
