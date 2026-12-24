/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.ParityDepthSize

namespace CSLibExtTest.TheoryOfComputation.ParityDepthSize

open Cslib.Circuits Cslib.Complexity.Classes Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.ResK

example : ∃ F : DNF, F.card = 2 ∧ ∀ a : ℕ → Bool, F.Satisfies a ↔ a 0 = a 1 := by
  obtain ⟨F, hF, hc⟩ := (parity_depth_size_tradeoff.1 2 (by decide) true).1
  refine ⟨F, hc, fun a => (hF.2 a).trans ?_⟩
  change xor true (parityDec [a 0, a 1]) = true ↔ _
  cases a 0 <;> cases a 1 <;> decide

example : ∃ φ : CNF, φ.length = 2 ∧ ∀ a : ℕ → Bool,
    φ.Satisfies a ↔ a 0 ≠ a 1 := by
  obtain ⟨φ, hφ, hc⟩ := (parity_depth_size_tradeoff.1 2 (by decide) false).2.2.1
  refine ⟨φ, hc, fun a => (hφ.2 a).trans ?_⟩
  change xor false (parityDec [a 0, a 1]) = true ↔ _
  cases a 0 <;> cases a 1 <;> decide

example (neg : Bool) (F : DNF) (φ : CNF)
    (hF : ∀ T ∈ F, ∀ l ∈ T, l.1 < 3) (hφ : ∀ T ∈ φ, ∀ l ∈ T, l.1 < 3)
    (hf : ∀ a, F.Satisfies a ↔ xor neg (parityDec (List.ofFn (fun i : Fin 3 => a i))) = true)
    (hc : ∀ a, φ.Satisfies a ↔ xor neg (parityDec (List.ofFn (fun i : Fin 3 => a i))) = true) :
    4 ≤ F.card ∧ 4 ≤ φ.length := by
  have h := parity_depth_size_tradeoff.1 3 (by decide) neg
  exact ⟨h.2.1 F ⟨hF, hf⟩, h.2.2.2 φ ⟨hφ, hc⟩⟩

example (neg : Bool) : ∃ C : Circuit acSignature (4 + 4) 1, C.depth ≤ 3 ∧
    ∀ x : Fin 4 → Bool, C.eval acInterpretation (Fin.addCases x (fun i : Fin 4 => !x i)) 0 =
      xor neg (parityDec (List.ofFn x)) := by
  obtain ⟨_, _, h⟩ := parity_depth_size_tradeoff.2.1 3 (by decide)
  obtain ⟨C, hc, _⟩ := h 4 (by decide) neg
  exact ⟨C, hc.1, hc.2.2⟩

example : ∃ N : ℕ, ∀ n ≥ N, ∀ C : Circuit acSignature (n + n) 1,
    C.depth ≤ 3 →
    (∀ j : Fin C.size, match (C.program.lines j).op with
      | .and k | .or k => 0 < k
      | _ => False) →
    (∀ x : Fin n → Bool, C.eval acInterpretation (Fin.addCases x (fun i => !x i)) 0 =
      parityDec (List.ofFn x)) → 2 ≤ C.size := by
  obtain ⟨ε, N, hε, h⟩ := parity_depth_size_tradeoff.2.2.1 3 (by decide)
  refine ⟨max N 1, fun n hn C hd hg he => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := h n ((le_max_left N 1).trans hn) C ⟨hd, hg, by simpa using he⟩
  have hp := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
    (mul_nonneg hε.le (Real.rpow_nonneg hn'.le (1 / ((3 : ℝ) - 1))))
  have hlt : 1 < C.size := by exact_mod_cast hp.trans_lt hb
  exact hlt

example : parityDec ∉ AC0 :=
  parity_depth_size_tradeoff.2.2.2

end CSLibExtTest.TheoryOfComputation.ParityDepthSize
