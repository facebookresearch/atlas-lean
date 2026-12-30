/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ReedSolomonErrorsErasuresTime

open Cslib.CodingTheory.ReedSolomon Cslib.Decidability Finset Polynomial

-- One error and one erasure exhaust the correction budget of a [5,2] code. The same program
-- handles every labeled field, and both coefficient registers belong to the same halted state.
example : ∃ (prog : List RAMInstr) (C : ℕ), ∀ {F : Type} [Field F] [DecidableEq F] {q : ℕ}
    (lab : F ≃ Fin q) (a : Fin 5 ↪ F) (S : Finset (Fin 5)) (w : Fin 5 → F),
    let out := ramExecN prog (C * 6 ^ 3) (ramInit (decoderInput lab 2 a S w))
    prog.length ≤ out.pc ∧ ∀ p : F[X], p.degree < 2 → S.card = 4 →
      (S.filter fun i ↦ w i ≠ encode a p i).card = 1 →
        out.regs 0 = (lab (p.coeff 0)).val ∧ out.regs 1 = (lab (p.coeff 1)).val := by
  obtain ⟨prog, C, h⟩ := cubicTimeErrorsErasures
  refine ⟨prog, C, ?_⟩
  intro F _ _ q lab a S w
  have g := h (k := 2) lab a (by decide) S w
  refine ⟨g.1, ?_⟩
  intro p hp hS he
  have coeff := g.2 p hp (by omega)
  exact ⟨coeff 0, coeff 1⟩

-- With only erasures, exactly k retained symbols suffice, irrespective of the erased values.
example {F : Type} [Field F] [DecidableEq F] {n q k : ℕ} (lab : F ≃ Fin q) (a : Fin n ↪ F)
    (hk : k ≤ n) (S : Finset (Fin n)) (w : Fin n → F) (hS : S.card = k) :
    ∃ (prog : List RAMInstr) (C : ℕ),
      let out := ramExecN prog (C * (n + 1) ^ 3) (ramInit (decoderInput lab k a S w))
      prog.length ≤ out.pc ∧ ∀ p : F[X], p.degree < k → (∀ i ∈ S, w i = encode a p i) →
        ∀ j : Fin k, out.regs j = (lab (p.coeff j)).val := by
  obtain ⟨prog, C, h⟩ := cubicTimeErrorsErasures
  have g := h lab a hk S w
  refine ⟨prog, C, g.1, ?_⟩
  intro p hp hagree
  have hempty : (S.filter fun i ↦ w i ≠ encode a p i) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi
    exact fun hne => hne (hagree i hi)
  exact g.2 p hp (by rw [hempty, Finset.card_empty, hS]; omega)
