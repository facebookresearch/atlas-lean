/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Physics.QuantumMechanics.BosonicHamiltonian

open BosonicHamiltonian

variable {n : ℕ}

-- Check the multiplier's temperate-growth branch and the momentum sign.
example (j : Fin n) (ψ : Core n) (x : Fin n → ℝ) : position j ψ x = (x j : ℂ) * ψ x := by
  let πj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hg : Function.HasTemperateGrowth (fun y : Fin n → ℝ => (y j : ℂ)) :=
    (Complex.ofRealCLM.comp πj).hasTemperateGrowth
  exact SchwartzMap.smulLeftCLM_apply_apply hg ψ x

example (j : Fin n) (ψ : Core n) (x : Fin n → ℝ) :
    momentum j ψ x = -Complex.I * fderiv ℝ ψ x (Pi.single j 1) := rfl

-- The empty list represents zero, even at degree zero.
example (C : ℝ) : NormalForm n 0 C [] := by simp [NormalForm]

example : operator n [] = 0 := by simp [operator]

-- One cannot evade the coefficient cap by splitting a term into repeated copies.
example (t : Term) (d : ℕ) (C : ℝ) : ¬ NormalForm n d C [t, t] := by
  simp [NormalForm]

-- Missing states do not force a finite infimum.
example (H : Module.End ℂ (Core n)) : energy ∅ H = ⊤ := by simp [energy]

-- A gap separates the languages, also for infinite energies.
example (d : ℕ) (C : {c : ℝ // 0 < c}) (T : ∀ k, Set (State k))
    (gap : Option {p : Polynomial ℝ // ∀ k : ℕ, 0 < p.eval (k : ℝ)}) :
    Disjoint (problem d C T gap true) (problem d C T gap false) := by
  apply Set.disjoint_left.mpr
  cases gap with
  | none =>
    rintro x ⟨n, ts, hx, _, h⟩ ⟨m, us, hy, _, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
    exact (ne_of_gt h) h'
  | some p =>
    rintro x ⟨n, ts, a, b, hx, _, _, _, hab, _, h⟩ ⟨m, us, c, e, hy, _, _, _, _, _, h'⟩
    have heq := Option.some.inj (hx.symm.trans hy)
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hlt : ((Cslib.Complexity.Classes.toRat a : ℝ) : EReal) <
        ((Cslib.Complexity.Classes.toRat b : ℝ) : EReal) := by
      exact EReal.coe_lt_coe_iff.mpr (by exact_mod_cast hab)
    exact hlt.not_ge (le_trans h' h)
