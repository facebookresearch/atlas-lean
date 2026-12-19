/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MinimumFormulaMeasure
import Mathlib.Data.Fintype.Pi

/-! # Literal costs, invalid syntax and a nontrivial optimum -/

namespace CSLibExtTest.MinimumFormula

open Cslib.Complexity Cslib.Complexity.MinimumFormula

example : gateCost (BooleanFormula.not (.and (.input (0 : Fin 2)) (.input 1))) = none ∧
    gateCost (BooleanFormula.and (.not (.input (0 : Fin 2))) (.input 1)) = some 1 := by decide

-- The optimum for a genuine two-coordinate conjunction is two, not merely at most two.
example : rho (fun x : Fin 2 → Bool => x 0 && x 1) = 2 := by
  let f (x : Fin 2 → Bool) := x 0 && x 1
  have hub := ((formal_laws 1).2 (fun x => x 0) (fun x => x 1)).1
  rw [((formal_laws 1).1 0).1, ((formal_laws 1).1 1).1] at hub
  have hnot : rho f ≠ 1 := by
    intro h
    have impossible : ¬ ∃ i : Fin 2, f = (fun x => x i) ∨ f = (fun x => !(x i)) := by decide
    exact impossible ((rho_eq_one_iff (n := 1) f).mp h)
  have ⟨k,_,hk,_⟩ := attained f
  change rho f = 2
  change rho f ≤ 1+1 at hub
  omega

-- A positive-width tautology is representable without constant leaves but not by a literal.
example : rho (fun _ : Fin 1 → Bool => true) = 2 := by
  have hu := ((formal_laws 0).2 (fun x => x 0) (fun x => !(x 0))).2
  rw [((formal_laws 0).1 0).1, ((formal_laws 0).1 0).2] at hu
  simp only [Bool.or_not_self] at hu
  let f := fun _ : Fin 1 → Bool => true
  have hn : rho (n := 0) f ≠ 1 := by
    intro h
    have impossible : ¬ ∃ i : Fin 1, f = (fun x => x i) ∨ f = (fun x => !(x i)) := by decide
    exact impossible ((rho_eq_one_iff (n := 0) f).mp h)
  have ⟨k,_,hk,_⟩ := attained (n := 0) f
  change rho (n := 0) f ≤ 1 + 1 at hu
  change rho (n := 0) f = 2
  omega

end CSLibExtTest.MinimumFormula
