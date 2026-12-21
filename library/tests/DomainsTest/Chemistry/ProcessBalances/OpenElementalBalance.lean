/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ProcessBalances.OpenElementalBalance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for `open_elemental_balance`: a closed reactor running the balanced reaction `A → B`
keeps its total amount constant, the unbalanced source `A → 2B` is not balanced for the
composition row `(1 1)`, and at a steady state of an open reactor running `A → B` the element
totals entering and leaving agree. -/

namespace DomainsTest.Chemistry.ProcessBalances.OpenElementalBalance

open Matrix Domains.Chemistry.ProcessBalances.OpenElementalBalance

-- A closed reactor converting `A` into `B` at unit rate: the amounts `(1 - t, t)` keep their
-- total `1` on the whole time line.
example (t t' : ℝ) :
    !![(1 : ℝ), 1] *ᵥ ![1 - t, t] = !![(1 : ℝ), 1] *ᵥ ![1 - t', t'] := by
  have hN : ∀ r : Fin 1, Chemistry.Stoichiometry.IsBalanced !![(1 : ℝ), 1]
      (fun s => !![(-1 : ℝ); 1] s r) := by
    intro r
    ext b
    fin_cases b
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hn : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun u => ![1 - u, u]) ((fun _ => (0 : Fin 2 → ℝ)) s -
        (fun _ => (0 : Fin 2 → ℝ)) s + !![(-1 : ℝ); 1] *ᵥ (fun _ => (1 : Fin 1 → ℝ)) s)
        Set.univ s := by
    intro s _
    rw [hasDerivWithinAt_univ, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct] using (hasDerivAt_id s).const_sub 1
    · simpa [Matrix.mulVec, dotProduct] using hasDerivAt_id' s
  exact (open_elemental_balance _ _ hN convex_univ hn).2.1 (fun _ _ => ⟨rfl, rfl⟩) t trivial t'
    trivial

-- The unbalanced source term `A → 2B`, `ν = (-1, 2)`, changes the elemental total: `A ν = 1`.
example : !![(1 : ℝ), 1] *ᵥ ![-1, 2] = ![1] := by
  ext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example : ¬ Chemistry.Stoichiometry.IsBalanced !![(1 : ℝ), 1] ![-1, 2] := by
  intro h
  have := congrFun h 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

-- Steady state of an open reactor: inflow and outflow of the element agree.
example {fIn fOut : ℝ → Fin 2 → ℝ} {w : ℝ → Fin 1 → ℝ} (t : ℝ)
    (hss : fIn t - fOut t + !![(-1 : ℝ); 1] *ᵥ w t = 0) :
    !![(1 : ℝ), 1] *ᵥ fIn t = !![(1 : ℝ), 1] *ᵥ fOut t := by
  have hN : ∀ r : Fin 1, Chemistry.Stoichiometry.IsBalanced !![(1 : ℝ), 1]
      (fun s => !![(-1 : ℝ); 1] s r) := by
    intro r
    ext b
    fin_cases b
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (open_elemental_balance (I := ∅) (n := fun _ => 0) (fIn := fIn) (fOut := fOut) (w := w)
    _ _ hN (convex_empty) (fun _ h => h.elim)).2.2 t hss

end DomainsTest.Chemistry.ProcessBalances.OpenElementalBalance
