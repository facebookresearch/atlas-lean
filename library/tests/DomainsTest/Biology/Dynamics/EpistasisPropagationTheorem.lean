/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.EpistasisPropagationTheorem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the definitions of the epistasis propagation theorem

Empty-set elimination and an exterior-coordinate check for a three-index matrix,
replacing a module's reaction, relative effects, the second control coefficient, the affine
propagation map and the output epistasis of the identity phenotype.
-/

namespace DomainsTest.Biology.Dynamics.EpistasisPropagationTheorem

open WantedExt.Biology.EpistasisPropagationWanted

-- Eliminating no metabolites leaves every concentration unchanged.
example (k : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ) : quasiSteady k ∅ s = s := by
  funext i
  simp [quasiSteady]

-- Outside the eliminated set the quasi-steady concentrations are the given ones.
example (k : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ) : quasiSteady k {1} s 0 = s 0 := by
  simp [quasiSteady]

-- Replacing the module's reaction sets the forward rate to `z` and the reverse rate to
-- `z * w a / w b`.
example (k : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ) :
    replaceModule k w {1} 0 2 z 0 2 = z := by
  simp [replaceModule]

example (k : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ) :
    replaceModule k w {1} 0 2 z 2 0 = z * w 0 / w 2 := by
  simp [replaceModule]

-- The old equilibrium ratio is kept only for an old pair balanced by the weights: here the old
-- rates are `2` and `1`, the weights are `1` and the new rates are `1` and `1`.
example : let k : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∧ j = 2 then 2 else
      if i = 2 ∧ j = 0 then 1 else 0
    reducedRate k ∅ 0 2 = 2 ∧ reducedRate k ∅ 2 0 = 1 ∧
      replaceModule k 1 ∅ 0 2 1 0 2 = 1 ∧ replaceModule k 1 ∅ 0 2 1 2 0 = 1 := by
  simp [reducedRate, replaceModule]

-- Other entries are the rates of the reduced network.
example (k : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ) :
    replaceModule k w {1} 0 2 z 0 1 = reducedRate k {1} 0 1 := by
  simp [replaceModule]

-- `replaceRate` overwrites only the two entries of the pair `a ⇌ b`.
example (r : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (z : ℝ) :
    replaceRate r w 0 1 z 0 1 = z ∧ replaceRate r w 0 1 z 1 0 = z * w 0 / w 1 ∧
      replaceRate r w 0 1 z 1 2 = r 1 2 := by
  simp [replaceRate]

-- A phenotype equal to its argument: raising the argument from `2` to `3` (relative change
-- `1 / 2`) is a relative effect of `1 / 2`.
example : relativeEffect id 2 (1 / 2) = 1 / 2 := by
  norm_num [relativeEffect]

-- The prescribed joint input effect has the input epistasis `ε` when both effects are nonzero; for
-- the effects `0` and `1` the coefficient is `0`, also for the joint effect `2`.
example (ε d₁ d₂ : ℝ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    epistasis d₁ d₂ (d₁ + d₂ + 2 * ε * d₁ * d₂) = ε := by
  simp only [epistasis]
  field_simp
  ring

example : epistasis 0 1 2 = 0 := by simp [epistasis]

-- The identity phenotype passes epistasis through unchanged: its output epistasis is the input
-- epistasis, for `y ≠ 0` and nonzero effects.
example (y ε d₁ d₂ : ℝ) (hy : y ≠ 0) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    outputEpistasis id y ε (d₁, d₂) = ε := by
  have hR : ∀ x, relativeEffect id y x = x := fun x => by
    simp only [relativeEffect, id]
    field_simp
    ring
  simp only [outputEpistasis, hR, epistasis]
  field_simp
  ring

-- For `y ≠ 0` the first control coefficient of the identity phenotype is `1`: the output flux is
-- proportional to the input rate.
example (y : ℝ) (hy : y ≠ 0) : firstControl id y = 1 := by
  rw [firstControl_eq id y differentiableAt_id]
  simp [hy]

-- The first control coefficient of `x ↦ 2 * x + 1` at `1` is `2 / 3`.
example : firstControl (fun x : ℝ => 2 * x + 1) 1 = 2 / 3 := by
  have hd : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 1 := by
    have h := HasDerivAt.add_const (1 : ℝ) (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (1 : ℝ)))
    simpa using h
  rw [firstControl_eq _ 1 hd.differentiableAt, hd.deriv]
  norm_num

-- The second control coefficient of `x ↦ x ^ 2` at `1` is `2`.
example : secondControl (fun x : ℝ => x ^ 2) 1 = 2 := by
  have h : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have h2 : deriv (fun x : ℝ => 2 * x) 1 = 2 := by
    simp
  simp [secondControl, h, h2]

-- The affine propagation map: slope `1 / C` and offset `H / (2 C ^ 2)`.
example (ε : ℝ) : affinePropagation 1 0 ε = ε := by
  simp [affinePropagation]

example : affinePropagation 2 (-1) 1 = 3 / 8 := by
  norm_num [affinePropagation]

end DomainsTest.Biology.Dynamics.EpistasisPropagationTheorem
