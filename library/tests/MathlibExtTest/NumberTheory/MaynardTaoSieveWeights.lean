/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardTaoSieveWeights
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Tests for the Maynard–Tao multidimensional Selberg sieve weights

The hypotheses of `maynardTaoSieveWeights` hold together: the shifts $0, 2$ form an admissible
pair, which misses the residue class of $1$ modulo every prime, and the zero profile is smooth,
compactly supported and supported on Maynard's simplex; its weights all vanish. The general pair
takes data that `maynardTaoSieveWeights` excludes: with one shift, $N = 0$ (so $W = 1$), $R = 1$
and the constant profile $1$, the coefficient of the tuple $(1)$ is $1$ and every weight is $1$.
-/

@[expose] public noncomputable section

open WantedExt.NumberTheory.MaynardTaoSieveWeights

namespace MathlibExtTest.NumberTheory.MaynardTaoSieveWeights

/-- The shifts `0, 2` give the admissible set `{0, 2}`: it misses the residue class of `1`
modulo every prime. -/
theorem isAdmissibleFinset_zero_two :
    MetaMathlibExt.IsAdmissibleFinset (Finset.univ.image fun i => ((![0, 2] i : ℕ) : ℤ)) := by
  intro p hp
  have := Fact.mk hp
  refine ⟨1, fun x hx => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  fin_cases i
  · simp
  · intro h2
    have h1 : (1 : ZMod p) + 1 = 1 := by simpa [one_add_one_eq_two] using h2
    simp at h1

-- For `N = 0`, the modulus is the empty product.
theorem wTrickModulus_zero : wTrickModulus 0 = 1 := by
  simp [wTrickModulus]

theorem coprime_wTrickModulus_zero (m : ℕ) : Nat.Coprime m (wTrickModulus 0) := by
  rw [wTrickModulus_zero]
  exact Nat.coprime_one_right m

-- The weights of the zero profile, which meets every hypothesis.
private def zeroProfileWeights :=
  maynardTaoSieveWeights 2 le_rfl ![0, 2] (by decide) isAdmissibleFinset_zero_two 0 0
    (fun _ => coprime_wTrickModulus_zero _) 2 le_rfl 0 contDiffOn_const HasCompactSupport.zero
    (by simp)

example (d : Fin 2 → ℕ) : zeroProfileWeights.1.1 d = 0 := by
  rw [zeroProfileWeights.2.1 d]
  simp

example (n : ℕ) : zeroProfileWeights.1.2 n = 0 := by
  rw [zeroProfileWeights.2.2 n]
  simp [zeroProfileWeights.2.1]

-- With one shift, `R = 1` and the constant profile `1`, which `maynardTaoSieveWeights` excludes,
-- the coefficient of the tuple `(1)` is `1`.
example : (maynardTaoWeightPair 1 ![0] 0 0 1 fun _ => 1).1 ![1] = 1 := by
  simp [maynardTaoWeightPair, boundedTuples, wTrickModulus_zero]

-- With the same data, every weight is `1`.
example (n : ℕ) : (maynardTaoWeightPair 1 ![0] 0 0 1 fun _ => 1).2 n = 1 := by
  simp [maynardTaoWeightPair, boundedTuples, wTrickModulus_zero, Nat.modEq_one]

end MathlibExtTest.NumberTheory.MaynardTaoSieveWeights
