/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.StableSubspace

/-!
# Tests for the stable subspace of a linear differential equation

The stable subspace of `diag (-1, 1)` is computed, and orbits inside and outside it are compared.
The real Jordan block with diagonal entries `-1` tests the generalized eigenspaces, and the operator
`-1` on a finite-dimensional real normed space tests the complexified statement. The axioms used
by the main results are checked at the end.
-/

open Filter MetaMathlibExt Module Set Topology

namespace MathlibExtTest.Analysis.ODE.StableSubspace

/-- The diagonal matrix with diagonal entries `-1` and `1`. -/
def saddle : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]

/-- The continuous linear operator on `ℂ²` with the matrix `saddle`. -/
noncomputable def saddleOp : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap saddle.toLin'

lemma saddleOp_apply (v : Fin 2 → ℂ) : saddleOp v = ![-v 0, v 1] := by
  ext i
  fin_cases i <;> simp [saddleOp, saddle, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The real Jordan block with diagonal entries `-1` and superdiagonal entry `1`. -/
def jordan : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]

lemma jordan_mulVec (a b : ℝ) : jordan.mulVec ![a, b] = ![-a + b, -b] := by
  ext i
  fin_cases i <;> simp [jordan, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The stable subspace of `diag (-1, 1)` is the first coordinate axis.
lemma mem_stableSubspace_saddle (v : Fin 2 → ℂ) :
    v ∈ stableSubspace (saddleOp : End ℂ (Fin 2 → ℂ)) ↔ v 1 = 0 := by
  constructor
  · intro hv
    let x : ℝ → Fin 2 → ℂ := fun t => ![Complex.exp (-t) * v 0, Complex.exp t * v 1]
    have hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (saddleOp (x t)) (Ici 0) t := by
      intro t _
      refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
      have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      rw [saddleOp_apply]
      fin_cases i
      · simpa [x] using ht.neg.cexp.mul_const (v 0)
      · simpa [x] using ht.cexp.mul_const (v 1)
    have hx0 : x 0 = v := by
      ext i
      fin_cases i <;> simp [x]
    have hlim : Tendsto x atTop (𝓝 0) :=
      (tendsto_zero_iff_mem_stableSubspace _ hx).2 (hx0.symm ▸ hv)
    have h1 : Tendsto (fun t => ‖x t 1‖) atTop (𝓝 0) := by
      simpa using (tendsto_pi_nhds.1 hlim 1).norm
    refine norm_le_zero_iff.1 (ge_of_tendsto h1 ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [x, Complex.norm_exp] using
      le_mul_of_one_le_left (norm_nonneg (v 1)) (Real.one_le_exp ht)
  · intro hv
    refine maxGenEigenspace_le_stableSubspace _ (μ := -1) (by simp)
      (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 ?_))
    rw [ContinuousLinearMap.coe_coe, saddleOp_apply]
    ext i
    fin_cases i <;> simp [hv]

-- Hence `(1, 0)` has an exponentially decaying orbit and the orbit of `(1, 1)` does not decay.
example : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • saddleOp) (![1, 0] : Fin 2 → ℂ)‖ ≤ C * Real.exp (-(c * t)) :=
  ((tfae_mem_stableSubspace saddleOp (![1, 0] : Fin 2 → ℂ)).out 2 3).1
    ((mem_stableSubspace_saddle _).2 (by simp))

example : ¬ Tendsto (fun t : ℝ =>
    NormedSpace.exp (t • saddleOp) (![1, 1] : Fin 2 → ℂ)) atTop (𝓝 0) :=
  fun h => one_ne_zero (α := ℂ) ((mem_stableSubspace_saddle _).1
    (((tfae_mem_stableSubspace saddleOp (![1, 1] : Fin 2 → ℂ)).out 1 2).1 h))

-- One pair of constants serves all the vectors `v` of the first coordinate axis, in a bound
-- proportional to `‖v‖`.
example : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ v : Fin 2 → ℂ, v 1 = 0 → ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • saddleOp) v‖ ≤ C * Real.exp (-(c * t)) * ‖v‖ := by
  simpa only [mem_stableSubspace_saddle] using
    exists_norm_exp_smul_apply_le_of_mem_stableSubspace saddleOp

-- On a finite-dimensional real normed space, every orbit of `-1` decays.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (v : V) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • (-1 : V →L[ℝ] V)) v) atTop (𝓝 0) := by
  refine ((tfae_tmul_mem_stableSubspace (-1 : V →L[ℝ] V) v).out 1 2).2
    (maxGenEigenspace_le_stableSubspace _ (μ := -1) (by simp)
      (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 ?_)))
  simp

-- Every solution on `[0, ∞)`, with a right derivative at `0`, of the real Jordan-block system
-- tends to `0`.
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (jordan.mulVec (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) := by
  refine (tendsto_zero_iff_ofReal_mem_stableSubspace jordan hx).2
    (maxGenEigenspace_le_stableSubspace _ (μ := -1) (by simp)
      ((End.mem_maxGenEigenspace _ _ _).2 ⟨2, ?_⟩))
  ext i
  fin_cases i <;> simp [jordan, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The hypothesis of the previous example holds for `x t = (t * exp (-t), exp (-t))`.
example (t : ℝ) : HasDerivWithinAt (fun s : ℝ => ![s * Real.exp (-s), Real.exp (-s)])
    (jordan.mulVec ![t * Real.exp (-t), Real.exp (-t)]) (Ici 0) t := by
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
  have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  rw [jordan_mulVec]
  fin_cases i
  · simpa [add_comm] using (hasDerivAt_id t).fun_mul h
  · simpa using h

/--
info: 'MetaMathlibExt.tfae_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tfae_mem_stableSubspace

/--
info: 'MetaMathlibExt.exists_norm_exp_smul_apply_le_of_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_exp_smul_apply_le_of_mem_stableSubspace

/--
info: 'MetaMathlibExt.tendsto_zero_iff_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_zero_iff_mem_stableSubspace

/--
info: 'MetaMathlibExt.mem_stableSubspace_iff_exists_solution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_stableSubspace_iff_exists_solution

/--
info: 'MetaMathlibExt.tfae_tmul_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tfae_tmul_mem_stableSubspace

/--
info: 'MetaMathlibExt.tendsto_zero_iff_tmul_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_zero_iff_tmul_mem_stableSubspace

/--
info: 'MetaMathlibExt.tendsto_zero_iff_ofReal_mem_stableSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_zero_iff_ofReal_mem_stableSubspace

end MathlibExtTest.Analysis.ODE.StableSubspace
