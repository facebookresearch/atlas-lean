/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-!
# Tests of the potential-energy-surface definitions

A flat potential on the line has neither a transition state nor a transition vector; the curve
$t\mapsto t$ is a steepest-descent curve of $V(x)=-x$; the curve $t\mapsto e^t$ leaves $0$ along
$1$; the origin of the line is an embedded submanifold of codimension $1$; the linear family
$q\mapsto q_1Z+q_2X$ of $2\times2$ symmetric matrices has coupling forms $s=0$, $\ell_1(q)=q_1$,
$\ell_2(q)=q_2$ and a transverse conical intersection at $0$; the matrix of a coordinate family is
symmetric and has the expected entries; and the zero $2\times2$ matrix has a repeated eigenvalue.
-/

namespace DomainsTest.Chemistry.PotentialEnergySurfaces.PESModels

open Domains.Chemistry.PotentialEnergySurfaces MathlibExt.Geometry.MorseTheoryShared
open Filter Topology Matrix
open scoped Manifold

/-! ### Transition states and transition vectors -/

private lemma localHessian_flat (x : EuclideanSpace ℝ (Fin 1)) :
    localHessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (fun _ => (0 : ℝ)) x = 0 := by
  simp only [localHessian, Function.comp_def]
  rw [iteratedFDeriv_const_of_ne (n := 2) (by norm_num)]
  rfl

example (x v : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsTransitionVector (fun _ => (0 : ℝ)) x v := by
  rintro ⟨hv, μ, hμ, h⟩
  have h1 := h v
  rw [localHessian_flat] at h1
  change (0 : ℝ) = μ * inner ℝ v v at h1
  rw [real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at h1
  linarith

example (x : EuclideanSpace ℝ (Fin 1)) : ¬ IsTransitionState (fun _ => (0 : ℝ)) x := by
  rintro ⟨⟨-, hnd⟩, -⟩
  have h := hnd (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) fun w => by
    rw [localHessian_flat]; rfl
  have h2 := congrArg norm h
  simp at h2

/-! ### Steepest descent and leaving along a direction -/

example : IsSteepestDescentOn (fun x : ℝ => -x) Set.univ Set.univ id := by
  intro t _
  refine ⟨Set.mem_univ _, ?_⟩
  have hg : gradient (fun x : ℝ => -x) t = -1 := by
    rw [gradient_eq_deriv']
    simp
  simpa [hg] using hasDerivAt_id t

example : LeavesAlong (0 : ℝ) 1 (Set.Iio 0) Real.exp := by
  refine ⟨fun t _ => (Real.exp_pos t).ne', Real.tendsto_exp_atBot, ?_⟩
  have h : (fun t : ℝ => ‖Real.exp t - 0‖⁻¹ • (Real.exp t - 0)) = fun _ => (1 : ℝ) := by
    funext t
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), smul_eq_mul,
      inv_mul_cancel₀ (Real.exp_pos t).ne']
  rw [h]
  exact tendsto_const_nhds

/-! ### Level-set charts -/

private lemma origin_chart :
    IsLevelSetChartAt 1 ({0} : Set (EuclideanSpace ℝ (Fin 1))) 1 0 := by
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, id, contDiff_id.contDiffOn,
    fun x _ => ?_, ?_⟩
  · rw [fderiv_id]
    exact fun y => ⟨y, rfl⟩
  · ext x
    simp

example : IsEmbeddedSubmanifoldOfCodim 1 ({0} : Set (EuclideanSpace ℝ (Fin 1))) 1 := by
  intro p hp
  rw [Set.mem_singleton_iff] at hp
  subst hp
  exact origin_chart

/-! ### Coupling forms of the linear family $q\mapsto q_1Z+q_2X$ -/

private noncomputable def linFamily : (ℝ × ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (![![1, 0], ![0, -1]] : Fin 2 → Fin 2 → ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ)

private def frame : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private lemma linFamily_apply (q : ℝ × ℝ) : linFamily q = ![![q.1, q.2], ![q.2, -q.1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linFamily]

private lemma coupling_eq (p q : ℝ × ℝ) (i j : Fin 2) :
    couplingEntry (⇑linFamily) p frame i j q = linFamily q i j := by
  rw [couplingEntry, ContinuousLinearMap.fderiv, linFamily_apply]
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example (q : ℝ × ℝ) : conicalShift (⇑linFamily) 0 frame q = 0 ∧
    conicalForm₁ (⇑linFamily) 0 frame q = q.1 ∧ conicalForm₂ (⇑linFamily) 0 frame q = q.2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [conicalShift, conicalForm₁, conicalForm₂, coupling_eq, linFamily_apply]

example : IsTransverseConicalIntersectionAt (⇑linFamily) 0 0 := by
  have h0 : Matrix.of (linFamily 0) = 0 := by simp
  refine ⟨?_, frame, ⟨?_, ?_⟩, ?_⟩
  · rw [h0, Matrix.charpoly_zero, Fintype.card_fin]
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 2
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame, dotProduct, Fin.sum_univ_two]
  · intro i
    rw [h0]
    simp
  · intro a b h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp [conicalForm₁, conicalForm₂, coupling_eq, linFamily_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-! ### Symmetric matrices of coordinate families and repeated eigenvalues -/

example (n : ℕ) (a : SymCoords n) : (symMatrixOfCoords a).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [symMatrixOfCoords, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, not_le.mpr h]
  · rfl
  · simp [h.le, not_le.mpr h]

example : symMatrixOfCoords (n := 2) (fun p => (p.1.1 : ℝ) + 2 * (p.1.2 : ℝ)) 1 0 = 2 := by
  simp [symMatrixOfCoords]

example : HasRepeatedEigenvalue (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨0, ?_⟩
  rw [Matrix.charpoly_zero, Fintype.card_fin]
  simpa using (Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 2).ge

example : HasRepeatedEigenvalue (symMatrixOfCoords (0 : SymCoords 2)) := by
  have h : symMatrixOfCoords (0 : SymCoords 2) = 0 := by
    ext i j
    simp [symMatrixOfCoords]
  rw [h]
  refine ⟨0, ?_⟩
  rw [Matrix.charpoly_zero, Fintype.card_fin]
  simpa using (Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) 2).ge

end DomainsTest.Chemistry.PotentialEnergySurfaces.PESModels
