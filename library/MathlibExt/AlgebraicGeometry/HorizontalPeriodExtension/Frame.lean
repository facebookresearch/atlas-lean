/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.SmoothProjection
import MathlibExt.LinearAlgebra.Dual.EvaluationMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinates of frames

Rows index the spanning vectors. We extend coordinate functionals off the
span, and make them differentiable at a point by inverting an operator on the
ambient space.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {L : Submodule ℂ F} {s : ι → F} {l : ι → F →L[ℂ] ℂ}

/-- An independent family in the ambient space whose span is the given subspace. -/
structure IsFrame (L : Submodule ℂ F) (s : ι → F) : Prop where
  independent : LinearIndependent ℂ s
  span : L = Submodule.span ℂ (Set.range s)

/-- Continuous complex-linear functionals satisfying `l i (s j) = δᵢⱼ` on the given family. -/
def IsDual (s : ι → F) (l : ι → F →L[ℂ] ℂ) : Prop :=
  ∀ i j, l i (s j) = if j = i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
/-- Each member of a frame belongs to the specified space by `Submodule.subset_span`. -/
theorem IsFrame.mem (h : IsFrame L s) (i : ι) : s i ∈ L := by
  rw [h.span]
  exact Submodule.subset_span ⟨i, rfl⟩

omit [DecidableEq ι] in
/-- For a frame with finite index type, the dimension of its span equals the number of
vectors by `finrank_span_eq_card`. -/
theorem IsFrame.finrank (h : IsFrame L s) : Module.finrank ℂ L = Fintype.card ι := by
  rw [h.span, finrank_span_eq_card h.independent]

omit [Fintype ι] in
/-- In finite dimension an independent family admits continuous coordinate functionals on the
ambient space, by `Module.linearIndependent_iff_surjective_pi_eval` applied to the coordinate
unit vectors. -/
theorem exists_dual [FiniteDimensional ℂ F] (h : LinearIndependent ℂ s) :
    ∃ l : ι → F →L[ℂ] ℂ, IsDual s l := by
  have : Finite ι := h.finite
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have he := (Module.linearIndependent_iff_surjective_pi_eval _).mp
    (h.comp e.symm e.symm.injective)
  choose f hf using fun i : ι => he (fun j => if e.symm j = i then 1 else 0)
  refine ⟨fun i => (f i).toContinuousLinearMap, fun i j => ?_⟩
  have hval := congrFun (hf i) (e j)
  change f i (s (e.symm (e j))) = if e.symm (e j) = i then 1 else 0 at hval
  rw [e.symm_apply_apply] at hval
  exact hval

/-- Expansion in a frame by any family of coordinate functionals on it. -/
theorem IsFrame.expand (h : IsFrame L s) (hl : IsDual s l) {x : F} (hx : x ∈ L) :
    ∑ i, l i x • s i = x := by
  unfold IsDual at hl
  rw [h.span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp [hl, ite_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a y _ hy =>
    simp only [map_smul, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, hy]

omit [Fintype ι] in
/-- Near a point where the values of finitely many complex differentiable
curves in a finite-dimensional space are independent, their coordinate
functionals can be chosen differentiable at the point. -/
theorem moving_dual [Finite ι] [FiniteDimensional ℂ F] {z : ℂ} {s : ι → ℂ → F}
    (ds : ∀ i, DifferentiableAt ℂ (s i) z)
    (hs : LinearIndependent ℂ (fun i => s i z)) :
    ∃ l : ι → ℂ → F →L[ℂ] ℂ, (∀ i, DifferentiableAt ℂ (l i) z) ∧
      ∀ᶠ t in nhds z, IsDual (fun i => s i t) (fun i => l i t) := by
  let := Fintype.ofFinite ι
  obtain ⟨l, hl⟩ := exists_dual hs
  unfold IsDual at hl
  let B i := ContinuousLinearMap.smulRightL ℂ F F (l i)
  let M (t : ℂ) := (1 : F →L[ℂ] F) + ∑ i, B i (s i t - s i z)
  have d : DifferentiableAt ℂ M z := (differentiableAt_const _).add
    (DifferentiableAt.fun_sum (A := fun i t => B i (s i t - s i z))
      fun i _ => (B i).differentiableAt.comp z ((ds i).sub_const _))
  have act (j : ι) (t : ℂ) : M t (s j z) = s j t := by
    change s j z + (∑ i, B i (s i t - s i z)) (s j z) = _
    rw [sum_apply]
    change s j z + ∑ i, l i (s j z) • (s i t - s i z) = _
    simp [hl, ite_smul]
  have mz : M z = 1 := by simp [M]
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hi : ContDiffAt ℂ 1 Ring.inverse (M z) := by
    rw [mz]
    exact contDiffAt_ringInverse ℂ (1 : (F →L[ℂ] F)ˣ)
  refine ⟨fun i t => (l i).comp (Ring.inverse (M t)), fun i =>
    (differentiableAt_const _).clm_comp ((hi.differentiableAt (by decide)).comp z d), ?_⟩
  filter_upwards [d.continuousAt.eventually (Units.isOpen.eventually_mem
    (show IsUnit (M z) by rw [mz]; exact isUnit_one))] with t ht
  intro i j
  change l i (Ring.inverse (M t) (s j t)) = _
  rw [← act, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ ht]
  exact hl i j

omit [Fintype ι] in
/-- A family admitting coordinate functionals is linearly independent by
`LinearIndependent.of_pairwise_dual_eq_zero_one`. -/
theorem IsDual.independent (h : IsDual s l) : LinearIndependent ℂ s :=
  LinearIndependent.of_pairwise_dual_eq_zero_one s (fun i => (l i).toLinearMap)
    (fun i j hij => (h i j).trans (ite_eq_right hij.symm))
    (fun i => (h i i).trans (ite_eq_left rfl))

/-- Row combinations of vectors with matrix coefficients. -/
def combine (A : Matrix κ ι ℂ) (s : ι → F) (j : κ) : F := ∑ i, A j i • s i

/-- The matrix of values of a family of continuous functionals on a family of vectors.
The rows correspond to vectors. -/
def samples (s : ι → F) (l : κ → F →L[ℂ] ℂ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => l j (s i)

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- Evaluating linear functionals on row combinations corresponds to left multiplication. -/
theorem samples_combine {η : Type*} (A : Matrix κ ι ℂ) (s : ι → F) (m : η → F →L[ℂ] ℂ) :
    samples (combine A s) m = A * samples s m := by
  ext i j
  simp [samples, combine, Matrix.mul_apply]

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
/-- A continuous linear map commutes with row combinations. -/
theorem map_combine (A : Matrix κ ι ℂ) (s : ι → F) (f : F →L[ℂ] G) :
    (fun j => f (combine A s j)) = combine A (fun i => f (s i)) := by
  funext i
  simp [combine]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Successive row combinations compose by matrix multiplication. -/
theorem combine_mul {η : Type*} (A : Matrix η κ ℂ) (B : Matrix κ ι ℂ) (s : ι → F) :
    combine (A * B) s = combine A (combine B s) := by
  funext i
  simp only [combine, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- The identity matrix leaves a family of vectors unchanged. -/
theorem combine_one (s : ι → F) : combine (1 : Matrix ι ι ℂ) s = s := by
  funext i
  simp [combine, Matrix.one_apply, ite_smul]

omit [Fintype ι] in
/-- A family of functionals is dual to the vectors exactly when their matrix of
values is the identity. -/
theorem isDual_iff_samples : IsDual s l ↔ samples s l = 1 := by
  constructor
  · intro h
    ext i j
    rw [Matrix.one_apply]
    exact h j i
  · intro h i j
    change samples s l j i = _
    rw [h, Matrix.one_apply]

omit [Fintype κ] [DecidableEq κ] in
/-- Each family in the span of a frame is recovered from its values against
dual functionals. -/
theorem IsFrame.recover (h : IsFrame L s) (hl : IsDual s l)
    {u : κ → F} (hu : ∀ i, u i ∈ L) : combine (samples u l) s = u :=
  funext fun i => h.expand hl (hu i)

/-- In finite dimension, two frames for the same space with the same finite index type differ
by an invertible row combination. -/
theorem IsFrame.transition [FiniteDimensional ℂ F] (h : IsFrame L s) {u : ι → F}
    (hu : IsFrame L u) : ∃ A : Matrix ι ι ℂ, A.det ≠ 0 ∧ combine A s = u := by
  obtain ⟨l, hl⟩ := exists_dual h.independent
  obtain ⟨m, hm⟩ := exists_dual hu.independent
  have heq := h.recover hl hu.mem
  refine ⟨samples u l, ?_, heq⟩
  have he := samples_combine (samples u l) s m
  rw [heq, isDual_iff_samples.mp hm] at he
  have hd := congrArg Matrix.det he
  rw [Matrix.det_one, Matrix.det_mul] at hd
  exact left_ne_zero_of_mul (hd.symm.trans_ne one_ne_zero)

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
