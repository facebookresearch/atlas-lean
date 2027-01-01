/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.TimeDerivative
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # The negative Neumann norm

Keep a function and its weak partials in the ambient Hilbert sum. The weak partial
identities describe a closed subspace. Projection of `(f,0)` onto this graph represents
pairing the value coordinate against `f`, without any boundary regularity theorem.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set WithLp
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

noncomputable section

variable {n : ℕ} (Ω : Set (E n))
local notation "ν" => volume.restrict Ω

/-- Real square-integrable classes on the spatial domain. -/
public abbrev H := Lp ℝ 2 ν

/-- The Hilbert sum of one value and `n` partials, each in `L²(Ω)`. -/
public abbrev V := WithLp 2 (H Ω × PiLp 2 (fun _ : Fin n => H Ω))

/-- Pack a field and the given `n` functions into the Hilbert sum, setting any coordinate
that is not square-integrable to zero. -/
@[expose] public def jet (u : E n → ℝ) (Du : Fin n → E n → ℝ) : V Ω :=
  toLp 2 (pack ν u, toLp 2 fun i => pack ν (Du i))

/-- The subspace cut out by the weak partial identities for all spatial tests on `Ω`. -/
@[expose] public def graph : Submodule ℝ (V Ω) where
  carrier := {w | ∀ i ψ, IsTestFunctionOn Ω ψ →
    ⟪w.fst, pack ν (partialDeriv i ψ)⟫ = -⟪w.snd i, pack ν ψ⟫}
  zero_mem' := by
    intro i ψ _
    change ⟪(0 : H Ω), _⟫ = -⟪(0 : H Ω), _⟫
    simp
  add_mem' := by
    intro x y hx hy i ψ hψ
    change ⟪x.fst + y.fst, _⟫ = -⟪x.snd i + y.snd i, _⟫
    rw [inner_add_left, inner_add_left, hx i ψ hψ, hy i ψ hψ, neg_add]
  smul_mem' := by
    intro r x hx i ψ hψ
    change ⟪r • x.fst, _⟫ = -⟪r • x.snd i, _⟫
    rw [real_inner_smul_left, real_inner_smul_left, hx i ψ hψ, mul_neg]

private lemma closed_graph : IsClosed (graph Ω : Set (V Ω)) := by
  change IsClosed {w : V Ω | ∀ i ψ, IsTestFunctionOn Ω ψ →
    ⟪w.fst, pack ν (partialDeriv i ψ)⟫ = -⟪w.snd i, pack ν ψ⟫}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun ψ => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((WithLp.continuous_fst 2 _ _).inner continuous_const)
    ((((PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_snd 2 _ _)).inner
      continuous_const).neg)

private instance instGraphComplete : CompleteSpace (graph Ω) :=
  completeSpace_coe_iff_isComplete.mpr (closed_graph Ω).isComplete

/-- Orthogonally project `(f,0)` onto the weak gradient graph in the Hilbert sum. -/
public def J : H Ω →L[ℝ] V Ω :=
  (graph Ω).starProjection.comp ((prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _))

variable {Ω} {u : E n → ℝ} {Du : Fin n → E n → ℝ}

/-- For square-integrable coordinates, membership of the packed jet in the graph is
exactly the weak gradient condition. -/
public theorem jet_mem_iff (hu : MemLp u 2 ν) (hd : ∀ i, MemLp (Du i) 2 ν) :
    jet Ω u Du ∈ graph Ω ↔ IsWeakGradient Ω u Du := by
  have hψ (i : Fin n) (ψ : E n → ℝ) (h : IsTestFunctionOn Ω ψ) :
      (⟪pack ν u, pack ν (partialDeriv i ψ)⟫ = -⟪pack ν (Du i), pack ν ψ⟫) ↔
      (∫ x in Ω, u x * partialDeriv i ψ x) = -∫ x in Ω, Du i x * ψ x := by
    have hm : MemLp (partialDeriv i ψ) 2 ν :=
      ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (h.2.1.fderiv_apply ℝ _)
    rw [inner_pack hu hm, inner_pack (hd i) (h.1.continuous.memLp_of_hasCompactSupport h.2.1)]
  exact ⟨fun h => ⟨hu, fun i => ⟨hd i, fun ψ hs => (hψ i ψ hs).mp (h i ψ hs)⟩⟩,
    fun h i ψ hs => (hψ i ψ hs).mpr ((h.2 i).2 ψ hs)⟩

/-- The canonical representatives of the coordinates of a graph vector are a function
with its weak gradient. -/
public theorem weak_of_mem {w : V Ω} (hw : w ∈ graph Ω) :
    IsWeakGradient Ω w.fst (fun i => w.snd i) := by
  refine (jet_mem_iff (Lp.memLp w.fst) (fun i => Lp.memLp (w.snd i))).mp ?_
  have he (f : H Ω) : pack ν f = f := by rw [pack_eq (Lp.memLp f), Lp.toLp_coeFn]
  simp only [jet, he]
  exact hw

/-- By `Submodule.starProjection_apply_mem`, the projected vector belongs to the weak
gradient graph. -/
public lemma J_mem (f : H Ω) : J Ω f ∈ graph Ω :=
  (graph Ω).starProjection_apply_mem (toLp 2 (f, 0))

/-- By `Submodule.starProjection_inner_eq_zero`, pairing the projected vector with a graph
vector pairs the original function with the value coordinate in `L²`. -/
public lemma J_inner (f : H Ω) {w : V Ω} (hw : w ∈ graph Ω) : ⟪J Ω f, w⟫ = ⟪f, w.fst⟫ := by
  have h := Submodule.starProjection_inner_eq_zero (toLp 2 (f, 0)) w hw
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply] at h
  change ⟪f, w.fst⟫ + ⟪(0 : PiLp 2 (fun _ : Fin n => H Ω)), w.snd⟫ = ⟪J Ω f, w⟫ at h
  simpa only [inner_zero_left, add_zero] using h.symm

/-- By `Submodule.norm_starProjection_apply_le`, the negative norm of an `L²` class is at
most its `L²` norm. -/
public lemma J_norm_le (f : H Ω) : ‖J Ω f‖ ≤ ‖f‖ :=
  ((graph Ω).norm_starProjection_apply_le (toLp 2 (f, 0))).trans_eq (norm_toLp_fst 2 _ _ f)

/-- On the weak gradient graph the squared `L²` norm of the value is bounded by the
product of its negative norm and the full graph norm. -/
public lemma interpolation {w : V Ω} (hw : w ∈ graph Ω) :
    ‖w.fst‖ ^ 2 ≤ ‖J Ω w.fst‖ * ‖w‖ := by
  rw [← real_inner_self_eq_norm_sq, ← J_inner _ hw]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

end

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
