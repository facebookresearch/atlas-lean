/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Jacobi
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Smooth solutions of the sigma-2 equation on the unit ball of `ℝ⁴`

Directional derivatives, the second-derivative test along a line, orthonormal bases of
eigenvectors of the Hessian of a smooth function at a point, and the once and twice differentiated
sigma-2 equation (`IsSolution.jet`).
-/

@[expose] public section

open Set Metric Filter ContDiff Laplacian
open scoped Topology RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative `fderiv ℝ f x v` of `f` at `x` in the direction `v`, as a function of `x`. -/
noncomputable def pd (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

variable {U : Set E} {f g : E → ℝ} {x v w : E}

/-- If `f` is smooth on an open set `U`, its derivative in the direction `v` is smooth on `U`. -/
lemma contDiffOn_pd (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    ContDiffOn ℝ ∞ (pd v f) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma differentiableAt_fderiv (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)

/-- For `f` smooth on an open set, `pd v (pd w f)` there is the second derivative at `v` and `w`. -/
lemma pd_pd_eq (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    pd v (pd w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have h := (differentiableAt_fderiv hU hf hx).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  change fderiv ℝ (fun y => fderiv ℝ f y w) x v = _
  rw [h.fderiv]
  simp

/-- Two directional derivatives of a function which is smooth on an open set commute on this set. -/
lemma pd_comm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    pd v (pd w f) x = pd w (pd v f) x := by
  rw [pd_pd_eq hU hf hx, pd_pd_eq hU hf hx]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w

private lemma pd_congr (hU : IsOpen U) (h : EqOn f g U) (hx : x ∈ U) : pd v f x = pd v g x := by
  have : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  rw [pd, pd, this.fderiv_eq]

/-- Corollary of `HasFDerivAt.hasLineDerivAt`: for `f` smooth on an open set containing `x`, the
derivative of `s ↦ f (x + s • v)` at `0` is `pd v f x`. -/
lemma hasDerivAt_line (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (pd v f x) 0 :=
  ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v

private lemma tendsto_line (x v : E) : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
  have : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  simpa using this.tendsto 0

-- No regularity in other directions is needed.
/-- If `P` has a local maximum at `x` and the derivative `P1` along `v` near `x`, and if `P1` has
the derivative `P2` along `v` at `x`, then `P1 x = 0` and `P2 ≤ 0`. -/
lemma max_test {P P1 : E → ℝ} {P2 : ℝ} (hmax : IsLocalMax P x)
    (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s : ℝ => P (y + s • v)) (P1 y) 0)
    (h2 : HasDerivAt (fun s : ℝ => P1 (x + s • v)) P2 0) : P1 x = 0 ∧ P2 ≤ 0 := by
  have hline := tendsto_line x v
  set q : ℝ → ℝ := fun s => P (x + s • v) with hq
  have hq1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt q (P1 (x + s • v)) s := by
    filter_upwards [hline.eventually h1] with s hs
    have h4 : HasDerivAt (fun r : ℝ => P (x + s • v + r • v)) (P1 (x + s • v)) (s - s) := by
      rwa [sub_self]
    refine (h4.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp only [hq]
    congr 1
    module
  have hmaxq : IsLocalMax q 0 := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), P (x + s • v) ≤ P x := hline.eventually hmax
    filter_upwards [this] with s hs
    simpa [hq] using hs
  have hd1 : deriv q =ᶠ[𝓝 0] fun s => P1 (x + s • v) := by
    filter_upwards [hq1] with s hs using hs.deriv
  have hd0 : deriv q 0 = 0 := hmaxq.deriv_eq_zero
  have hP1 : P1 x = 0 := by
    have := hd1.eq_of_nhds
    rw [hd0] at this
    simpa using this.symm
  refine ⟨hP1, ?_⟩
  by_contra hcon
  push Not at hcon
  have hd2 : deriv (deriv q) 0 = P2 := by
    rw [hd1.deriv_eq]
    exact h2.deriv
  have hmin : IsLocalMin q 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd2]; exact hcon) hd0
      hq1.self_of_nhds.continuousAt
  have hconst : q =ᶠ[𝓝 0] fun _ => q 0 := by
    filter_upwards [hmaxq, hmin] with s h3 h4 using le_antisymm h3 h4
  have hd3 : deriv q =ᶠ[𝓝 0] fun _ => 0 := by
    have := hconst.deriv
    refine this.trans (Eventually.of_forall fun s => ?_)
    simp
  have hd4 : deriv (deriv q) 0 = 0 := by
    rw [hd3.deriv_eq]
    simp
  linarith

private lemma line_deriv_zero {f' c : ℝ} (hU : IsOpen U) (hx : x ∈ U) (hc : ∀ y ∈ U, f y = c)
    (h : HasDerivAt (fun s : ℝ => f (x + s • v)) f' 0) : f' = 0 := by
  have h1 : (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 0] fun _ => c := by
    filter_upwards [tendsto_line x v (hU.mem_nhds hx)] with s hs using hc _ hs
  exact (h.congr_of_eventuallyEq h1.symm).unique (hasDerivAt_const 0 c)

end General

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

local notation "𝔹" => ball (0 : ℝ⁴) 1

private lemma exists_eigenbasis_of_smooth {U : Set ℝ⁴} {f : ℝ⁴ → ℝ} {x : ℝ⁴} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    ∃ (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (l : Fin 4 → ℝ),
      ∀ i j, pd (e j) (pd (e i) f) x = if i = j then l i else 0 := by
  set A : ℝ⁴ →L[ℝ] ℝ⁴ :=
    InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ f) x) with hA
  have hA1 : ∀ v w, ⟪A v, w⟫ = pd v (pd w f) x := fun v w => by
    rw [hA, InnerProductSpace.continuousLinearMapOfBilin_apply, pd_pd_eq hU hf hx]
  have hsymm : (A : ℝ⁴ →ₗ[ℝ] ℝ⁴).IsSymmetric := fun v w => by
    change ⟪A v, w⟫ = ⟪v, A w⟫
    rw [hA1, real_inner_comm, hA1, pd_comm hU hf hx]
  have hn : Module.finrank ℝ ℝ⁴ = 4 := finrank_euclideanSpace_fin
  refine ⟨hsymm.eigenvectorBasis hn, hsymm.eigenvalues hn, fun i j => ?_⟩
  rw [pd_comm hU hf hx, ← hA1]
  have h1 : A (hsymm.eigenvectorBasis hn i)
      = (hsymm.eigenvalues hn i) • hsymm.eigenvectorBasis hn i :=
    hsymm.apply_eigenvectorBasis hn i
  rw [h1, real_inner_smul_left, (hsymm.eigenvectorBasis hn).inner_eq_ite]
  split_ifs <;> simp

-- This is the sigma-2 equation. The Hilbert-Schmidt norm `|D²u|` uses any orthonormal basis.
/-- Smooth solution of `(Δ u)² - |D²u|² = 2` on the unit ball with `Δ u > 0` and `|u|, ‖Du‖ ≤ Λ`. -/
structure IsSolution (u : ℝ⁴ → ℝ) (Λ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u 𝔹
  abs_le : ∀ x ∈ 𝔹, |u x| ≤ Λ
  grad_le : ∀ x ∈ 𝔹, ‖fderiv ℝ u x‖ ≤ Λ
  pos : ∀ x ∈ 𝔹, 0 < Δ u x
  eqn : ∀ x ∈ 𝔹, ∀ e : OrthonormalBasis (Fin 4) ℝ ℝ⁴,
    Δ u x ^ 2 - ∑ i, ∑ j, (pd (e j) (pd (e i) u) x) ^ 2 = 2

namespace IsSolution

variable {u : ℝ⁴ → ℝ} {Λ : ℝ} {x : ℝ⁴}

/-- On the unit ball, the Laplacian of a solution is the sum of its second derivatives along any
orthonormal basis. -/
lemma lap_eq (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹) :
    Δ u x = ∑ i, pd (e i) (pd (e i) u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_pd_eq isOpen_ball h.smooth hx, iteratedFDeriv_two_apply]
  simp

/-- The Laplacian of a solution is smooth on the open unit ball. -/
lemma smooth_lap (h : IsSolution u Λ) : ContDiffOn ℝ ∞ (Δ u) 𝔹 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h1 : ContDiffOn ℝ ∞ (fun x => ∑ i, pd (e i) (pd (e i) u) x) 𝔹 :=
    ContDiffOn.sum fun i _ => contDiffOn_pd isOpen_ball (contDiffOn_pd isOpen_ball h.smooth _) _
  exact h1.congr fun x hx => h.lap_eq e hx

/-- At a point of the unit ball, the Hessian of a solution is diagonal in an orthonormal basis. -/
lemma exists_eigenbasis (h : IsSolution u Λ) (hx : x ∈ 𝔹) :
    ∃ (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (l : Fin 4 → ℝ),
      ∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0 :=
  exists_eigenbasis_of_smooth isOpen_ball h.smooth hx

private lemma pd4_comm (h : IsSolution u Λ) (hx : x ∈ 𝔹) (a b : ℝ⁴) :
    pd a (pd a (pd b (pd b u))) x = pd b (pd b (pd a (pd a u))) x := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have s2 : ∀ v w, ContDiffOn ℝ ∞ (pd v (pd w u)) 𝔹 := fun v w => contDiffOn_pd hU (s1 w) v
  calc pd a (pd a (pd b (pd b u))) x
      = pd a (pd b (pd a (pd b u))) x := pd_congr hU (fun y hy => pd_comm hU (s1 b) hy) hx
    _ = pd b (pd a (pd a (pd b u))) x := pd_comm hU (s2 a b) hx
    _ = pd b (pd a (pd b (pd a u))) x :=
        pd_congr hU (fun y hy => pd_congr hU (fun z hz => pd_comm hU h.smooth hz) hy) hx
    _ = pd b (pd b (pd a (pd a u))) x := pd_congr hU (fun y hy => pd_comm hU (s1 a) hy) hx

/-- On the unit ball, for a solution `u` and an orthonormal basis `e`, `pd v (Δ u)` is the sum of
the derivatives `pd v (pd (e i) (pd (e i) u))`. -/
lemma pd_lap (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹) (v : ℝ⁴) :
    pd v (Δ u) x = ∑ i, pd v (pd (e i) (pd (e i) u)) x := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s2 : ∀ v w, ContDiffOn ℝ ∞ (pd v (pd w u)) 𝔹 :=
    fun v w => contDiffOn_pd hU (contDiffOn_pd hU h.smooth w) v
  rw [pd_congr hU (fun y hy => h.lap_eq e hy) hx]
  refine HasDerivAt.unique (hasDerivAt_line hU (ContDiffOn.sum fun i _ => s2 _ _) hx v) ?_
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_line hU (s2 _ _) hx v

private lemma pd_pd_lap (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹)
    (v : ℝ⁴) : pd v (pd v (Δ u)) x = ∑ i, pd v (pd v (pd (e i) (pd (e i) u))) x := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s3 : ∀ v w z, ContDiffOn ℝ ∞ (pd v (pd w (pd z u))) 𝔹 :=
    fun v w z => contDiffOn_pd hU (contDiffOn_pd hU (contDiffOn_pd hU h.smooth z) w) v
  rw [pd_congr hU (fun y hy => h.pd_lap e hy v) hx]
  refine HasDerivAt.unique (hasDerivAt_line hU (ContDiffOn.sum fun i _ => s3 _ _ _) hx v) ?_
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_line hU (s3 _ _ _) hx v

-- The equation differentiated once.
private lemma eqn_one (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹)
    (v : ℝ⁴) : Δ u x * pd v (Δ u) x
      - ∑ i, ∑ j, pd (e j) (pd (e i) u) x * pd v (pd (e j) (pd (e i) u)) x = 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s2 : ∀ v w, ContDiffOn ℝ ∞ (pd v (pd w u)) 𝔹 :=
    fun v w => contDiffOn_pd hU (contDiffOn_pd hU h.smooth w) v
  have hT := hasDerivAt_line hU h.smooth_lap hx v
  have h1 := (hT.pow 2).sub (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hasDerivAt_line hU (s2 (e j) (e i)) hx v).pow 2)
  have h2 := line_deriv_zero (f := fun y => Δ u y ^ 2 - ∑ i, ∑ j, (pd (e j) (pd (e i) u) y) ^ 2)
    hU hx (fun y hy => h.eqn y hy e) h1
  simp only [zero_smul, add_zero] at h2
  have h3 : ∑ i, ∑ j, (((2 : ℕ) : ℝ) * pd (e j) (pd (e i) u) x ^ (2 - 1) *
      pd v (pd (e j) (pd (e i) u)) x)
      = 2 * ∑ i, ∑ j, pd (e j) (pd (e i) u) x * pd v (pd (e j) (pd (e i) u)) x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3] at h2
  push_cast at h2
  linarith

-- The equation differentiated twice in the same direction.
private lemma eqn_two (h : IsSolution u Λ) (e : OrthonormalBasis (Fin 4) ℝ ℝ⁴) (hx : x ∈ 𝔹)
    (v : ℝ⁴) : pd v (Δ u) x ^ 2 + Δ u x * pd v (pd v (Δ u)) x
      - ∑ i, ∑ j, (pd v (pd (e j) (pd (e i) u)) x ^ 2
        + pd (e j) (pd (e i) u) x * pd v (pd v (pd (e j) (pd (e i) u))) x) = 0 := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s2 : ∀ v w, ContDiffOn ℝ ∞ (pd v (pd w u)) 𝔹 :=
    fun v w => contDiffOn_pd hU (contDiffOn_pd hU h.smooth w) v
  have hT := hasDerivAt_line hU h.smooth_lap hx v
  have hT1 := hasDerivAt_line hU (contDiffOn_pd hU h.smooth_lap v) hx v
  have h1 := (hT.mul hT1).sub (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hasDerivAt_line hU (s2 (e j) (e i)) hx v).mul
        (hasDerivAt_line hU (contDiffOn_pd hU (s2 (e j) (e i)) v) hx v))
  have h2 := line_deriv_zero (f := fun y => Δ u y * pd v (Δ u) y
      - ∑ i, ∑ j, pd (e j) (pd (e i) u) y * pd v (pd (e j) (pd (e i) u)) y)
    hU hx (fun y hy => h.eqn_one e hy v) h1
  simp only [zero_smul, add_zero] at h2
  rw [← h2]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- At a point of the unit ball, the derivatives of a solution in an orthonormal eigenbasis of its
Hessian form a `HessianJet`. -/
lemma jet (h : IsSolution u Λ) (hx : x ∈ 𝔹) {e : OrthonormalBasis (Fin 4) ℝ ℝ⁴} {l : Fin 4 → ℝ}
    (hl : ∀ i j, pd (e j) (pd (e i) u) x = if i = j then l i else 0) :
    HessianJet l (Δ u x) (fun i j k => pd (e k) (pd (e j) (pd (e i) u)) x)
      (fun i => pd (e i) (pd (e i) (Δ u)) x) := by
  have hU : IsOpen 𝔹 := isOpen_ball
  have s1 : ∀ v, ContDiffOn ℝ ∞ (pd v u) 𝔹 := fun v => contDiffOn_pd hU h.smooth v
  have htr : Δ u x = ∑ i, l i := by
    rw [h.lap_eq e hx]
    exact Finset.sum_congr rfl fun i _ => by rw [hl]; simp
  refine ⟨⟨htr, h.pos x hx, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← h.eqn x hx e]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hl]
  · intro i j k
    exact pd_congr hU (fun y hy => pd_comm hU h.smooth hy) hx
  · intro i j k
    exact pd_comm hU (s1 _) hx
  · intro k
    have h1 := h.eqn_one e hx (e k)
    rw [h.pd_lap e hx] at h1
    simp only [hl, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 : ∀ k, _ := fun k => h.eqn_two e hx (e k)
    have h2 := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) => h1 k
    have h3 : ∀ i, pd (e i) (pd (e i) (Δ u)) x
        = ∑ k, pd (e k) (pd (e k) (pd (e i) (pd (e i) u))) x := fun i => by
      rw [h.pd_pd_lap e hx]
      exact Finset.sum_congr rfl fun k _ => h.pd4_comm hx _ _
    simp only [hl, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, h.pd_lap e hx] at h2
    have h4 : ∑ k, ∑ i, l i * pd (e k) (pd (e k) (pd (e i) (pd (e i) u))) x
        = ∑ i, l i * pd (e i) (pd (e i) (Δ u)) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h3 i, Finset.mul_sum]
    have h5 : ∑ k, ∑ i, ∑ j, pd (e k) (pd (e j) (pd (e i) u)) x ^ 2
        = ∑ i, ∑ j, ∑ k, pd (e k) (pd (e j) (pd (e i) u)) x ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h4, h5, ← Finset.mul_sum] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

/-- The Laplacian of a solution is at least `1` on the open unit ball. -/
lemma one_le_lap (h : IsSolution u Λ) (hx : x ∈ 𝔹) : 1 ≤ Δ u x := by
  obtain ⟨e, l, hl⟩ := h.exists_eigenbasis hx
  exact (h.jet hx hl).one_le

end IsSolution

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
