/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.LinearizedStability


/-!
# Exponential stability of linear differential equations

For a real square matrix and any seminorm with trivial kernel, Hurwitz stability is equivalent
to uniform exponential decay and to convergence of every forward-global solution to zero.
Solutions have derivatives within `[0, ∞)`, including the right derivative at zero.
The exponential decay condition is independent of the seminorm with trivial kernel.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
second edition, Springer, 1998, Appendix C.5, Proposition C.5.1, part 1, and Definition C.5.2,
pp. 491–492.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace MathlibExt.Analysis.ExponentialStabilityWanted

private def NormCopy (ι : Type*) := ι → ℝ

private theorem compare {ι : Type*} [Fintype ι] (p : Seminorm ℝ (ι → ℝ))
    (hp : ∀ v, p v = 0 → v = 0) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ (∀ v, p v ≤ C * ‖v‖) ∧ (∀ v, ‖v‖ ≤ D * p v) := by
  let _ : AddCommGroup (NormCopy ι) := inferInstanceAs (AddCommGroup (ι → ℝ))
  let _ : Module ℝ (NormCopy ι) := inferInstanceAs (Module ℝ (ι → ℝ))
  let n : AddGroupNorm (NormCopy ι) :=
    { toFun := fun v => p v
      map_zero' := map_zero p
      add_le' := fun v w => map_add_le_add p v w
      neg' := fun v => map_neg_eq_map p v
      eq_zero_of_map_eq_zero' := fun v h => hp v h }
  let : NormedAddCommGroup (NormCopy ι) := n.toNormedAddCommGroup
  let : NormedSpace ℝ (NormCopy ι) :=
    { norm_smul_le := fun c v => by
        change p (c • v) ≤ ‖c‖ * p v
        exact (map_smul_eq_mul p c v).le }
  let e : (ι → ℝ) ≃ₗ[ℝ] NormCopy ι :=
    { toEquiv := Equiv.refl _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := e.toContinuousLinearEquiv
  obtain ⟨C, hC, hb⟩ := f.toContinuousLinearMap.bound
  obtain ⟨D, hD, hd⟩ := f.symm.toContinuousLinearMap.bound
  refine ⟨C, D, hC, hD, ?_, ?_⟩
  · intro v
    have h := hb v
    change p v ≤ C * ‖v‖ at h
    exact h
  · intro v
    have h := hd (e v)
    change ‖v‖ ≤ D * p v at h
    exact h

private def decayEstimate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : Seminorm ℝ (ι → ℝ)) : Prop :=
  ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
    p (NormedSpace.exp (t • A) *ᵥ v) ≤ M * Real.exp (-(c * t)) * p v

private def normDecay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
    ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ M * Real.exp (-(c * t)) * ‖v‖

private theorem decay_iff_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : Seminorm ℝ (ι → ℝ))
    (hp : ∀ v, p v = 0 → v = 0) : decayEstimate A p ↔ normDecay A := by
  obtain ⟨C, D, hC, hD, hb, hd⟩ := compare p hp
  constructor
  · rintro ⟨M, c, hM, hc, he⟩
    refine ⟨D * M * C, c, mul_pos (mul_pos hD hM) hC, hc, ?_⟩
    intro t ht v
    calc
      ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ D * p (NormedSpace.exp (t • A) *ᵥ v) := hd _
      _ ≤ D * (M * Real.exp (-(c * t)) * p v) := mul_le_mul_of_nonneg_left (he t ht v) hD.le
      _ ≤ D * (M * Real.exp (-(c * t)) * (C * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb v) (mul_nonneg hM.le (Real.exp_pos _).le)) hD.le
      _ = (D * M * C) * Real.exp (-(c * t)) * ‖v‖ := by ring
  · rintro ⟨M, c, hM, hc, he⟩
    refine ⟨C * M * D, c, mul_pos (mul_pos hC hM) hD, hc, ?_⟩
    intro t ht v
    calc
      p (NormedSpace.exp (t • A) *ᵥ v) ≤ C * ‖NormedSpace.exp (t • A) *ᵥ v‖ := hb _
      _ ≤ C * (M * Real.exp (-(c * t)) * ‖v‖) := mul_le_mul_of_nonneg_left (he t ht v) hC.le
      _ ≤ C * (M * Real.exp (-(c * t)) * (D * p v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hd v) (mul_nonneg hM.le (Real.exp_pos _).le)) hC.le
      _ = (C * M * D) * Real.exp (-(c * t)) * p v := by ring

private theorem trajectory_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : normDecay A) (v : ι → ℝ) :
    Tendsto (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨M, c, hM, hc, he⟩ := h
  have ht : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact he t ht v)
  simpa using (ht.const_mul M).mul_const ‖v‖

private theorem trajectory_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  let f := LinearMap.toContinuousLinearMap A.toLin'
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) f t).clm_apply (hasDerivAt_const t v)
  have hExp (s : ℝ) (w : ι → ℝ) :
      (NormedSpace.exp (s • LinearMap.toContinuousLinearMap A.mulVecLin)) w =
        NormedSpace.exp (s • A) *ᵥ w := by
    simpa only [Matrix.toLin'_apply'] using Matrix.exp_to_clm A s w
  simpa [hExp, f] using h

private theorem trajectory_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (ξ : ℝ → ι → ℝ)
    (hξ : ∀ t, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) : ξ T = NormedSpace.exp (T • A) *ᵥ ξ 0 := by
  let f := LinearMap.toContinuousLinearMap A.toLin'
  have hc : ContinuousOn ξ (Set.Icc 0 T) := fun t ht =>
    (hξ t ht.1).continuousWithinAt.mono (fun _ h => h.1)
  have he : ContinuousOn (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ ξ 0) (Set.Icc 0 T) :=
    fun t _ => (trajectory_deriv A (ξ 0) t).continuousAt.continuousWithinAt
  have hu := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => f) (s := fun _ => Set.univ) (K := ‖f‖₊)
    (fun _ _ => f.lipschitzWith.lipschitzOnWith) hc
    (fun t ht => (hξ t ht.1).mono (fun _ h => le_trans ht.1 h))
    (fun _ _ => Set.mem_univ _) he
    (fun t _ => (trajectory_deriv A (ξ 0) t).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _) (by simp)
  exact hu ⟨hT, le_rfl⟩

private theorem hurwitz_of_solutions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (h : ∀ ξ : ℝ → ι → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t) →
        Tendsto ξ atTop (𝓝 0)) : A.IsHurwitz := by
  intro μ hμ
  let B := A.map (algebraMap ℝ ℂ)
  have hm : μ ∈ spectrum ℂ B.toLin' := by
    simpa only [Matrix.spectrum_toLin'] using hμ
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hm).exists_hasEigenvector
  have heigen : B *ᵥ z = μ • z := hz.apply_eq_smul
  let g : ℝ → ι → ℂ := fun t => Complex.exp ((t : ℂ) * μ) • z
  have hd (t : ℝ) : HasDerivAt g (B *ᵥ g t) t := by
    have hs := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const μ).cexp
    apply hasDerivAt_pi.mpr
    intro i
    have hi := hs.mul_const (z i)
    have hm : B *ᵥ g t = (Complex.exp ((t : ℂ) * μ) * μ) • z := by
      rw [Matrix.mulVec_smul, heigen, smul_smul]
    simpa [g, hm] using hi
  have hr (t : ℝ) : HasDerivAt (fun t => fun i => (g t i).re)
      (A *ᵥ (fun i => (g t i).re)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hd t) i)
    simpa [B, Matrix.mulVec, dotProduct, Complex.mul_re, Function.comp_def] using hi
  have hi (t : ℝ) : HasDerivAt (fun t => fun i => (g t i).im)
      (A *ᵥ (fun i => (g t i).im)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hd t) i)
    simpa [B, Matrix.mulVec, dotProduct, Complex.mul_im, Function.comp_def] using hi
  have hrl := h (fun t => fun i => (g t i).re) (fun t _ => (hr t).hasDerivWithinAt)
  have hil := h (fun t => fun i => (g t i).im) (fun t _ => (hi t).hasDerivWithinAt)
  have hgl : Tendsto g atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hri := tendsto_pi_nhds.mp hrl i
    have hii := tendsto_pi_nhds.mp hil i
    have hc := hri.ofReal.add (hii.ofReal.mul_const Complex.I)
    simpa [Complex.re_add_im] using hc
  obtain ⟨i, hzi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hn
    apply hz.2
    ext i
    simpa using not_exists.mp hn i
  have hlim := (tendsto_pi_nhds.mp hgl i).norm
  by_contra hn
  have hnonneg : 0 ≤ μ.re := le_of_not_gt hn
  have hlower : ∀ᶠ t : ℝ in atTop, ‖z i‖ ≤ ‖g t i‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change ‖z i‖ ≤ ‖Complex.exp ((t : ℂ) * μ) * z i‖
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg ht hnonneg))
  have hnz := ge_of_tendsto hlim hlower
  exact hzi (norm_le_zero_iff.mp (by simpa using hnz))

/-- **Hurwitz matrices and exponential decay of linear differential equations, as a statement.**
For a real square matrix
`A` on the finite-dimensional space `ι → ℝ` and any norm `p`, the following are equivalent:
`A` is Hurwitz; its exponential has a uniform bound `p (exp (t • A) *ᵥ v) ≤
M * Real.exp (-(c * t)) * p v` with `M, c > 0` for all nonnegative times and all vectors;
every forward-global solution of `ξ' = A *ᵥ ξ` converges to zero. A norm is represented by
a seminorm with trivial kernel. Solutions have derivatives within `[0, ∞)`, including the
right derivative at zero. The decay condition is independent of the chosen norm, since
all norms on a finite-dimensional real vector space are equivalent.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
second edition, Springer, 1998, Appendix C.5, Proposition C.5.1, part 1, and Definition C.5.2,
pp. 491–492. The Hurwitz-to-decay direction for the sup norm is
`Matrix.IsHurwitz.exists_norm_exp_smul_mulVec_le`. -/
public theorem isHurwitz_iff_exponential_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (p : Seminorm ℝ (ι → ℝ))
    (hp : ∀ v : ι → ℝ, p v = 0 → v = 0) :
    let decay : Seminorm ℝ (ι → ℝ) → Prop := fun q =>
      ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : ι → ℝ,
        q (NormedSpace.exp (t • A) *ᵥ v) ≤ M * Real.exp (-(c * t)) * q v
    (A.IsHurwitz ↔ decay p) ∧
      (decay p ↔ ∀ ξ : ℝ → ι → ℝ,
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t) →
          Tendsto ξ atTop (𝓝 0)) ∧
      (∀ q : Seminorm ℝ (ι → ℝ), (∀ v : ι → ℝ, q v = 0 → v = 0) →
        (decay p ↔ decay q))
    := by
  change (A.IsHurwitz ↔ decayEstimate A p) ∧
    (decayEstimate A p ↔ ∀ ξ : ℝ → ι → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t) →
        Tendsto ξ atTop (𝓝 0)) ∧
    (∀ q : Seminorm ℝ (ι → ℝ), (∀ v : ι → ℝ, q v = 0 → v = 0) →
      (decayEstimate A p ↔ decayEstimate A q))
  have hforward : A.IsHurwitz → decayEstimate A p := fun hA =>
    (decay_iff_norm A p hp).mpr hA.exists_norm_exp_smul_mulVec_le
  have hsolutions : decayEstimate A p → ∀ ξ : ℝ → ι → ℝ,
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ (A *ᵥ ξ t) (Set.Ici 0) t) →
        Tendsto ξ atTop (𝓝 0) := by
    intro hd ξ hξ
    have ht := trajectory_tendsto A ((decay_iff_norm A p hp).mp hd) (ξ 0)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (trajectory_unique A ξ hξ t ht).symm
  refine ⟨⟨hforward, fun hd => hurwitz_of_solutions A (hsolutions hd)⟩,
    ⟨hsolutions, fun h => hforward (hurwitz_of_solutions A h)⟩, ?_⟩
  intro q hq
  exact (decay_iff_norm A p hp).trans (decay_iff_norm A q hq).symm

end MathlibExt.Analysis.ExponentialStabilityWanted
