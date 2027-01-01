/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMCondLaw
public import MathlibExt.LinearAlgebra.Matrix.LowRankPairing
public import MathlibExt.Probability.RandomMatrix.SubexponentialEntries
public import MathlibExt.Probability.RegularExponentialFamilyCurvature

/-!
# Estimation error of the joint maximum likelihood estimate in a confounded GLM

Theorem 2 of Du, Wasserman and Roeder bounds the error of the first step of the GCATE algorithm.
Under the sampling model `IsConfoundedSample` and the boundedness of the true natural parameters
(Assumption 1), every estimate `Θ̂₀` that is feasible for the joint maximum likelihood problem
(3.4) and whose likelihood is at least that of the truth satisfies
`‖Θ̂₀ - Θ*‖_F ≤ K √((d + r) max(n, p, δ³))` and `‖(Θ̂₀)_j - Θ*_j‖₂ ≤ K √((d + r) max(n, δ³))`
for every column `j`, with `K` depending on `F` and the fixed `C > 1` and `δ > 1` only, outside an
event of probability at most `(n + p)^(-δ) + (n p)^(-δ) + (1 - ι)`.

## Main statements

* `WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted.jointMLE_estimation_error`: Theorem 2.

## Proof

On the event that every true natural parameter lies in `R_C` (`boundedDomain`), which has
probability at least `ι`:

* All entries of `Θ̂₀` and `Θ*` lie in a compact interval inside the natural parameter domain. On
  it the Bregman divergence of the log-partition function `A` is at least `κ / 2` times the squared
  distance, for some `κ > 0` (`MathlibExt.Probability.RegularExpFamily.exists_bregman_lower_bound`).
* The likelihood inequality gives `κ / 2 ‖Θ̂₀ - Θ*‖_F² ≤ ⟨E, Θ̂₀ - Θ*⟩` for the noise matrix
  `E = Y - A'(Θ*)`. Since `Θ̂₀ - Θ* = M Rᵀ` with `M = [X, Ŵ₀, W]` of `d + 2 r` columns,
  `⟨E, Θ̂₀ - Θ*⟩ ≤ √((d + 2 r) T) ‖Θ̂₀ - Θ*‖_F` when `‖Eᵀ u‖² ≤ T ‖u‖²` for every `u`
  (`MathlibExt.LinearAlgebra.Matrix.sum_mul_le_of_eq_mul_transpose`).
* Given `(X, W)`, the entries of `E` are independent, centred and sub-exponential with parameters
  that depend only on `F` and `C`
  (`MathlibExt.Probability.RegularExpFamily.exists_hasSubexponentialMGF_sub_deriv`). So
  `‖Eᵀ u‖² ≤ K₀² max(n, p) ‖u‖²` for every `u` outside an event of conditional probability at most
  `(n + p)^(-δ) + (n p)^(-δ)` (`MathlibExt.Probability.RandomMatrix.exists_measureReal_quad_gt_le`,
  `Domains.Biology.Omics.ConfoundedGLM.measureReal_le_of_condLaw`).
* The column bound follows from `|θ| ≤ C` on `R_C`.

The proof uses neither Assumptions 2 and 3, nor the sparsity and row bounds of Assumption 1, nor
`n p ≥ 3`; the theorem follows from a general form without them. It follows the outline of the
source's Appendix B.1. The curvature constant `κ`, the bound on the noise matrix and the column
bound are derived here: `κ` comes from the normalization of the family (`A''(θ)` is the variance of
the law with natural parameter `θ`), the noise bound comes from the moment method of
`MathlibExt.Probability.RandomMatrix`, and the column bound comes from the box `R_C`.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 3.1, Theorem 2, and Appendix B.1.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability Domains.Biology.Omics.ConfoundedGLM
open scoped NNReal

namespace Domains.Biology.Omics.ConfoundedGLM

-- The points at distance at least `C⁻¹` from every point outside the domain form a closed set.
private theorem isClosed_setOf_forall_notMem_domain (F : RegularExpFamily) (C : ℝ) :
    IsClosed {θ : ℝ | ∀ b ∉ F.domain, C⁻¹ ≤ |θ - b|} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

/-- The bounded parameter set `R_C` lies in a compact interval whose `1/(2C)`-neighbourhood is
inside the natural parameter domain. -/
private theorem exists_Icc_boundedDomain (F : RegularExpFamily) {C : ℝ} (hC : 0 < C) :
    ∃ a b : ℝ, (∀ θ ∈ boundedDomain F C, θ ∈ Set.Icc a b) ∧
      Set.Icc (a - 1 / (2 * C)) (b + 1 / (2 * C)) ⊆ F.domain := by
  rcases (boundedDomain F C).eq_empty_or_nonempty with hS | hS
  · refine ⟨1 + 2 * (1 / (2 * C)), 0, by simp [hS], fun x hx => ?_⟩
    linarith [hx.1.trans hx.2]
  have hclosed : IsClosed (boundedDomain F C) := by
    have heq : boundedDomain F C =
        {θ | |θ| ≤ C} ∩ {θ : ℝ | ∀ b ∉ F.domain, C⁻¹ ≤ |θ - b|} := by
      ext θ
      refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨?_, h⟩⟩
      by_contra hθ
      have h0 := h.2 θ hθ
      rw [sub_self, abs_zero] at h0
      linarith [inv_pos.mpr hC]
    rw [heq]
    exact (isClosed_le continuous_abs continuous_const).inter
      (isClosed_setOf_forall_notMem_domain F C)
  have hcpt : IsCompact (boundedDomain F C) :=
    isCompact_Icc.of_isClosed_subset hclosed fun θ hθ => abs_le.mp hθ.2.1
  have ha := hcpt.sInf_mem hS
  have hb := hcpt.sSup_mem hS
  have hhalf : 1 / (2 * C) < C⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ hC (by linarith)
  refine ⟨sInf (boundedDomain F C), sSup (boundedDomain F C),
    fun θ hθ => ⟨csInf_le hcpt.bddBelow hθ, le_csSup hcpt.bddAbove hθ⟩, fun x hx => ?_⟩
  by_contra hx'
  rcases lt_or_ge x (sInf (boundedDomain F C)) with hxa | hxa
  · have h := ha.2.2 x hx'
    rw [abs_of_pos (sub_pos.mpr hxa)] at h
    linarith [hx.1]
  rcases le_or_gt x (sSup (boundedDomain F C)) with hxb | hxb
  · exact hx' (F.convex_domain.ordConnected.out ha.1 hb.1 ⟨hxa, hxb⟩)
  · have h := hb.2.2 x hx'
    rw [abs_of_neg (sub_neg.mpr hxb)] at h
    linarith [hx.2]

/-- The bounded parameter set `R_C` is measurable. -/
private theorem measurableSet_boundedDomain (F : RegularExpFamily) (C : ℝ) :
    MeasurableSet (boundedDomain F C) := by
  exact F.isOpen_domain.measurableSet.inter
    ((isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_setOf_forall_notMem_domain F C).measurableSet)

-- Uncurrying sends the nested product measure to the product measure indexed by pairs.
private theorem measurePreserving_uncurry_pi_pi {n p : ℕ} (m : Fin n → Fin p → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (m i j)] :
    MeasurePreserving Function.uncurry (Measure.pi fun i => Measure.pi fun j => m i j)
      (Measure.pi fun e : Fin n × Fin p => m e.1 e.2) := by
  refine ⟨measurable_uncurry, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_uncurry (MeasurableSet.univ_pi hs)]
  have hpre : Function.uncurry ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext y
    simp [Prod.forall]
  simp only [hpre, Measure.pi_pi, Fintype.prod_prod_type]

/-- Under a nested product of probability measures, the shifted coordinates are independent. -/
private theorem iIndepFun_pi_pi_sub {n p : ℕ} (m : Fin n → Fin p → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (m i j)] (c : Fin n × Fin p → ℝ) :
    iIndepFun (fun (e : Fin n × Fin p) (y : Fin n → Fin p → ℝ) => y e.1 e.2 - c e)
      (Measure.pi fun i => Measure.pi fun j => m i j) := by
  have hu := measurePreserving_uncurry_pi_pi m
  have hsub : ∀ e : Fin n × Fin p, Measurable fun x : ℝ => x - c e := fun e => by fun_prop
  have hcoord : ∀ e : Fin n × Fin p, MeasurePreserving (fun y : Fin n → Fin p → ℝ => y e.1 e.2)
      (Measure.pi fun i => Measure.pi fun j => m i j) (m e.1 e.2) :=
    fun e => (measurePreserving_eval (fun e : Fin n × Fin p => m e.1 e.2) e).comp hu
  have hg : MeasurePreserving (fun (z : Fin n × Fin p → ℝ) (e : Fin n × Fin p) => z e - c e)
      (Measure.pi fun e : Fin n × Fin p => m e.1 e.2)
      (Measure.pi fun e => (m e.1 e.2).map fun x => x - c e) :=
    ⟨by fun_prop, Measure.pi_map_pi fun e => (hsub e).aemeasurable⟩
  have hjoint : MeasurePreserving
      (fun (y : Fin n → Fin p → ℝ) (e : Fin n × Fin p) => y e.1 e.2 - c e)
      (Measure.pi fun i => Measure.pi fun j => m i j)
      (Measure.pi fun e => (m e.1 e.2).map fun x => x - c e) := hg.comp hu
  have hmeas : ∀ e : Fin n × Fin p, Measurable fun y : Fin n → Fin p → ℝ => y e.1 e.2 - c e :=
    fun e => (hsub e).comp (hcoord e).measurable
  rw [iIndepFun_iff_map_fun_eq_pi_map fun e => (hmeas e).aemeasurable, hjoint.map_eq]
  congr 1
  funext e
  rw [← (hcoord e).map_eq, Measure.map_map (hsub e) (hcoord e).measurable]
  rfl

/-- The marginals of a nested product of probability measures. -/
private theorem map_pi_pi_eval {n p : ℕ} (m : Fin n → Fin p → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (m i j)] (i : Fin n) (j : Fin p) :
    (Measure.pi fun i => Measure.pi fun j => m i j).map (fun y => y i j) = m i j := by
  exact ((measurePreserving_eval (fun j => m i j) j).comp
    (measurePreserving_eval (fun i => Measure.pi fun j => m i j) i)).map_eq

/-- The event that a quadratic form exceeds a multiple of the squared norm is measurable. -/
private theorem measurableSet_exists_quad_gt {Z : Type*} [MeasurableSpace Z] {n p : ℕ}
    (M : Z → Fin n → Fin p → ℝ) (hM : Measurable M) (c : ℝ) :
    MeasurableSet {z | ∃ u : Fin n → ℝ, c * ∑ i, u i ^ 2 < ∑ j, (∑ i, u i * M z i j) ^ 2} := by
  have key : {z | ∃ u : Fin n → ℝ, c * ∑ i, u i ^ 2 < ∑ j, (∑ i, u i * M z i j) ^ 2} =
      ⋃ q : Fin n → ℚ, {z | c * ∑ i, (q i : ℝ) ^ 2 < ∑ j, (∑ i, (q i : ℝ) * M z i j) ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨q, hq⟩ => ⟨fun i => q i, hq⟩⟩
    have hopen : IsOpen {v : Fin n → ℝ | c * ∑ i, v i ^ 2 < ∑ j, (∑ i, v i * M z i j) ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact (DenseRange.piMap fun _ => Rat.denseRange_cast).exists_mem_open hopen ⟨u, hu⟩
  rw [key]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (by fun_prop)

section ErrorBounds

variable {n p d r : ℕ}

/-- The low-rank pairing bound for a factorization over any finite index type. -/
private theorem pairing_le {ι : Type*} [Fintype ι] (E Δ : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin n) ι ℝ) (R : Matrix (Fin p) ι ℝ) (hΔ : Δ = M * Rᵀ) {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * E i j) ^ 2 ≤ T * ∑ i, u i ^ 2) :
    ∑ i, ∑ j, E i j * Δ i j ≤ √(Fintype.card ι * T) * √(∑ i, ∑ j, Δ i j ^ 2) := by
  set e := Fintype.equivFin ι
  have hΔ' : Δ = M.submatrix id e.symm * (R.submatrix id e.symm)ᵀ := by
    rw [hΔ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    exact (e.symm.sum_comp fun l => M i l * R j l).symm
  exact MathlibExt.LinearAlgebra.Matrix.sum_mul_le_of_eq_mul_transpose E Δ _ _ hΔ' hT hE

/-- The difference of two natural parameter matrices with a common design, as `M Rᵀ`. -/
private theorem naturalParamMatrix_sub_eq (X : Matrix (Fin n) (Fin d) ℝ)
    (Fh F0 : Matrix (Fin p) (Fin d) ℝ) (Wh W : Matrix (Fin n) (Fin r) ℝ)
    (Gh G : Matrix (Fin p) (Fin r) ℝ) :
    naturalParamMatrix X Fh Wh Gh - naturalParamMatrix X F0 W G =
      (Matrix.of fun i (k : Fin d ⊕ (Fin r ⊕ Fin r)) =>
          Sum.elim (X i) (Sum.elim (Wh i) (W i)) k) *
        (Matrix.of fun j (k : Fin d ⊕ (Fin r ⊕ Fin r)) =>
          Sum.elim (fun a => Fh j a - F0 j a) (Sum.elim (Gh j) fun c => -G j c) k)ᵀ := by
  ext i j
  simp only [naturalParamMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [show ∑ x, X i x * (Fh j x - F0 j x) = ∑ x, X i x * Fh j x - ∑ x, X i x * F0 j x by
    rw [← Finset.sum_sub_distrib]; congr 1; ext x; ring]
  rw [show ∑ x, W i x * -G j x = -∑ x, W i x * G j x by
    rw [← Finset.sum_neg_distrib]; congr 1; ext x; ring]
  ring

/-- The deterministic core: a likelihood inequality between two parameter matrices in a box
where the Bregman divergence is strongly convex bounds their Frobenius distance. -/
private theorem frobenius_le_of_loglik (F : RegularExpFamily) {a b κ : ℝ} (hκ : 0 < κ)
    (hbreg : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b,
      κ / 2 * (θ₁ - θ₂) ^ 2 ≤
        F.logPartition θ₁ - F.logPartition θ₂ - deriv F.logPartition θ₂ * (θ₁ - θ₂))
    (Y Θh Θs : Matrix (Fin n) (Fin p) ℝ) (hh : ∀ i j, Θh i j ∈ Set.Icc a b)
    (hs : ∀ i j, Θs i j ∈ Set.Icc a b)
    (hlik : ∑ i, ∑ j, F.logLik (Y i j) (Θs i j) ≤ ∑ i, ∑ j, F.logLik (Y i j) (Θh i j))
    {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι ℝ) (R : Matrix (Fin p) ι ℝ)
    (hΔ : Θh - Θs = M * Rᵀ) {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * (Y i j - deriv F.logPartition (Θs i j))) ^ 2 ≤
      T * ∑ i, u i ^ 2) :
    √(∑ i, ∑ j, (Θh i j - Θs i j) ^ 2) ≤ 2 / κ * √(Fintype.card ι * T) := by
  set E : Matrix (Fin n) (Fin p) ℝ := fun i j => Y i j - deriv F.logPartition (Θs i j) with hEdef
  set Δ : Matrix (Fin n) (Fin p) ℝ := Θh - Θs with hΔdef
  have hpair := pairing_le E Δ M R hΔ hT hE
  -- the likelihood gap is the pairing minus the Bregman divergences
  have hgap : ∑ i, ∑ j, F.logLik (Y i j) (Θh i j) - ∑ i, ∑ j, F.logLik (Y i j) (Θs i j) =
      ∑ i, ∑ j, E i j * Δ i j - ∑ i, ∑ j, (F.logPartition (Θh i j) - F.logPartition (Θs i j) -
        deriv F.logPartition (Θs i j) * (Θh i j - Θs i j)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RegularExpFamily.logLik, hEdef, hΔdef, Matrix.sub_apply]
    ring
  have hbreg_sum : κ / 2 * ∑ i, ∑ j, Δ i j ^ 2 ≤ ∑ i, ∑ j, (F.logPartition (Θh i j) -
      F.logPartition (Θs i j) - deriv F.logPartition (Θs i j) * (Θh i j - Θs i j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact hbreg _ (hh i j) _ (hs i j)
  have hkey : κ / 2 * ∑ i, ∑ j, Δ i j ^ 2 ≤
      √(Fintype.card ι * T) * √(∑ i, ∑ j, Δ i j ^ 2) := by
    linarith
  set S := ∑ i, ∑ j, Δ i j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  change √S ≤ 2 / κ * √(Fintype.card ι * T)
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; positivity
  · have hsq : 0 < √S := Real.sqrt_pos.mpr hpos
    have hSS : √S * √S = S := Real.mul_self_sqrt hS0
    have h : (κ / 2 * √S) * √S ≤ √(Fintype.card ι * T) * √S := by
      rw [mul_assoc, hSS]; exact hkey
    have : κ / 2 * √S ≤ √(Fintype.card ι * T) := le_of_mul_le_mul_right h hsq
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith


/-- The natural parameters are a measurable function of the design and the latent factors. -/
private theorem measurable_naturalParamMatrix (B : Matrix (Fin p) (Fin d) ℝ)
    (Γ : Matrix (Fin p) (Fin r) ℝ) :
    Measurable fun xw : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ =>
      naturalParamMatrix xw.1 B xw.2 Γ := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have h : (fun xw : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ =>
      naturalParamMatrix xw.1 B xw.2 Γ i j) =
      fun xw => (∑ k, xw.1 i k * B j k) + ∑ k, xw.2 i k * Γ j k := by
    ext xw
    simp only [naturalParamMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h]
  have h1 : Measurable fun xw : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ =>
      ∑ k, xw.1 i k * B j k :=
    Finset.measurable_sum _ fun k _ => (measurable_fst.eval_matrix).mul_const _
  have h2 : Measurable fun xw : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ =>
      ∑ k, xw.2 i k * Γ j k :=
    Finset.measurable_sum _ fun k _ => (measurable_snd.eval_matrix).mul_const _
  exact h1.add h2

private theorem measurableSet_forall_mem {Z : Type*} [MeasurableSpace Z]
    (f : Z → Matrix (Fin n) (Fin p) ℝ) (hf : Measurable f) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {z | ∀ i j, f z i j ∈ s} := by
  have : {z | ∀ i j, f z i j ∈ s} = ⋂ i, ⋂ j, (fun z => f z i j) ⁻¹' s := by
    ext z; simp
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hf.eval_matrix hs


/-- The noise bound under the product law of the responses, for parameters in `R_C`. -/
private theorem noise_bound (F : RegularExpFamily) {C a b δ K₀ : ℝ} {ν₀ α₀ : ℝ≥0}
    (hRab : ∀ θ ∈ boundedDomain F C, θ ∈ Set.Icc a b)
    (hsubexp : ∀ θ ∈ Set.Icc a b,
      HasSubexponentialMGF (fun y => y - deriv F.logPartition θ) ν₀ α₀ (F.law θ))
    (hRM : ∀ (n p : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n × Fin p → Ω → ℝ), iIndepFun X μ → (∀ e, Measurable (X e)) →
      (∀ e, ∫ ω, X e ω ∂μ = 0) → (∀ e, HasSubexponentialMGF (X e) ν₀ α₀ μ) →
      μ.real {ω | ∃ u : Fin n → ℝ, K₀ ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
          ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤ ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ))
    (θ : Matrix (Fin n) (Fin p) ℝ) (hθ : ∀ i j, θ i j ∈ boundedDomain F C) :
    (Measure.pi fun i => Measure.pi fun j => F.law (θ i j)).real
        {y | ∃ u : Fin n → ℝ, K₀ ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
          ∑ j, (∑ i, u i * (y i j - deriv F.logPartition (θ i j))) ^ 2} ≤
      ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) := by
  have : ∀ i j, IsProbabilityMeasure (F.law (θ i j)) := fun i j =>
    F.isProbabilityMeasure_law (hθ i j).1
  have hmap : ∀ e : Fin n × Fin p,
      (Measure.pi fun i => Measure.pi fun j => F.law (θ i j)).map (fun y => y e.1 e.2) =
        F.law (θ e.1 e.2) := fun e => map_pi_pi_eval (fun i j => F.law (θ i j)) e.1 e.2
  have hmeas_eval : ∀ e : Fin n × Fin p,
      Measurable fun y : Fin n → Fin p → ℝ => y e.1 e.2 := fun e =>
    (measurable_pi_apply e.2).comp (measurable_pi_apply e.1)
  refine hRM n p (Fin n → Fin p → ℝ) _ (fun e y => y e.1 e.2 - deriv F.logPartition (θ e.1 e.2))
    (iIndepFun_pi_pi_sub (fun i j => F.law (θ i j)) fun e => deriv F.logPartition (θ e.1 e.2))
    (fun e => (hmeas_eval e).sub_const _) (fun e => ?_) (fun e => ?_)
  · have h := integral_map (μ := Measure.pi fun i => Measure.pi fun j => F.law (θ i j))
      (hmeas_eval e).aemeasurable
      (f := fun x : ℝ => x - deriv F.logPartition (θ e.1 e.2)) (by fun_prop)
    rw [hmap e] at h
    rw [← h]
    exact RegularExpFamily.integral_sub_deriv_law F (hθ e.1 e.2).1
  · have h := hsubexp (θ e.1 e.2) (hRab _ (hθ e.1 e.2))
    rw [← hmap e] at h
    exact HasSubexponentialMGF.of_map (hmeas_eval e).aemeasurable h


/-- The two error bounds on the event where the parameters are bounded and the noise is small. -/
private theorem bounds_of_good (F : RegularExpFamily) {C a b κ K₀ δ : ℝ} (hC : 0 < C)
    (hκ : 0 < κ) (hK₀ : 0 ≤ K₀)
    (hRab : ∀ θ ∈ boundedDomain F C, θ ∈ Set.Icc a b)
    (hbreg : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b,
      κ / 2 * (θ₁ - θ₂) ^ 2 ≤
        F.logPartition θ₁ - F.logPartition θ₂ - deriv F.logPartition θ₂ * (θ₁ - θ₂))
    (Xω : Matrix (Fin n) (Fin d) ℝ) (Wω : Matrix (Fin n) (Fin r) ℝ) (Yω : Fin n → Fin p → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ) (D : Matrix (Fin r) (Fin d) ℝ)
    (Fh : Matrix (Fin p) (Fin d) ℝ) (Wh : Matrix (Fin n) (Fin r) ℝ) (Gh : Matrix (Fin p) (Fin r) ℝ)
    (hfeas : IsJointMLEFeasible F C Xω Fh Wh Gh)
    (hEC : ∀ i j, naturalParamMatrix Xω (B + Γ * D) Wω Γ i j ∈ boundedDomain F C)
    (hlik : negLogLik F (Matrix.of Yω) (naturalParamMatrix Xω Fh Wh Gh) ≤
      negLogLik F (Matrix.of Yω) (naturalParamMatrix Xω (B + Γ * D) Wω Γ))
    (hgood : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * (Yω i j -
        deriv F.logPartition (naturalParamMatrix Xω (B + Γ * D) Wω Γ i j))) ^ 2 ≤
      K₀ ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2) :
    √(∑ i, ∑ j, (naturalParamMatrix Xω Fh Wh Gh i j -
        naturalParamMatrix Xω (B + Γ * D) Wω Γ i j) ^ 2) ≤
      max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (max (n : ℝ) p) (δ ^ 3)) ∧
    ∀ j, √(∑ i, (naturalParamMatrix Xω Fh Wh Gh i j -
        naturalParamMatrix Xω (B + Γ * D) Wω Γ i j) ^ 2) ≤
      max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)) := by
  set Θh := naturalParamMatrix Xω Fh Wh Gh with hΘh
  set Θs := naturalParamMatrix Xω (B + Γ * D) Wω Γ with hΘs
  set K := max (2 * √2 * K₀ / κ) (2 * C) with hK
  have hK0 : 0 ≤ K := le_max_of_le_right (by linarith)
  have hh : ∀ i j, Θh i j ∈ boundedDomain F C := hfeas.1
  -- the log-likelihoods
  have hlik' : ∑ i, ∑ j, F.logLik (Yω i j) (Θs i j) ≤ ∑ i, ∑ j, F.logLik (Yω i j) (Θh i j) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
      simp only [negLogLik, Matrix.of_apply] at hlik
      nlinarith
  have hΔ := naturalParamMatrix_sub_eq Xω Fh (B + Γ * D) Wh Wω Gh Γ
  have hmax0 : (0 : ℝ) ≤ ((max n p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfrob := frobenius_le_of_loglik F hκ hbreg (Matrix.of Yω) Θh Θs
    (fun i j => hRab _ (hh i j)) (fun i j => hRab _ (hEC i j)) hlik' _ _ hΔ
    (T := K₀ ^ 2 * (max n p : ℕ)) (by positivity) (fun u => by
      have := hgood u
      simpa [Matrix.of_apply] using this)
  have hcard : (Fintype.card (Fin d ⊕ (Fin r ⊕ Fin r)) : ℝ) = d + 2 * r := by
    simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  rw [hcard] at hfrob
  -- entries in the box
  have hbox : ∀ i j, |Θh i j - Θs i j| ≤ 2 * C := by
    intro i j
    have h1 := (hh i j).2.1
    have h2 := (hEC i j).2.1
    calc |Θh i j - Θs i j| ≤ |Θh i j| + |Θs i j| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  -- the case with no covariates and no confounders
  by_cases hdr : d + r = 0
  · have hd : d = 0 := by omega
    have hr : r = 0 := by omega
    subst hd hr
    have hzero : ∀ i j, Θh i j - Θs i j = 0 := by
      intro i j
      simp [hΘh, hΘs, naturalParamMatrix]
    simp only [hzero, sq, mul_zero, Finset.sum_const_zero, Real.sqrt_zero, Nat.cast_zero,
      zero_add, zero_mul, mul_zero, le_refl, implies_true, and_self]
  have hdr1 : (1 : ℝ) ≤ (d : ℝ) + r := by exact_mod_cast (by omega : 1 ≤ d + r)
  constructor
  · refine hfrob.trans ?_
    have hm : ((max n p : ℕ) : ℝ) = max (n : ℝ) p := by push_cast; rfl
    have h1 : 2 / κ * √(((d : ℝ) + 2 * r) * (K₀ ^ 2 * (max n p : ℕ))) ≤
        2 * √2 * K₀ / κ * √(((d : ℝ) + r) * max (n : ℝ) p) := by
      rw [hm]
      have hsplit : ((d : ℝ) + 2 * r) * (K₀ ^ 2 * max (n : ℝ) p) =
          K₀ ^ 2 * (((d : ℝ) + 2 * r) * max (n : ℝ) p) := by ring
      rw [hsplit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK₀]
      have hle : ((d : ℝ) + 2 * r) * max (n : ℝ) p ≤ 2 * (((d : ℝ) + r) * max (n : ℝ) p) := by
        have : 0 ≤ max (n : ℝ) p := le_max_of_le_left (Nat.cast_nonneg n)
        have : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      have hsq : √(((d : ℝ) + 2 * r) * max (n : ℝ) p) ≤ √2 * √(((d : ℝ) + r) * max (n : ℝ) p) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hle
      calc 2 / κ * (K₀ * √(((d : ℝ) + 2 * r) * max (n : ℝ) p))
          ≤ 2 / κ * (K₀ * (√2 * √(((d : ℝ) + r) * max (n : ℝ) p))) := by gcongr
        _ = 2 * √2 * K₀ / κ * √(((d : ℝ) + r) * max (n : ℝ) p) := by ring
    refine h1.trans ?_
    have hA : 2 * √2 * K₀ / κ ≤ K := le_max_left _ _
    have hB : √(((d : ℝ) + r) * max (n : ℝ) p) ≤
        √(((d : ℝ) + r) * max (max (n : ℝ) p) (δ ^ 3)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    exact mul_le_mul hA hB (Real.sqrt_nonneg _) hK0
  · intro j
    have hcol : ∑ i, (Θh i j - Θs i j) ^ 2 ≤ (n : ℝ) * (2 * C) ^ 2 := by
      calc ∑ i, (Θh i j - Θs i j) ^ 2 ≤ ∑ _i : Fin n, (2 * C) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbox i j) 2
        _ = (n : ℝ) * (2 * C) ^ 2 := by simp
    calc √(∑ i, (Θh i j - Θs i j) ^ 2) ≤ √((n : ℝ) * (2 * C) ^ 2) := Real.sqrt_le_sqrt hcol
      _ = 2 * C * √(n : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]; ring
      _ ≤ K * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)) := by
          gcongr
          · exact le_max_right _ _
          · calc (n : ℝ) = 1 * n := (one_mul _).symm
              _ ≤ ((d : ℝ) + r) * max (n : ℝ) (δ ^ 3) := by
                  gcongr
                  exact le_max_left _ _


/-- Theorem 2 under the sampling model and the boundedness part of Assumption 1 only. -/
private theorem jointMLE_error_general (F : RegularExpFamily) {C δ : ℝ} (hC : 1 < C)
    (hδ : 1 < δ) :
    ∃ K : ℝ, ∀ (d r n p : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin d) ℝ)
      (W : Ω → Matrix (Fin n) (Fin r) ℝ) (Y : Ω → Fin n → Fin p → ℝ)
      (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
      (D : Matrix (Fin r) (Fin d) ℝ) (ι : ℝ) (Θh : Ω → Matrix (Fin n) (Fin p) ℝ),
      IsConfoundedSample F μ X W Y B Γ D →
      ι ≤ μ.real {ω | ∀ i j, trueNaturalParam X W B Γ D ω i j ∈ boundedDomain F C} →
      (∀ ω, ∃ (Fh : Matrix (Fin p) (Fin d) ℝ) (Wh : Matrix (Fin n) (Fin r) ℝ)
        (Gh : Matrix (Fin p) (Fin r) ℝ), Θh ω = naturalParamMatrix (X ω) Fh Wh Gh ∧
          IsJointMLEFeasible F C (X ω) Fh Wh Gh) →
      (∀ ω, (∀ i j, trueNaturalParam X W B Γ D ω i j ∈ boundedDomain F C) →
        negLogLik F (Matrix.of (Y ω)) (Θh ω) ≤
          negLogLik F (Matrix.of (Y ω)) (trueNaturalParam X W B Γ D ω)) →
      μ.real {ω | ¬ (√(∑ i, ∑ j, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
            K * √((d + r : ℝ) * max (max (n : ℝ) p) (δ ^ 3)) ∧
          ∀ j, √(∑ i, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
            K * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)))} ≤
        ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) + (1 - ι) := by
  have hC0 : 0 < C := by linarith
  have hδ0 : 0 < δ := by linarith
  obtain ⟨a, b, hRab, hab⟩ := exists_Icc_boundedDomain F hC0
  have hε : (0 : ℝ) < 1 / (2 * C) := by positivity
  have hab' : Set.Icc a b ⊆ F.domain := fun θ hθ =>
    hab ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨κ, hκ, hbreg⟩ := RegularExpFamily.exists_bregman_lower_bound F hab'
  obtain ⟨ν₀, α₀, hsubexp⟩ := RegularExpFamily.exists_hasSubexponentialMGF_sub_deriv F hε hab
  obtain ⟨K₀, hK₀, hRM⟩ :=
    MathlibExt.Probability.RandomMatrix.exists_measureReal_quad_gt_le ν₀ α₀ hδ0
  refine ⟨max (2 * √2 * K₀ / κ) (2 * C), ?_⟩
  intro d r n p Ω _ μ _ X W Y B Γ D ι Θh hsample hι hfeas hlik
  have hXm : Measurable X := hsample.1
  have hWm : Measurable W := hsample.2.1
  have hYm : Measurable Y := hsample.2.2.1
  set θf : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun xw => naturalParamMatrix xw.1 (B + Γ * D) xw.2 Γ with hθf
  have hθf_meas : Measurable θf := measurable_naturalParamMatrix (B + Γ * D) Γ
  have hθs : ∀ ω, trueNaturalParam X W B Γ D ω = θf (X ω, W ω) := fun ω => rfl
  set A : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) :=
    {xw | ∀ i j, θf xw i j ∈ boundedDomain F C} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_forall_mem θf hθf_meas (measurableSet_boundedDomain F C)
  set M : (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) × (Fin n → Fin p → ℝ) →
      Fin n → Fin p → ℝ := fun z i j => z.2 i j - deriv F.logPartition (θf z.1 i j) with hMdef
  have hM : Measurable M := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have h1 : Measurable fun z : (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) ×
        (Fin n → Fin p → ℝ) => z.2 i j := (measurable_snd.eval).eval
    have h2 : Measurable fun z : (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) ×
        (Fin n → Fin p → ℝ) => deriv F.logPartition (θf z.1 i j) :=
      (measurable_deriv F.logPartition).comp (hθf_meas.comp measurable_fst).eval_matrix
    exact h1.sub h2
  set S := {z | ∃ u : Fin n → ℝ, K₀ ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
      ∑ j, (∑ i, u i * M z i j) ^ 2} with hSdef
  have hS : MeasurableSet S := measurableSet_exists_quad_gt M hM _
  set EC : Set Ω := {ω | ∀ i j, trueNaturalParam X W B Γ D ω i j ∈ boundedDomain F C} with hECdef
  have hECm : MeasurableSet EC := by
    have : EC = (fun ω => (X ω, W ω)) ⁻¹' A := by ext ω; rfl
    rw [this]; exact (hXm.prodMk hWm) hA
  -- the bad event lies outside the good event
  have hincl : {ω | ¬ (√(∑ i, ∑ j, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
        max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (max (n : ℝ) p) (δ ^ 3)) ∧
      ∀ j, √(∑ i, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
        max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)))} ⊆
      ECᶜ ∪ {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq] at hcon
    obtain ⟨hEC, hnot⟩ := hcon
    have hAω : (X ω, W ω) ∈ A := hEC
    have hgood : ∀ u : Fin n → ℝ, ∑ j, (∑ i, u i * (Y ω i j -
        deriv F.logPartition (naturalParamMatrix (X ω) (B + Γ * D) (W ω) Γ i j))) ^ 2 ≤
        K₀ ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 := by
      intro u
      by_contra hu
      exact hnot ⟨hAω, u, lt_of_not_ge hu⟩
    obtain ⟨Fh, Wh, Gh, hΘ, hf⟩ := hfeas ω
    have hl := hlik ω hEC
    rw [hΘ] at hl
    have := bounds_of_good (δ := δ) F hC0 hκ hK₀ hRab hbreg (X ω) (W ω) (Y ω) B Γ D Fh Wh Gh hf
      hEC hl hgood
    apply hω
    rw [hΘ]
    exact this
  -- probability of the complement of the bounded event
  have hECc : μ.real ECᶜ ≤ 1 - ι := by
    rw [probReal_compl_eq_one_sub hECm]; linarith
  -- probability of the noise event, through the conditional law of the responses
  have hnoise : μ.real {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S} ≤
      ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) := by
    refine measureReal_le_of_condLaw F μ X W Y B Γ D hsample A hA S hS (by positivity) ?_
    intro xw hxw
    exact noise_bound F hRab hsubexp hRM (θf xw) hxw
  calc μ.real {ω | ¬ (√(∑ i, ∑ j, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
        max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (max (n : ℝ) p) (δ ^ 3)) ∧
      ∀ j, √(∑ i, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
        max (2 * √2 * K₀ / κ) (2 * C) * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)))}
      ≤ μ.real (ECᶜ ∪ {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S}) := measureReal_mono hincl
    _ ≤ μ.real ECᶜ + μ.real {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S} :=
        measureReal_union_le _ _
    _ ≤ (1 - ι) + (((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ)) := add_le_add hECc hnoise
    _ = ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) + (1 - ι) := by ring

end ErrorBounds

end Domains.Biology.Omics.ConfoundedGLM

namespace WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted

-- The hypothesis `hν` is not used: the proof uses neither Assumption 2 nor Assumption 3, the only
-- places where `ν` enters. It is kept as in the wanted statement.
set_option linter.unusedVariables false in
/-- **Estimation error of the joint maximum likelihood estimate.** Fix a regular exponential family
`F` and constants `C > 1`, `ν > 0` and `δ > 1`. There is a constant `K`, which may depend on these
but not on the numbers `d` of covariates and `r` of confounders, nor on `n`, `p`, `s`, the model or
the estimator, with the following property. Let a sample of size `n` with `p` genes satisfy the
sampling model (`IsConfoundedSample`) and Assumptions 1–3 with the constants `C` and `ν`, the
sparsity `s` and the probability `ι` of Assumption 1, and let `n p ≥ 3`. Let `Θ̂₀` be any estimator
that is feasible for the joint maximum likelihood problem (3.4) at every outcome
(`IsJointMLEFeasible`) and whose likelihood is at least that of the truth,
`L(Θ̂₀) ≤ L(Θ*)` (`negLogLik`), whenever `Θ* ∈ R_C^(n×p)`. Then, outside an event of probability
at most `(n + p)^(-δ) + (n p)^(-δ) + (1 - ι)`,
`‖Θ̂₀ - Θ*‖_F ≤ K √((d + r) max(n, p, δ³))` and
`‖(Θ̂₀)_j - Θ*_j‖₂ ≤ K √((d + r) max(n, δ³))` for every column `j`.
Here `1 - ι` bounds the probability that `Θ*` leaves `R_C^(n×p)` (Assumption 1), and the
probability of the exceptional event is its outer measure, so no measurability of `Θ̂₀` is
assumed.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 3.1, Theorem 2, and Appendix B.1. -/
theorem jointMLE_estimation_error (F : RegularExpFamily) {C ν δ : ℝ}
    (hC : 1 < C) (hν : 0 < ν) (hδ : 1 < δ) :
    ∃ K : ℝ, ∀ (d r n p s : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin d) ℝ)
      (W : Ω → Matrix (Fin n) (Fin r) ℝ) (Y : Ω → Fin n → Fin p → ℝ)
      (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
      (D : Matrix (Fin r) (Fin d) ℝ) (ι : ℝ) (Sx : Matrix (Fin d) (Fin d) ℝ)
      (Sw : Matrix (Fin r) (Fin r) ℝ) (Θh : Ω → Matrix (Fin n) (Fin p) ℝ),
      3 ≤ n * p →
      IsConfoundedSample F μ X W Y B Γ D →
      Assumption1 F C s μ X W B Γ D ι →
      Assumption2 μ X C ν Sx →
      Assumption3 μ W Γ C ν Sw →
      (∀ ω, ∃ (Fh : Matrix (Fin p) (Fin d) ℝ) (Wh : Matrix (Fin n) (Fin r) ℝ)
        (Gh : Matrix (Fin p) (Fin r) ℝ), Θh ω = naturalParamMatrix (X ω) Fh Wh Gh ∧
          IsJointMLEFeasible F C (X ω) Fh Wh Gh) →
      (∀ ω, (∀ i j, trueNaturalParam X W B Γ D ω i j ∈ boundedDomain F C) →
        negLogLik F (Matrix.of (Y ω)) (Θh ω) ≤
          negLogLik F (Matrix.of (Y ω)) (trueNaturalParam X W B Γ D ω)) →
      μ.real {ω | ¬ (√(∑ i, ∑ j, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
            K * √((d + r : ℝ) * max (max (n : ℝ) p) (δ ^ 3)) ∧
          ∀ j, √(∑ i, (Θh ω i j - trueNaturalParam X W B Γ D ω i j) ^ 2) ≤
            K * √((d + r : ℝ) * max (n : ℝ) (δ ^ 3)))} ≤
        ((n : ℝ) + p) ^ (-δ) + ((n : ℝ) * p) ^ (-δ) + (1 - ι) := by
  obtain ⟨K, hK⟩ := Domains.Biology.Omics.ConfoundedGLM.jointMLE_error_general F hC hδ
  refine ⟨K, fun d r n p _ Ω _ μ _ X W Y B Γ D ι _ _ Θh _ hsample h1 _ _ hfeas hlik => ?_⟩
  exact hK d r n p Ω μ X W Y B Γ D ι Θh hsample h1.1 hfeas hlik

end WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted
