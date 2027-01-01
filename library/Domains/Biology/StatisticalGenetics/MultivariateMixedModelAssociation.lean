/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Derivatives
public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Evaluation
public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation.Gaussian

/-!
# Double diagonalization of the multivariate linear mixed model

The first part of `eigen_rotation_association` treats arbitrary orthogonal decompositions.
The second applies it to the counted spectrum and relates the two fits to profile likelihoods.
-/

@[expose] public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

/-- Exact multivariate mixed-model association by individual eigen-rotation and simultaneous
trait diagonalization. Row decoupling holds for every orthogonal decomposition of relatedness,
and all trait decoupling identities hold for every orthogonal decomposition of the whitened
genetic covariance. The canonical individual decomposition and existence of a trait
decomposition are retained for computation and fitting.

Genetic effects and residual noise are independent measurable Gaussian vectors, the standard
independent-components interpretation of the model; vectorization is trait-major. Relatedness
and genetic covariance may be singular, while residual covariance is positive definite.
The scalar likelihood includes the whitening Jacobian through `log det Ve`.

The computational clause uses `Counted`'s idealized dense real-arithmetic primitives. One
relatedness spectral computation is shared by every SNP; rotating a SNP is quadratic in the
number of individuals. Likelihood, covariance scores and mixed second derivatives are evaluated
in linear work in that number for fixed trait dimension, using only trait-sized inverses.
The fitting loop evaluates bounded lists of valid full-parameter candidates, retains the best
likelihood and carries the updated mean and covariances into the next iteration. Candidate
updates have a supplied fixed work budget `b` and candidate-count bound `q`; its counted work
includes candidate generation, residual construction, likelihood evaluation and selection.
For fixed `d,c,q,b` this is linear in individuals per iteration. Directions range over all
symmetric matrices, including a basis for both covariance parameters. No bound on iteration
count or convergence is asserted. The null and alternative are fitted separately at every SNP,
with both covariances free in both domains. If these fits reach their respective global maxima,
the returned statistic is the exact likelihood ratio, twice the difference of profile suprema.

Source: X. Zhou and M. Stephens, "Efficient multivariate linear mixed model algorithms for
genome-wide association studies", Nature Methods 11 (2014), 407–409, Table 1 and Supplementary
Note, https://doi.org/10.1038/nmeth.2848. -/
public theorem eigen_rotation_association
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n d c : ℕ) (hn : 0 < n) (hd : 0 < d)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosSemidef) (hVg : Vg.PosSemidef) (hVe : Ve.PosDef)
    (G E : Ω → Matrix (Fin n) (Fin d) ℝ)
    (hG : Measurable (fun ω => vec (G ω))) (hE : Measurable (fun ω => vec (E ω)))
    (hGE : IndepFun (fun ω => vec (G ω)) (fun ω => vec (E ω)) P)
    (hGlaw : HasLaw (fun ω => vec (G ω)) (multivariateGaussian 0 (Matrix.kronecker Vg K)) P)
    (hElaw : HasLaw (fun ω => vec (E ω))
      (multivariateGaussian 0 (Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    let Y := fun ω => modelMean W x A β + G ω + E ω
    let R := (CFC.sqrt Ve)⁻¹
    (∀ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → K = U * diagonal lam * Uᵀ →
      let μ := modelMean (Uᵀ * W) (Uᵀ *ᵥ x) A β
      (∀ i, 0 ≤ lam i) ∧
      iIndepFun (fun i ω => toLp 2 ((Uᵀ * Y ω) i)) P ∧
      (∀ i, (rowCov (lam i) Vg Ve).PosDef ∧
        HasLaw (fun ω => toLp 2 ((Uᵀ * Y ω) i))
          (multivariateGaussian (toLp 2 (μ i)) (rowCov (lam i) Vg Ve)) P) ∧
      (∀ (Q : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → R * Vg * Rᵀ = Q * diagonal δ * Qᵀ →
        let S := Qᵀ * R
        (∀ k, 0 ≤ δ k) ∧ R * Ve * Rᵀ = 1 ∧
        (∀ i, S * rowCov (lam i) Vg Ve * Sᵀ = diagonal (fun k => lam i * δ k + 1)) ∧
        iIndepFun (fun p : Fin n × Fin d => fun ω => (S *ᵥ ((Uᵀ * Y ω) p.1)) p.2) P ∧
        (∀ i k, 0 < lam i * δ k + 1 ∧
          HasLaw (fun ω => (S *ᵥ ((Uᵀ * Y ω) i)) k)
            (gaussianReal ((S *ᵥ μ i) k) (Real.toNNReal (lam i * δ k + 1))) P) ∧
        (∀ i, Real.log (rowCov (lam i) Vg Ve).det =
          Real.log Ve.det + ∑ k, Real.log (lam i * δ k + 1)) ∧
        (∀ (y : Matrix (Fin n) (Fin d) ℝ),
          let r := Uᵀ * (y - modelMean W x A β)
          logLikelihood y W x K A β Vg Ve =
            -(1 / 2 : ℝ) * ((n * d : ℕ) * Real.log (2 * Real.pi) +
              (n : ℝ) * Real.log Ve.det + ∑ i, ∑ k,
                (Real.log (lam i * δ k + 1) +
                  (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1)))))) ∧
    let decomposition := denseSpectrum K
    let U := decomposition.value.1
    let lam := decomposition.value.2
    let μ := modelMean (Uᵀ * W) (Uᵀ *ᵥ x) A β
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ K = U * diagonal lam * Uᵀ ∧ (∀ i, 0 ≤ lam i) ∧
    iIndepFun (fun i ω => toLp 2 ((Uᵀ * Y ω) i)) P ∧
    (∀ i, (rowCov (lam i) Vg Ve).PosDef ∧
      HasLaw (fun ω => toLp 2 ((Uᵀ * Y ω) i))
        (multivariateGaussian (toLp 2 (μ i)) (rowCov (lam i) Vg Ve)) P) ∧
    (∃ (Q : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ),
      let S := Qᵀ * R
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ k, 0 ≤ δ k) ∧
      R * Ve * Rᵀ = 1 ∧ R * Vg * Rᵀ = Q * diagonal δ * Qᵀ ∧
      (∀ i, S * rowCov (lam i) Vg Ve * Sᵀ = diagonal (fun k => lam i * δ k + 1)) ∧
      iIndepFun (fun p : Fin n × Fin d => fun ω => (S *ᵥ ((Uᵀ * Y ω) p.1)) p.2) P ∧
      (∀ i k, 0 < lam i * δ k + 1 ∧
        HasLaw (fun ω => (S *ᵥ ((Uᵀ * Y ω) i)) k)
          (gaussianReal ((S *ᵥ μ i) k) (Real.toNNReal (lam i * δ k + 1))) P) ∧
      (∀ i, Real.log (rowCov (lam i) Vg Ve).det =
        Real.log Ve.det + ∑ k, Real.log (lam i * δ k + 1)) ∧
      (∀ (y : Matrix (Fin n) (Fin d) ℝ),
        let r := Uᵀ * (y - modelMean W x A β)
        logLikelihood y W x K A β Vg Ve =
          -(1 / 2 : ℝ) * ((n * d : ℕ) * Real.log (2 * Real.pi) +
            (n : ℝ) * Real.log Ve.det + ∑ i, ∑ k,
              (Real.log (lam i * δ k + 1) + (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1))))) ∧
    Real.log (Matrix.kronecker Vg K + Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      ∑ i, Real.log (rowCov (lam i) Vg Ve).det ∧
    (∀ (y : Matrix (Fin n) (Fin d) ℝ),
      let r := Uᵀ * (y - modelMean W x A β)
      logLikelihood y W x K A β Vg Ve = blockLogLikelihood lam r Vg Ve ∧
      (∀ (Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ),
        Hg.IsHermitian → He.IsHermitian → Jg.IsHermitian → Je.IsHermitian →
        HasDerivAt (fun t : ℝ => logLikelihood y W x K A β (Vg + t • Hg) (Ve + t • He))
          (covarianceScore lam r Vg Ve Hg He) 0 ∧
        HasDerivAt (fun t : ℝ => covarianceScore lam r (Vg + t • Jg) (Ve + t • Je) Hg He)
          (covarianceCurvature lam r Vg Ve Hg He Jg Je) 0 ∧
        (evaluateRows lam r Vg Ve Hg He Jg Je).value =
          (logLikelihood y W x K A β Vg Ve, covarianceScore lam r Vg Ve Hg He,
            covarianceCurvature lam r Vg Ve Hg He Jg Je) ∧
        (evaluateRows lam r Vg Ve Hg He Jg Je).operations ≤ 100 * (d + 1) ^ 3 * n ∧
        (evaluateSNP lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) A β
          Vg Ve Hg He Jg Je).value = (evaluateRows lam r Vg Ve Hg He Jg Je).value ∧
        (∀ iterations : ℕ,
          iterations * (evaluateSNP lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) A β
            Vg Ve Hg He Jg Je).operations ≤
              iterations * (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d) * n))) ∧
    decomposition.operations = n ^ 3 ∧
    (∀ x' : Fin n → ℝ, (rotateSNP U x').value = Uᵀ *ᵥ x' ∧
      (rotateSNP U x').operations = 2 * n ^ 2) ∧
    (∀ (y : Matrix (Fin n) (Fin d) ℝ) (x' : Fin n → ℝ),
      let full := logLikelihood y W x' K
      let blocks := fun A' β' Vg' Ve' =>
        blockLogLikelihood lam (Uᵀ * (y - modelMean W x' A' β')) Vg' Ve'
      let ℓ := fun p : Parameters c d => full p.fixed p.snp p.genetic p.residual
      (∀ null, profileLogLikelihood null full = profileLogLikelihood null blocks) ∧
      2 * (profileLogLikelihood false full - profileLogLikelihood true full) =
        2 * (profileLogLikelihood false blocks - profileLogLikelihood true blocks) ∧
      (∀ (initial₀ : {p : Parameters c d // p.Valid true})
        (initial₁ : {p : Parameters c d // p.Valid false})
        (proposals₀ : ℕ → {p : Parameters c d // p.Valid true} →
          Counted (List {p : Parameters c d // p.Valid true}))
        (proposals₁ : ℕ → {p : Parameters c d // p.Valid false} →
          Counted (List {p : Parameters c d // p.Valid false})) (q b : ℕ),
        (∀ t p, (proposals₀ t p).value.length ≤ q ∧ (proposals₀ t p).operations ≤ b) →
        (∀ t p, (proposals₁ t p).value.length ≤ q ∧ (proposals₁ t p).operations ≤ b) →
        (∀ t,
          let nullFit := fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ t
          let alternativeFit := fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ t
          nullFit.value.2 = ℓ nullFit.value.1.val ∧
            alternativeFit.value.2 = ℓ alternativeFit.value.1.val) ∧
        (∀ t, (fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ t).value.2 ≤
          (fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ (t + 1)).value.2) ∧
        (∀ t, (fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ t).value.2 ≤
          (fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ (t + 1)).value.2) ∧
        (∀ t₀ t₁,
          let result := fitBoth lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x')
            initial₀ initial₁ proposals₀ proposals₁ t₀ t₁
          result.operations ≤ (2 + (t₀ + t₁) * q) *
            (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d + 1) * n + (t₀ + t₁) * b + 3 ∧
          result.value.2.2 = 2 * (ℓ result.value.2.1.val - ℓ result.value.1.val) ∧
          (IsMaxOn ℓ {p | p.Valid true} result.value.1.val →
            IsMaxOn ℓ {p | p.Valid false} result.value.2.1.val →
            result.value.2.2 =
              2 * (profileLogLikelihood false full - profileLogLikelihood true full))))) := by
  intro Y R
  have hR : (R * Vg * Rᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hVg.mul_mul_conjTranspose_same R
  -- Use the universal rotation result a second time at the computed eigenbases.
  refine (and_iff_left_of_imp ?_).mpr ?_
  · intro hall decomposition U lam μ
    obtain ⟨hU, hU', hdec⟩ := denseSpectrum_spec hK
    obtain ⟨hl, hind, hrows, htraits⟩ := hall U lam hU hU' hdec
    have hp := rowCov_pos hl hVg hVe
    refine ⟨hU, hU', hdec, hl, hind, hrows, ?_, ?_, ?_, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    · obtain ⟨hQ, hQ', hdiag⟩ := denseSpectrum_spec hR
      obtain ⟨hδ, hw, hs⟩ := htraits _ _ hQ hQ' hdiag
      exact ⟨_, _, hQ, hQ', hδ, hw, hdiag, hs⟩
    · change Real.log (Matrix.kroneckerMap (· * ·) Vg K +
        Matrix.kroneckerMap (· * ·) Ve (1 : Matrix (Fin n) (Fin n) ℝ)).det = _
      rw [covariance_det hU hdec, Real.log_prod (fun i _ => (hp i).det_pos.ne')]
    · intro y r
      have heq := likelihood_blocks hU hdec y W x A β (fun i => (hp i).det_pos)
      refine ⟨heq, ?_⟩
      intro Hg He Jg Je hhg hhe hjg hje
      have hdiff := likelihood_derivatives hU hdec y W x A β hp hhg hhe hjg hje
      have hr := evaluateRows_spec hd lam r Vg Ve Hg He Jg Je
      have hs := evaluateSNP_spec hd lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) A β Vg Ve Hg He Jg Je
      refine ⟨hdiff.1, hdiff.2, ?_, hr.2, ?_, ?_⟩
      · rw [heq]; exact hr.1
      · unfold r
        rw [Matrix.mul_sub, rotate_mean]
        exact hs.1
      · intro t
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hs.2
    · intro y x' full blocks ℓ
      have hprof : ∀ null, profileLogLikelihood null full = profileLogLikelihood null blocks :=
        profile_congr fun A' β' _ _ hg he => likelihood_blocks hU hdec y W x' A' β'
          (fun i => (rowCov_pos hl hg he i).det_pos)
      refine ⟨hprof, by rw [hprof, hprof], ?_⟩
      intro p₀ p₁ f₀ f₁ q b hf₀ hf₁
      have h₀ := fit_spec (ℓ := ℓ) p₀ f₀ hf₀ (evaluateParameters_spec hn hd hU hdec hl y W x')
      have h₁ := fit_spec (ℓ := ℓ) p₁ f₁ hf₁ (evaluateParameters_spec hn hd hU hdec hl y W x')
      refine ⟨fun t => ⟨(h₀ t).1, (h₁ t).1⟩, fun t => (h₀ t).2.2, fun t => (h₁ t).2.2, ?_⟩
      intro t₀ t₁ result
      have heq : result.value.2.2 = 2 * (ℓ result.value.2.1.val - ℓ result.value.1.val) :=
        congrArg (fun v => 2 * v) (congrArg₂ (· - ·) (h₁ t₁).1 (h₀ t₀).1)
      refine ⟨?_, heq, ?_⟩
      · apply le_trans (Nat.add_le_add (h₀ t₀).2.1
          (Nat.add_le_add_right (h₁ t₁).2.1 (3 + 0)))
        exact le_of_eq (by ring)
      · intro hm₀ hm₁
        rw [heq, profile_max (full := full) result.value.2.1.property hm₁,
          profile_max (full := full) result.value.1.property hm₀]
  · -- Each square orthogonal matrix needs only its left inverse for the rotation.
    intro U lam hU _ hdec μ
    have hl := spectrum_nonneg hK hU hdec
    have hp := rowCov_pos hl hVg hVe
    obtain ⟨hD, hlaw⟩ := rotated_law hK hVg hVe hG hE hGE hGlaw hElaw hU hdec (modelMean W x A β)
    rw [rotate_mean] at hlaw
    have hr := rows_independent hD hlaw
    refine ⟨hl, hr.1, fun i => ⟨hp i, hr.2 i⟩, ?_⟩
    intro Q δ hQ _ hdiag S
    have hδ := spectrum_nonneg hR hQ hdiag
    have hv (i : Fin n) (k : Fin d) : 0 < lam i * δ k + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (hl i) (hδ k)) one_pos
    obtain ⟨hw, hs⟩ := trait_rotation (whiten hVe) hQ hdiag
    have hentry := entries_independent hD hlaw (v := fun i k => lam i * δ k + 1)
      (fun i => hs (lam i)) hv
    refine ⟨hδ, whiten hVe, fun i => hs (lam i), hentry.1,
      fun i k => ⟨hv i k, hentry.2 i k⟩, fun i => trait_logdet hVe hw (hv i) (hs (lam i)), ?_⟩
    intro y r
    rw [likelihood_blocks hU hdec y W x A β (fun i => (hp i).det_pos)]
    exact scalar_likelihood r hVe hw hv (fun i => hs (lam i))

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
