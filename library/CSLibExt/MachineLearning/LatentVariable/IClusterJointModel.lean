/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.ICluster
public import CSLibExt.MachineLearning.KMeans
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Joint iCluster fit and clustering of posterior scores

The column model gives the Gaussian laws and the posterior mean for each sample.
Transposing a finite product of measures groups the noise by platform. Coordinate
projections give the conditional expectation of the entire score array.
-/

noncomputable section

namespace Cslib.MachineLearning.LatentVariable

open MeasureTheory ProbabilityTheory Matrix SharedGaussianScores

/-- **Fixed number of sparse EM updates for the iCluster model.** For a stacked data matrix
`X` with `n` columns, a lasso threshold `λ ≥ 0` and initial parameters (a platform for each
feature row, loadings `W` and noise variances `ψᵢ > 0`), round `0` returns the initial
parameters and round `r + 1` applies one sparse EM update to the parameters after round `r`.
One update forms the posterior mean `M = AX` of the scores, with `A = Wᵀ(WWᵀ + diag(ψ))⁻¹`,
and the expected scatter `S = n(I − AW) + MMᵀ`; it takes the diagonal entries of
`(XXᵀ − WMXᵀ)/n` as the new variances, replaces each entry `b` of `XMᵀS⁻¹` by
`sign(b) max(|b| − λ, 0)` and rescales each resulting column to unit Euclidean norm. An update
is undefined for empty data, a singular `S`, a nonpositive new variance or a zero thresholded
column, and every later round is then undefined too. The source iterates until convergence;
here the number of rounds is an argument, and neither convergence nor maximization of the EM
objective is asserted.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §2.4,
<https://doi.org/10.1093/bioinformatics/btp543>. -/
@[expose] public def iClusterFit {T d q n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d q) : ℕ → Option (Model T d q)
  | 0 => some initial
  | r + 1 => (iClusterFit lam X initial r).bind (fun current => current.sparseStep lam X)

section

open Filter Set

-- The view spaces need not have the same dimension.
private theorem transpose_law {T n : ℕ} {B : Fin T → Type} [∀ t, MeasurableSpace (B t)]
    (ν : ∀ t, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)] :
    (Measure.pi fun _ : Fin n => Measure.pi ν).map (fun u t j => u j t) =
      Measure.pi (fun t => Measure.pi fun _ : Fin n => ν t) := by
  symm
  refine Measure.pi_eq_generateFrom (fun t => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun t => Measure.FiniteSpanningSetsIn.pi (fun _ => (ν t).toFiniteSpanningSetsIn)) ?_
  intro s hs
  choose a ha he using hs
  rw [← funext he]
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi fun i =>
    MeasurableSet.univ_pi fun j => ha i j (mem_univ _))]
  have eq : (fun u : Fin n → ∀ t, B t => fun t j => u j t) ⁻¹'
      Set.pi univ (fun t => Set.pi univ (a t)) =
      Set.pi univ (fun j => Set.pi univ (fun t => a t j)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact forall_comm
  rw [eq]
  simp only [Measure.pi_pi]
  exact Finset.prod_comm

variable {T d q : ℕ} (m : Model T d q) (n : ℕ)

private theorem independent_views :
    iIndepFun (fun t (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) =>
      fun j (i : {i // m.view i = t}) => (u j).2 i) (m.sampleLaw n) := by
  let U := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)
  let B := fun t : Fin T => {i // m.view i = t} → ℝ
  let f : ∀ t, U → B t := fun t u i => u.2 i
  have hf : ∀ t, Measurable (f t) := by
    intro t
    exact measurable_pi_iff.mpr fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i.val).measurable.comp measurable_snd
  let ν := fun t => m.columnLaw.map (f t)
  have hν : ∀ t, IsProbabilityMeasure (ν t) := fun t => ⟨by
    rw [show ν t = m.columnLaw.map (f t) from rfl, Measure.map_apply (hf t) MeasurableSet.univ]
    simp⟩
  have h : m.columnLaw.map (fun u t => f t u) = Measure.pi ν :=
    m.independent_view_noise.map_fun_eq_pi_map (fun t => (hf t).aemeasurable)
  have hf' : Measurable (fun u t => f t u) := measurable_pi_iff.mpr hf
  have hh : ∀ t, Measurable (fun u : Fin n → U => fun j => f t (u j)) := fun t =>
    measurable_pi_iff.mpr fun j => (hf t).comp (measurable_pi_apply j)
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun t => (hh t).aemeasurable)).mpr ?_
  let g := fun (u : Fin n → U) j t => f t (u j)
  have hgm : Measurable g := measurable_pi_iff.mpr fun j => hf'.comp (measurable_pi_apply j)
  have hg : (m.sampleLaw n).map g = Measure.pi (fun _ : Fin n => Measure.pi ν) := by
    unfold Model.sampleLaw g
    have : IsProbabilityMeasure (m.columnLaw.map fun u t => f t u) := by
      rw [h]
      infer_instance
    rw [Measure.pi_map_pi (fun _ => hf'.aemeasurable), h]
  change (m.sampleLaw n).map ((fun u t j => u j t) ∘ g) = _
  rw [← Measure.map_map (by fun_prop) hgm, hg, transpose_law]
  congr 1
  funext t
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => m.columnLaw)
    (fun _ => (hf t).aemeasurable)).symm

private theorem independent_arrays :
    IndepFun (fun u j => (u j).1) (fun u j => (u j).2) (m.sampleLaw n) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (μ := m.sampleLaw n)
    (f := fun u j => (u j).1) (g := fun u j => (u j).2)
    (by apply Measurable.aemeasurable; fun_prop)
    (by apply Measurable.aemeasurable; fun_prop)]
  let α := EuclideanSpace ℝ (Fin q)
  let β := EuclideanSpace ℝ (Fin d)
  let μ := stdGaussian α
  let ν := multivariateGaussian 0 (diagonal m.ψ)
  have e := (measurePreserving_arrowProdEquivProdArrow α β (Fin n)
    (fun _ => μ) (fun _ => ν)).map_eq
  change _ = ((m.sampleLaw n).map (fun u j => Prod.fst (u j))).prod
    ((m.sampleLaw n).map (fun u j => Prod.snd (u j)))
  rw [Model.sampleLaw, Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable),
    Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
  simpa [Model.columnLaw, Measure.map_fst_prod, Measure.map_snd_prod, μ, ν, α, β] using! e

private theorem posterior_array :
    let A := fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) j =>
      m.observe (u j)
    (m.sampleLaw n)[fun u j => (u j).1 | MeasurableSpace.comap A inferInstance] =ᵐ[m.sampleLaw n]
      (fun u j => m.score (A u j)) := by
  intro A
  let Z := fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) j => (u j).1
  have hz : Integrable Z (m.sampleLaw n) := by
    apply integrable_pi_iff.mpr
    intro i
    have ho : Integrable Prod.fst m.columnLaw := by
      apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp
      simp only [Model.columnLaw, Measure.map_fst_prod, measure_univ, one_smul]
      exact IsGaussian.integrable_id
    exact ((measurePreserving_eval (fun _ : Fin n => m.columnLaw) i).integrable_comp
      measurable_fst.aestronglyMeasurable).mpr ho
  have h : ∀ᵐ u ∂m.sampleLaw n, ∀ j,
      ((m.sampleLaw n)[Z | MeasurableSpace.comap A inferInstance]) u j = m.score (A u j) := by
    apply ae_all_iff.mpr
    intro j
    exact ((ContinuousLinearMap.proj (R := ℝ) j).comp_condExp_comm
      (m := MeasurableSpace.comap A inferInstance) hz).trans (m.condExp_given_array j)
  exact h.mono fun _ hu => funext hu

private theorem view_marginal (t : Fin T) :
    (m.columnLaw.map fun u => WithLp.toLp 2 (fun i : {i // m.view i = t} => u.2 i)) =
      multivariateGaussian 0 (diagonal (fun i : {i // m.view i = t} => m.ψ i)) := by
  let B := {i // m.view i = t}
  let D : Matrix B (Fin d) ℝ := Matrix.of fun i j => if i.val = j then 1 else 0
  have he : ∀ x : EuclideanSpace ℝ (Fin d), toEuclideanLin D x =
      WithLp.toLp 2 (fun i : B => x i.val) := by
    intro x
    ext i
    change (∑ k, D i k * x k) = x i.val
    simp [D]
  have hd : D * diagonal m.ψ * Dᵀ = diagonal (fun i : B => m.ψ i) := by
    ext i j
    simp [Matrix.mul_apply, D, diagonal_apply, Subtype.ext_iff.symm]
    split <;> simp_all
  have hn : m.columnLaw.map Prod.snd = multivariateGaussian 0 (diagonal m.ψ) := by
    simp [Model.columnLaw, Measure.map_snd_prod]
  change m.columnLaw.map ((fun x : EuclideanSpace ℝ (Fin d) =>
    WithLp.toLp 2 (fun i : B => x i.val)) ∘ Prod.snd) = _
  rw [← funext he, ← Measure.map_map (MetaMathlibExt.continuous_toEuclideanLin D).measurable
    measurable_snd, hn, MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _
      (posSemidef_diagonal_iff.mpr (fun i => (m.positive i).le)), map_zero, hd]

private theorem fit_view {n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d q) (rounds : ℕ) (fitted : Model T d q)
    (h : iClusterFit lam X initial rounds = some fitted) : fitted.view = initial.view := by
  induction rounds generalizing fitted with
  | zero => simp [iClusterFit] at h; subst fitted; rfl
  | succ r ih =>
    rw [iClusterFit] at h
    obtain ⟨current, hc, hs⟩ := Option.bind_eq_some_iff.mp h
    exact (current.sparseStep_normalized hs).1.trans (ih current hc)

end

/-- **Fitted iCluster model, its posterior scores and a k-means run on the scores.**
There are `n` matched tumour columns, `T` platforms, `d` stacked feature rows and `K - 1`
shared latent coordinates, with `K > 0`. Platform rows are fibers of `view`, allowing
unequal feature counts. Centered data use no intercept; Gaussian samples need not have
exactly zero empirical row means. Noise variances are strictly positive, as required by
`Model`, so the covariance is invertible without a rank condition on the loadings.

The output contains fitted parameters, their posterior-score matrix, and a Lloyd k-means
run with `K` labels. Its defining conditions specify the common latent matrix, the platform
factor equations, independent standard-Gaussian latent columns, independent diagonal-Gaussian
noise columns independent of the latent array and across platforms, and the stacked Gaussian
law with covariance `W Wᵀ + diag(ψ)`. The posterior mean conditioned on the whole observed
array is `Wᵀ (W Wᵀ + diag(ψ))⁻¹ X` almost surely under the fixed-parameter law of the fitted
model; fitted scores of the supplied data use this same matrix formula.

Fitting uses `rounds` sparse EM updates and the posterior-expectation objective minus the
lasso penalty on loadings. The domain requires successful updates; zero rounds retain the
initial model. The threshold-and-normalize update is not asserted to be an exact maximizer.
K-means starts from the supplied labels and centers; labels may be empty and no global
optimality or convergence claim is imposed.

Source: R. Shen, A. B. Olshen and M. Ladanyi, "Integrative clustering of multiple genomic
data types using a joint latent variable model with application to breast and lung cancer
subtype analysis", Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4,
<https://doi.org/10.1093/bioinformatics/btp543>.

Source: K. A. Hoadley, C. Yau, T. Hinoue et al., "Cell-of-origin patterns dominate the
molecular classification of 10,000 tumors from 33 types of cancer", Cell 173 (2018),
291–304, STAR Methods "Integrative clustering with iCluster",
<https://doi.org/10.1016/j.cell.2018.03.022>. -/
public def iClusterJointLatentVariableModel {T d n K : ℕ} (hK : 0 < K)
    (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d (K - 1)) (rounds : ℕ)
    (hfit : ∃ fitted, iClusterFit lam X initial rounds = some fitted)
    (a₀ : Fin n → Fin K) (c₀ : Fin K → EuclideanSpace ℝ (Fin (K - 1))) :
    {out : Model T d (K - 1) × Matrix (Fin (K - 1)) (Fin n) ℝ ×
        (ℕ → Fin n → Fin K) × (ℕ → Fin K → EuclideanSpace ℝ (Fin (K - 1))) //
      let fitted := out.1
      let scores := out.2.1
      let as := out.2.2.1
      let cs := out.2.2.2
      let U := EuclideanSpace ℝ (Fin (K - 1)) × EuclideanSpace ℝ (Fin d)
      let μ := fitted.sampleLaw n
      let A := fun (u : Fin n → U) j => fitted.observe (u j)
      let Z := fun (u : Fin n → U) => Matrix.of fun k j => (u j).1 k
      let Y := fun (u : Fin n → U) => Matrix.of fun i j => A u j i
      let Xₜ := fun (u : Fin n → U) t =>
        Matrix.of fun (i : {i // fitted.view i = t}) j => Y u i j
      let Wₜ := fun t => Matrix.of fun (i : {i // fitted.view i = t}) k => fitted.W i k
      let Eₜ := fun (u : Fin n → U) t =>
        Matrix.of fun (i : {i // fitted.view i = t}) j => (u j).2 i
      let points := fun j => WithLp.toLp 2 (scores.col j)
      iClusterFit lam X initial rounds = some fitted ∧
      fitted.view = initial.view ∧
      iClusterModel fitted n = μ.map (fun u => (Z u, Xₜ u)) ∧
      (∀ u t, Xₜ u t = Wₜ t * Z u + Eₜ u t) ∧
      μ.map (fun u j => (u j).1) =
        Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin (K - 1)))) ∧
      μ.map (fun u j => (u j).2) =
        Measure.pi (fun _ : Fin n => multivariateGaussian 0 (diagonal fitted.ψ)) ∧
      (∀ t, μ.map (fun u j => WithLp.toLp 2 ((Eₜ u t).col j)) =
        Measure.pi (fun _ : Fin n => multivariateGaussian 0
          (diagonal (fun i : {i // fitted.view i = t} => fitted.ψ i)))) ∧
      IndepFun (fun u j => (u j).1) (fun u j => (u j).2) μ ∧
      iIndepFun (fun t (u : Fin n → U) =>
        fun j (i : {i // fitted.view i = t}) => (u j).2 i) μ ∧
      fitted.covariance = fitted.W * fitted.Wᵀ + diagonal fitted.ψ ∧
      fitted.covariance.PosDef ∧
      μ.map A = Measure.pi (fun _ : Fin n => multivariateGaussian 0 fitted.covariance) ∧
      μ[fun u j => (u j).1 | MeasurableSpace.comap A inferInstance] =ᵐ[μ]
        (fun u j => WithLp.toLp 2
          (((fitted.Wᵀ * (fitted.W * fitted.Wᵀ + diagonal fitted.ψ)⁻¹) * Y u).col j)) ∧
      (∀ current candidate : Model T d (K - 1),
        current.emObjective candidate lam X =
          (∑ j, ∫ z, candidate.completeCriterion 0
            (Matrix.of fun i (_ : Fin 1) => X i j)
            (Matrix.of fun k (_ : Fin 1) => z k)
            ∂multivariateGaussian (current.score (WithLp.toLp 2 (X.col j)))
              (1 - current.Wᵀ * current.covariance⁻¹ * current.W)) -
          (lam : ℝ) * ∑ i, ∑ k, abs (candidate.W i k)) ∧
      scores = fitted.fittedScores X ∧
      scores = (fitted.Wᵀ * (fitted.W * fitted.Wᵀ + diagonal fitted.ψ)⁻¹) * X ∧
      as 0 = a₀ ∧ cs 0 = c₀ ∧ KMeans.IsRun points as cs} := by
  apply Classical.choice
  obtain ⟨f, hf⟩ := hfit
  obtain ⟨as, cs, hrun⟩ := KMeans.exists_run
    (fun j => WithLp.toLp 2 ((f.fittedScores X).col j)) hK a₀ c₀
  refine ⟨⟨(f, f.fittedScores X, as, cs), hf, fit_view lam X initial rounds f hf, rfl,
    ?_, ?_, ?_, ?_, independent_arrays f n, independent_views f n, rfl,
    f.covariance_posDef, f.map_samples n, posterior_array f n, (fun _ _ => rfl), rfl, rfl, hrun⟩⟩
  · intro u t
    rfl
  · rw [Model.sampleLaw, Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp [Model.columnLaw, Measure.map_fst_prod]
  · rw [Model.sampleLaw, Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
    simp [Model.columnLaw, Measure.map_snd_prod]
  · intro t
    let g := fun u : EuclideanSpace ℝ (Fin (K - 1)) × EuclideanSpace ℝ (Fin d) =>
      WithLp.toLp 2 (fun i : {i // f.view i = t} => u.2 i)
    have hg : Measurable g := by
      apply Continuous.measurable
      exact (PiLp.continuous_toLp 2 (fun _ : {i // f.view i = t} => ℝ)).comp
        (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.val).continuous.comp continuous_snd)
    have : IsProbabilityMeasure (f.columnLaw.map g) := by
      rw [show f.columnLaw.map g = _ from view_marginal f t]
      infer_instance
    change (f.sampleLaw n).map (fun u j => g (u j)) = _
    rw [Model.sampleLaw, Measure.pi_map_pi (fun _ => hg.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => view_marginal f t)

end Cslib.MachineLearning.LatentVariable
