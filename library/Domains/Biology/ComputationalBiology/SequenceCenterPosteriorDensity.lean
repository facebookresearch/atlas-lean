/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
public import Mathlib.Data.List.MinMax
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture

/-!
# Posterior density for a mixture with sequence centers

The parameter reference measure uses simplex coordinates. The variance density includes the
Jacobian of inversion. Only counts with an injective choice of centers contribute to the law.
-/

@[expose] public section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

/-- A state for `N` observations: a number `n` and a parameter `(π, σ², c)` for `n + 1` clusters,
with weights `π : Fin (n + 1) → ℝ`, variances `σ² : Fin (n + 1) → ℝ` and centers
`c : Fin (n + 1) → Fin N` given as indices into the observations. -/
abbrev State (N : ℕ) :=
  Σ n : ℕ, (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N)

/-- A sampler state: a number `n`, a parameter `(π, σ², c)` for `n + 1` clusters as in `State`, and
labels `z : Fin N → Fin (n + 1)`, the cluster currently assigned to each observation. -/
abbrev SamplerState (N : ℕ) :=
  Σ n : ℕ, ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
    (Fin (n + 1) → Fin N)) × (Fin N → Fin (n + 1))

/-- Forget labels when evaluating the parameter-marginal posterior. -/
def parameters {N : ℕ} (s : SamplerState N) : State N :=
  ⟨s.1, s.2.1⟩

/-- For bounds `L` and `U`, a state `(n, (π, σ², c))` is valid when every weight is positive and the
weights sum to `1`, every variance lies in `[L, U]`, and `c` is injective (centers chosen
without replacement among the observation indices). -/
def Valid {N : ℕ} (L U : ℝ) (s : State N) : Prop :=
  (∀ j, 0 < s.2.1 j) ∧ (∑ j, s.2.1 j) = 1 ∧
    (∀ j, s.2.2.1 j ∈ Icc L U) ∧ Function.Injective s.2.2.2

/-- For each `n`, place `paramPosterior D x n γ α β L U` on the states with `n + 1` clusters
and weight it by `clusterWeight r D x γ α β L U n`. Scale the sum by the inverse total weight.
This gives a probability law when `N > 0`, `r > 0`, `γ > 0`, `α > 0`, `β > 0` and
`0 < L < U`. At `r = 0` all the weights vanish and the measure is zero. -/
noncomputable def jointPosterior {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) : Measure (State N) :=
  (∑' n, clusterWeight r D x γ α β L U n)⁻¹ • Measure.sum (fun n =>
    clusterWeight r D x γ α β L U n •
      (paramPosterior D x n γ α β L U).map (Sigma.mk n))

/-- Each labeling has mass given by applying `ENNReal.ofReal` to the ratio of the complete-data
likelihood to the mixture likelihood. This defines a conditional probability law if
`Valid L U s` holds for some `L, U` with `0 < L`. A zero denominator gives the zero measure. -/
noncomputable def conditionalLabels {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (s : State N) : Measure (Fin N → Fin (s.1 + 1)) :=
  Measure.count.withDensity fun z =>
    ENNReal.ofReal (labelProb s.2 z * condLikelihood D x s.2 z / likelihood D x s.2)

/-- The sampler targets the parameter posterior augmented by its conditional label law. -/
noncomputable def augmentedPosterior {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) : Measure (SamplerState N) :=
  (jointPosterior r D x γ α β L U).bind fun s =>
    (conditionalLabels D x s).map fun z => ⟨s.1, s.2, z⟩

/-- Lebesgue measure in simplex coordinates and variances, and counting measure on centers
and positive component counts; this fixes the reference measure for posterior maximization. -/
noncomputable def referenceMeasure (N : ℕ) : Measure (State N) :=
  Measure.sum fun n =>
    (((volume : Measure (Fin n → ℝ)).map simplexCompletion).prod
      ((volume : Measure (Fin (n + 1) → ℝ)).prod
        (Measure.count : Measure (Fin (n + 1) → Fin N)))).map (Sigma.mk n)

/-- For a state `s = (n, (π, σ², c))`, the score is `0` unless `s` is `Valid L U`, and otherwise the
product of the Poisson(`r`) mass of `n + 1`; the Dirichlet(`γ, …, γ`) density of
`(π 0, …, π (n - 1))` (unnormalized density divided by the multivariate Beta function); for each
`j`, the inverse-gamma(`α`, `β`) density at `σ² j`, `gammaPDF α β (σ² j)⁻¹ * ((σ² j)⁻¹) ^ 2`,
divided by the inverse-gamma mass of `[L, U]`; the center prior mass of `c`; and the likelihood
of `(π, σ², c)`. -/
noncomputable def posteriorScore {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) (s : State N) : ℝ≥0∞ := by
  classical
  exact if Valid L U s then
    poissonMeasure r {s.1 + 1} *
      (dirichletDensity (fun _ : Fin (s.1 + 1) => γ)
        (fun j : Fin s.1 => s.2.1 j.castSucc) /
          ENNReal.ofReal (multiBeta (fun _ : Fin (s.1 + 1) => γ))) *
      (∏ j, gammaPDF α β (s.2.2.1 j)⁻¹ *
        ENNReal.ofReal ((s.2.2.1 j)⁻¹ ^ 2) /
          invGammaMeasure α β (Icc L U)) *
      centerPrior N (s.1 + 1) {s.2.2.2} *
      ENNReal.ofReal (likelihood D x s.2)
    else 0

/-- Component density at an observation, using its assigned center and that cluster's variance. -/
noncomputable def assignedDensity {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (s : SamplerState N) (i : Fin N) : ℝ :=
  kernel D (s.2.1.2.1 (s.2.2 i)) (x i) (x (s.2.1.2.2 (s.2.2 i)))

/-- At the birth/death stage, a birth adds one unused observation index to the center set. -/
def IsBirthAt {N : ℕ} (s : SamplerState N) (i : Fin N) (t : SamplerState N) : Prop :=
  t.1 = s.1 + 1 ∧ i ∉ range s.2.1.2.2 ∧
    range t.2.1.2.2 = insert i (range s.2.1.2.2)

/-- A complete iteration changes the component count by at most one; centers may be updated. -/
def IsMove {N : ℕ} (s t : SamplerState N) : Prop :=
  t.1 = s.1 ∨ t.1 = s.1 + 1 ∨ s.1 = t.1 + 1

/-- The OTU state is the first maximum parameter-posterior-density state retained after burn-in.
Labels are marginalized when scoring. No state is returned when no samples remain. -/
noncomputable def otuState {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ)
    (x : Fin N → X) (γ α β L U : ℝ) (samples : List (SamplerState N))
    (burnin : ℕ) : Option (State N) :=
  ((samples.drop burnin).map parameters).argmax (posteriorScore r D x γ α β L U)

/-- Posterior-targeting birth–death sampling with proposal `Q`, acceptance probability `a`, accepted
birth/death kernel `B`, fixed-count update `G` and complete iteration `K`: `Q`, `B`, `G`, `K`
are Markov kernels; `a` is measurable with `a s t ≤ 1`;
`B s = (Q s).withDensity (a s) + (1 - ∫⁻ t, a s t ∂Q s) • dirac s`; `K = G ∘ₖ B`; `K` leaves
`augmentedPosterior` invariant; and from every sampler state with valid parameters, `K ^ n`
converges to `augmentedPosterior` in total variation.

Moreover, for every sampler state `s` with valid parameters: `Q s`-almost every `t` is valid,
has the same count or satisfies `IsBirthAt s i t` or `IsBirthAt t i s` for some `i`, and has
`0 < a s t`; `G s`-almost every `t` is valid with the same count; `K s`-almost every `t` is
valid with `IsMove s t`; every unused index `i` has `0 < Q s {t | IsBirthAt s i t}`; if `s` has
at least two clusters, `0 < Q s {t | ∃ i, IsBirthAt t i s}`; and for unused `i`, `j`,
`assignedDensity D x s j ≤ assignedDensity D x s i` implies
`Q s {t | IsBirthAt s i t} ≤ Q s {t | IsBirthAt s j t}`. -/
def IsSampler {X : Type*} {N : ℕ} (r : ℝ≥0) (D : X → X → ℝ) (x : Fin N → X)
    (γ α β L U : ℝ) (K B Q G : Kernel (SamplerState N) (SamplerState N))
    (a : SamplerState N → SamplerState N → ℝ≥0∞) : Prop :=
  IsMarkovKernel Q ∧ IsMarkovKernel B ∧ IsMarkovKernel G ∧ IsMarkovKernel K ∧
    Measurable (Function.uncurry a) ∧ (∀ s t, a s t ≤ 1) ∧
    (∀ s, B s = (Q s).withDensity (a s) +
      (1 - ∫⁻ t, a s t ∂Q s) • Measure.dirac s) ∧
    K = G ∘ₖ B ∧
    K.Invariant (augmentedPosterior r D x γ α β L U) ∧
    (∀ s, Valid L U (parameters s) →
      Filter.Tendsto (fun n : ℕ =>
        etvDist ((K ^ n) s) (augmentedPosterior r D x γ α β L U))
        Filter.atTop (nhds 0)) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂Q s,
      Valid L U (parameters t) ∧
        (t.1 = s.1 ∨ (∃ i, IsBirthAt s i t) ∨ ∃ i, IsBirthAt t i s) ∧ 0 < a s t) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂G s,
      Valid L U (parameters t) ∧ t.1 = s.1) ∧
    (∀ s, Valid L U (parameters s) → ∀ᵐ t ∂K s,
      Valid L U (parameters t) ∧ IsMove s t) ∧
    (∀ s, Valid L U (parameters s) → ∀ i, i ∉ range s.2.1.2.2 →
      0 < Q s {t | IsBirthAt s i t}) ∧
    (∀ s, Valid L U (parameters s) → 0 < s.1 →
      0 < Q s {t | ∃ i, IsBirthAt t i s}) ∧
    (∀ s, Valid L U (parameters s) → ∀ i j,
      i ∉ range s.2.1.2.2 → j ∉ range s.2.1.2.2 →
      assignedDensity D x s j ≤ assignedDensity D x s i →
        Q s {t | IsBirthAt s i t} ≤ Q s {t | IsBirthAt s j t})

namespace Sampler

noncomputable section

variable {X : Type*} {N n : ℕ} {γ α β L U : ℝ}

/-- Parameters in the slice of `n + 1` clusters. -/
abbrev Param (N n : ℕ) :=
  (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N)

/-- By `MeasurableSpace.measurableSet_iInf`, a map out of a dependent sum of measurable
spaces is measurable if each restriction to an individual summand is measurable. -/
lemma measurable_slices {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {F : Type*} [MeasurableSpace F] {f : (Σ i, E i) → F}
    (h : ∀ i, Measurable fun y => f ⟨i, y⟩) : Measurable f := by
  intro A hA
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => h i hA

/-- A valid state has `s.1 + 1 ≤ N` by `Fintype.card_le_of_injective` on the center map. -/
lemma valid_lt {s : State N} (h : Valid L U s) : s.1 < N := by
  simpa using Fintype.card_le_of_injective _ h.2.2.2

lemma measurable_valid : Measurable (Valid (N := N) L U) := by
  apply measurable_slices
  intro n
  rw [← measurableSet_setOfPred]
  change MeasurableSet {θ : Param N n | (∀ j, 0 < θ.1 j) ∧ ∑ j, θ.1 j = 1 ∧
    (∀ j, θ.2.1 j ∈ Icc L U) ∧ Function.Injective θ.2.2}
  simp only [ofPred_and, ofPred_forall]
  have hi : MeasurableSet {f : Fin (n + 1) → Fin N | Function.Injective f} :=
    (Set.toFinite _).measurableSet
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
    ((MeasurableSet.iInter fun i => (by fun_prop : Measurable (fun θ : Param N n => θ.2.1 i))
      measurableSet_Icc).inter (measurable_snd.snd hi)))

lemma measurable_kernel (D : X → X → ℝ) (x : Fin N → X) (i : Fin N) :
    Measurable (fun p : ℝ × Fin N => kernel D p.1 (x i) (x p.2)) := by
  have hd : Measurable (fun j : Fin N => D (x i) (x j)) := measurable_of_countable _
  exact measurable_uncurry_gaussianPDFReal.comp
    (measurable_const.prodMk (measurable_fst.real_toNNReal.prodMk (hd.comp measurable_snd)))

lemma measurable_likelihood (D : X → X → ℝ) (x : Fin N → X) (n : ℕ) :
    Measurable (fun θ : Param N n => likelihood D x θ) := by
  unfold likelihood
  simp_rw [marginal_joint]
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (by fun_prop : Measurable (fun θ : Param N n => θ.1 j)).mul
    ((measurable_kernel D x i).comp
      (show Measurable (fun θ : Param N n => (θ.2.1 j, θ.2.2 j)) by fun_prop))

section Density

private def varianceDensity (α β L U v : ℝ) : ℝ≥0∞ :=
  (Icc L U).indicator (fun y => gammaPDF α β y⁻¹ * ENNReal.ofReal (y⁻¹ ^ 2) /
    invGammaMeasure α β (Icc L U)) v

private lemma variance_measurable : Measurable (varianceDensity α β L U) := by
  exact ((((measurable_gammaPDFReal α β).ennreal_ofReal.comp measurable_inv).mul
    (measurable_inv.pow_const (2 : ℕ)).ennreal_ofReal).div_const _).indicator measurableSet_Icc

private lemma variance_law (hL : 0 < L) :
    truncInvGammaMeasure α β L U = volume.withDensity (varianceDensity α β L U) := by
  ext A hA
  have hi : MeasurableSet (Icc L U ∩ A) := measurableSet_Icc.inter hA
  have him : (fun x : ℝ => x⁻¹) ⁻¹' (Icc L U ∩ A) =
      (fun x : ℝ => x⁻¹) '' (Icc L U ∩ A) := by
    ext x
    rw [mem_preimage, mem_image]
    exact ⟨fun h => ⟨x⁻¹, h, inv_inv _⟩, by rintro ⟨y, hy, rfl⟩; simpa⟩
  have hd : ∀ x ∈ Icc L U ∩ A, HasDerivWithinAt (fun y => y⁻¹) (-(x ^ 2)⁻¹) (Icc L U ∩ A) x :=
    fun x hx => (hasDerivAt_inv (hL.trans_le hx.1.1).ne').hasDerivWithinAt
  rw [truncInvGammaMeasure_apply, invGammaMeasure_apply _ _ hi, gammaMeasure,
    withDensity_apply _ (measurable_inv hi), him,
    lintegral_image_eq_lintegral_abs_deriv_mul hi hd inv_injective.injOn, withDensity_apply _ hA]
  unfold varianceDensity
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal |-(x ^ 2)⁻¹| * gammaPDF α β x⁻¹) :=
    Measurable.mul (by fun_prop) ((measurable_gammaPDFReal α β).ennreal_ofReal.comp measurable_inv)
  rw [setLIntegral_indicator measurableSet_Icc, inter_comm, ← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro v
  simp only [abs_neg, ← inv_pow, abs_of_nonneg (sq_nonneg v⁻¹), div_eq_mul_inv]
  ac_rfl

private def sliceReference (N n : ℕ) : Measure (Param N n) :=
  ((volume : Measure (Fin n → ℝ)).map simplexCompletion).prod
    ((volume : Measure (Fin (n + 1) → ℝ)).prod Measure.count)

private def priorDensity (γ α β L U : ℝ) (θ : Param N n) : ℝ≥0∞ :=
  (dirichletDensity (fun _ : Fin (n + 1) => γ) (fun j : Fin n => θ.1 j.castSucc) /
    ENNReal.ofReal (multiBeta (fun _ : Fin (n + 1) => γ))) *
    ((∏ j, varianceDensity α β L U (θ.2.1 j)) * centerPrior N (n + 1) {θ.2.2})

private lemma priorDensity_measurable :
    Measurable (priorDensity (N := N) (n := n) γ α β L U) := by
  unfold priorDensity
  refine Measurable.mul ((Measurable.comp (measurable_dirichletDensity _) ?_).div_const _)
    (Measurable.mul (Finset.measurable_prod _ fun j _ => variance_measurable.comp ?_) ?_)
  · fun_prop
  · fun_prop
  · exact (measurable_of_countable (fun z => centerPrior N (n + 1) {z})).comp measurable_snd.snd

private lemma prior_law (N n : ℕ) (γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (hLU : L < U) :
    prior N n γ α β L U = (sliceReference N n).withDensity (priorDensity γ α β L U) := by
  let w := fun p : Fin (n + 1) → ℝ =>
    dirichletDensity (fun _ : Fin (n + 1) => γ) (fun j : Fin n => p j.castSucc) /
      ENNReal.ofReal (multiBeta (fun _ : Fin (n + 1) => γ))
  let v := fun y : Fin (n + 1) → ℝ => ∏ j, varianceDensity α β L U (y j)
  let z := fun f => centerPrior N (n + 1) {f}
  have mw : Measurable w := ((measurable_dirichletDensity _).comp
    (show Measurable (fun p : Fin (n + 1) → ℝ => fun j : Fin n => p j.castSucc)
      by fun_prop)).div_const _
  have mv : Measurable v := Finset.measurable_prod _ fun j _ =>
    variance_measurable.comp (measurable_pi_apply j)
  have mz : Measurable z := measurable_of_countable _
  have hw : weightPrior n γ =
      ((volume : Measure (Fin n → ℝ)).map simplexCompletion).withDensity w := by
    ext A hA
    have ht := measurable_simplexCompletion n
    rw [weightPrior, dirichletMeasure, Measure.map_apply ht hA, withDensity_apply _ (ht hA),
      withDensity_apply _ hA, setLIntegral_map hA mw ht]
    simp only [w, simplexCompletion, Fin.snoc_castSucc]
  have hv : varPrior (n + 1) α β L U = volume.withDensity v := by
    have he := variance_law (α := α) (β := β) (U := U) hL
    have hp : IsProbabilityMeasure (volume.withDensity (varianceDensity α β L U)) :=
      he ▸ isProbabilityMeasure_truncInvGammaMeasure hα hβ hL hLU
    unfold varPrior
    simp_rw [he]
    exact Measure.pi_withDensity (μ := fun _ : Fin (n + 1) => volume)
      (f := fun _ => varianceDensity α β L U) (fun _ => variance_measurable)
  have hz : centerPrior N (n + 1) = Measure.count.withDensity z := by
    refine Measure.ext_of_singleton fun f => ?_
    rw [withDensity_apply _ (measurableSet_singleton f), lintegral_singleton,
      Measure.count_singleton, mul_one]
  rw [prior, hw, hv, hz, prod_withDensity mv mz]
  exact prod_withDensity mw (show Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin N) =>
    v p.1 * z p.2) from (mv.comp measurable_fst).mul (mz.comp measurable_snd))

variable (r : ℝ≥0) (D : X → X → ℝ) (x : Fin N → X)

private lemma score_slice (γ α β L U : ℝ) (θ : Param N n) :
    posteriorScore r D x γ α β L U ⟨n, θ⟩ =
      poissonMeasure r {n + 1} * (priorDensity γ α β L U θ *
        {y : Param N n | Valid L U ⟨n, y⟩}.indicator
          (fun y => ENNReal.ofReal (likelihood D x y)) θ) := by
  classical
  by_cases hv : Valid L U (⟨n, θ⟩ : State N)
  · rw [posteriorScore, ite_eq_left hv,
      indicator_of_mem (show θ ∈ {y : Param N n | Valid L U ⟨n, y⟩} from hv)]
    have he : ∀ j, varianceDensity α β L U (θ.2.1 j) =
        gammaPDF α β (θ.2.1 j)⁻¹ * ENNReal.ofReal ((θ.2.1 j)⁻¹ ^ 2) /
          invGammaMeasure α β (Icc L U) := fun j => indicator_of_mem (hv.2.2.1 j) _
    simp only [priorDensity, he]
    ac_rfl
  · simp [posteriorScore, hv, indicator_of_notMem]

private lemma score_measurable : Measurable (posteriorScore r D x γ α β L U) := by
  apply measurable_slices
  intro n
  simp_rw [score_slice]
  have hv : MeasurableSet {θ : Param N n | Valid L U ⟨n, θ⟩} :=
    MeasurableSpace.measurableSet_iInf.mp
      (measurable_valid (N := N) (L := L) (U := U)).setOf n
  exact measurable_const.mul (priorDensity_measurable.mul
    ((measurable_likelihood D x n).ennreal_ofReal.indicator hv))

private lemma outside (hn : N ≤ n) : clusterWeight r D x γ α β L U n = 0 := by
  have he : {z : Fin (n + 1) → Fin N | Function.Injective z} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    have : n + 1 ≤ N := by simpa using Fintype.card_le_of_injective z h
    omega
  simp [clusterWeight, evidence, prior, centerPrior, he]

private lemma slice_law (n : ℕ) (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β)
    (hL : 0 < L) (hLU : L < U) :
    (sliceReference N n).withDensity (fun θ => posteriorScore r D x γ α β L U ⟨n, θ⟩) =
      clusterWeight r D x γ α β L U n • paramPosterior D x n γ α β L U := by
  by_cases hn : n < N
  · let f := fun θ : Param N n => ENNReal.ofReal (likelihood D x θ)
    let S := {θ : Param N n | Valid L U ⟨n, θ⟩}
    have hS : MeasurableSet S := MeasurableSpace.measurableSet_iInf.mp
      (measurable_valid (N := N) (L := L) (U := U)).setOf n
    have hI : Measurable (S.indicator f) :=
      (measurable_likelihood D x n).ennreal_ofReal.indicator hS
    have hP : (prior N n γ α β L U).restrict S = prior N n γ α β L U := by
      apply Measure.restrict_eq_self_of_ae_mem
      exact (ae_prior N n γ hα hβ hL hLU).mono fun θ h => ⟨h.1.1, h.1.2, h.2⟩
    have he := evidence_pos D x hn hγ hα hβ hL hLU
    have ht := (evidence_le D x n hγ hα hβ hL hLU).trans_lt ENNReal.ofReal_lt_top
    have hs : (fun θ : Param N n => posteriorScore r D x γ α β L U ⟨n, θ⟩) =
        poissonMeasure r {n + 1} • (priorDensity (N := N) (n := n) γ α β L U * S.indicator f) :=
      funext (score_slice r D x γ α β L U)
    rw [hs, withDensity_smul _ (priorDensity_measurable.mul hI),
      withDensity_mul _ priorDensity_measurable hI, ← prior_law N n γ hα hβ hL hLU,
      withDensity_indicator hS, hP, clusterWeight, paramPosterior, smul_smul, mul_assoc,
      ENNReal.mul_inv_cancel he.ne' ht.ne, mul_one]
  · have h0 : (fun θ : Param N n => posteriorScore r D x γ α β L U ⟨n, θ⟩) = 0 := by
      funext θ
      exact ite_eq_right (fun h => hn (valid_lt h))
    rw [h0, withDensity_zero, outside r D x (not_lt.mp hn), zero_smul]

lemma density (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hLU : L < U) :
    jointPosterior r D x γ α β L U = (referenceMeasure N).withDensity
      (fun s => posteriorScore r D x γ α β L U s /
        ∑' n, clusterWeight r D x γ α β L U n) := by
  let f := posteriorScore r D x γ α β L U
  let Z := ∑' n, clusterWeight r D x γ α β L U n
  have hf : Measurable f := score_measurable r D x
  have hdiv : (fun s => f s / Z) = Z⁻¹ • f := by
    funext s
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  change _ = (referenceMeasure N).withDensity (fun s => f s / Z)
  rw [hdiv, withDensity_smul _ hf, jointPosterior, referenceMeasure, withDensity_sum]
  congr 1
  apply Measure.sum_congr
  intro n
  have hi : Measurable (Sigma.mk (β := Param N) n) :=
    fun _ hA => MeasurableSpace.measurableSet_iInf.mp hA n
  ext A hA
  rw [smul_apply, Measure.map_apply hi hA, withDensity_apply _ hA, setLIntegral_map hA hf hi]
  have he := congrArg (fun μ : Measure (Param N n) => μ (Sigma.mk n ⁻¹' A))
    (slice_law r D x n hγ hα hβ hL hLU)
  rw [withDensity_apply _ (hi hA), smul_apply] at he
  exact he.symm

end Density

/-- Combine the `Fin N` family of measures `μ` with coefficients `ENNReal.ofReal (p i)`.
The sampler uses nonnegative weights summing to one for the `N` possible cluster counts. -/
def mix {E : Type*} [MeasurableSpace E] (p : Fin N → ℝ) (μ : Fin N → Measure E) : Measure E :=
  Measure.sum fun i => ENNReal.ofReal (p i) • μ i

/-- Evaluate the mixture on any set, using `Measure.sum_apply_of_countable` for the `Fin N`
family and `ENNReal.ofReal` for its real coefficients. -/
lemma mix_apply {E : Type*} [MeasurableSpace E] (p : Fin N → ℝ) (μ : Fin N → Measure E)
    (A : Set E) : mix p μ A = ∑ i, ENNReal.ofReal (p i) * μ i A := by
  simp only [mix, Measure.sum_apply_of_countable, tsum_fintype, smul_apply, smul_eq_mul]

/-- The probability case of the sampler mixture, from
`MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture` with the nonnegative
real weights summing to one and every component a probability measure. -/
lemma mix_prob {E : Type*} [MeasurableSpace E] {p : Fin N → ℝ} {μ : Fin N → Measure E}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (mix p μ) := by
  have hw : ∑ i, (p i).toNNReal = 1 := by
    apply NNReal.eq
    simpa only [NNReal.coe_sum, Real.coe_toNNReal _ (hp _), NNReal.coe_one] using hs
  rw [mix, Measure.sum_fintype]
  exact (MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.mixture _ hw
    (fun i => ⟨μ i, hμ i⟩)).property

lemma joint_decomposition (D : X → X → ℝ) (x : Fin N → X) (hN : 0 < N) {r : ℝ≥0}
    (hr : 0 < r) (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hLU : L < U) :
    ∃ (π : Fin N → ℝ) (μ : Fin N → Measure (State N)),
      (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ jointPosterior r D x γ α β L U = mix π μ ∧
      (∀ i, IsProbabilityMeasure (μ i)) ∧ ∀ i, ∀ᵐ s ∂μ i, Valid L U s ∧ s.1 = i.val := by
  have hi (k : ℕ) : Measurable (Sigma.mk (β := Param N) k) :=
    fun _ hA => MeasurableSpace.measurableSet_iInf.mp hA k
  let w := clusterWeight r D x γ α β L U
  let Z := ∑' k, w k
  let μ := fun k => (paramPosterior D x k γ α β L U).map (Sigma.mk (β := Param N) k)
  have hsum (g : ℕ → ℝ≥0∞) (hg : ∀ k, N ≤ k → g k = 0) :
      ∑' k, g k = ∑ i : Fin N, g i.val := by
    rw [Fin.sum_univ_eq_sum_range]
    exact tsum_eq_sum fun k hk => hg k (by simpa using hk)
  have hw : ∀ k, N ≤ k → w k = 0 := fun k hk => outside r D x hk
  have hz : Z = ∑ i : Fin N, w i.val := hsum w hw
  have ht (k : ℕ) : w k ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _)
    ((evidence_le D x k hγ hα hβ hL hLU).trans_lt ENNReal.ofReal_lt_top).ne
  have hp (i : Fin N) : 0 < w i.val := by
    refine ENNReal.mul_pos ?_ (evidence_pos D x i.isLt hγ hα hβ hL hLU).ne'
    rw [poissonMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hz0 : 0 < Z := (hp ⟨0, hN⟩).trans_le (le_tsum w 0)
  have hzt : Z ≠ ∞ := hz ▸ ENNReal.sum_ne_top.mpr (fun i _ => ht i.val)
  let π := fun i : Fin N => (Z⁻¹ * w i.val).toReal
  have hc (i : Fin N) : Z⁻¹ * w i.val ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hz0.ne') (ht _)
  refine ⟨π, fun i => μ i.val, fun i => ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr hzt) (hp i).ne') (hc i), ?_, ?_, ?_, ?_⟩
  · unfold π
    rw [← ENNReal.toReal_sum (fun i _ => hc i), ← Finset.mul_sum, ← hz,
      ENNReal.inv_mul_cancel hz0.ne' hzt, ENNReal.toReal_one]
  · ext A hA
    rw [jointPosterior, smul_apply, smul_eq_mul, Measure.sum_apply _ hA, mix_apply]
    change Z⁻¹ * (∑' k, (w k • μ k) A) = _
    rw [hsum (fun k => (w k • μ k) A) (fun k hk => by simp [hw k hk]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_apply, smul_eq_mul, ← mul_assoc, show ENNReal.ofReal (π i) = _ from
        ENNReal.ofReal_toReal (hc i)]
  · intro i
    exact (Measure.isProbabilityMeasure_map_iff
      (hi i.val).aemeasurable).mpr
        (isProbabilityMeasure_paramPosterior D x i.isLt hγ hα hβ hL hLU)
  · intro i
    have hf : Measurable (fun s : State N => s.1) := measurable_slices fun _ => measurable_const
    apply (ae_map_iff (hi i.val).aemeasurable
      (p := fun s => Valid L U s ∧ s.1 = i.val)
      (measurable_valid.setOf.inter (hf (measurableSet_singleton i.val)))).mpr
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (measurable_likelihood D x i.val).ennreal_ofReal).mpr
    exact (ae_prior N i.val γ hα hβ hL hLU).mono fun θ h _ => ⟨⟨h.1.1, h.1.2, h.2⟩, rfl⟩

end
end Sampler
end WantedExt.Biology.SequenceCenterGaussianMixtureWanted
