/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.MultipleDatasetIntegration

/-!
# Tests for the Multiple Dataset Integration model

Concrete checks, computed by unfolding the definitions, on a model with two datasets of binary
measurements, two components, binary component parameters, emission probabilities `3/4` and
`2/3` for a measurement equal to the component parameter, mass parameters `2` and `6`, and the
association prior concentrated at the all-ones matrix:

* `symmetricDirichlet` divides the mass parameter by the number of components;
* the component laws, the marginals of the dataset and parameter priors, the joint law and the
  parameter-marginal density for zero genes, and, for a second model whose density is `0` at the
  measurement `false`, the vanishing of the joint law and of the parameter-marginal density at
  such measurements;
* the MDI conditional prior, the DMA density and the joint density for one gene, with
  proportions `(1/4, 3/4)`, `(1/3, 2/3)` and association `φ 0 1 = 2`;
* the fusion event, posterior and fusion probabilities, the posterior law and the fused genes
  for explicit masses,
  including the boundary case of fusion probability exactly `1/2`, and sample fusion fractions.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.Omics.MultipleDatasetIntegration

open MeasureTheory ProbabilityTheory Finset Domains.Biology.Omics.MultipleDatasetIntegration
open scoped ENNReal

/-- **Test emission probabilities.** The probability `3/4` (dataset `0`) and `2/3` (dataset
`1`) of a binary measurement equal to the component parameter.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.3. -/
noncomputable def emit : Fin 2 → ℝ := ![3 / 4, 2 / 3]

/-- **Test complementary emission probabilities.** The probability `1/4` (dataset `0`) and
`1/3` (dataset `1`) of a binary measurement different from the component parameter.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.3. -/
noncomputable def emitc : Fin 2 → ℝ := ![1 / 4, 1 / 3]

/-- **Test component densities.** The density of a binary measurement `x` given the binary
component parameter `θ` in dataset `k`: `emit k` if `x = θ` and `emitc k` otherwise.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.3. -/
noncomputable def testDensity (k : Fin 2) (θ x : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if θ = x then emit k else emitc k)

/-- **Test model.** Two datasets of binary measurements with counting reference measures, two
components, the densities `testDensity`, component priors concentrated at `true`, mass
parameters `2` and `6`, and the association prior concentrated at the all-ones matrix.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.3.
-/
noncomputable def M0 : Model 2 2 (fun _ => Bool) (fun _ => Bool) where
  ref _ := Measure.count
  sigmaFinite_ref _ := inferInstance
  density := testDensity
  measurable_density _ := measurable_of_countable _
  lintegral_density k θ := by
    rw [lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    have h : emit k + emitc k = 1 := by fin_cases k <;> norm_num [emit, emitc]
    have h' : emitc k + emit k = 1 := by rw [add_comm, h]
    have h0 : 0 ≤ emit k := by fin_cases k <;> norm_num [emit]
    have h1 : 0 ≤ emitc k := by fin_cases k <;> norm_num [emitc]
    cases θ <;>
      simp [testDensity, ← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add h1 h0, h, h']
  basePrior _ := ⟨Measure.dirac true, inferInstance⟩
  mass := ![2, 6]
  mass_pos k := by fin_cases k <;> norm_num
  couplingPrior := ⟨Measure.dirac fun _ _ => 1, inferInstance⟩
  coupling_nonneg := by
    simp only [ProbabilityMeasure.coe_mk, ae_dirac_eq, Filter.eventually_pure]
    exact fun _ _ => zero_le_one

/-! ### Priors -/

/-- **Test: the symmetric Dirichlet prior divides the mass by the number of components.** The
law `symmetricDirichlet 3 6` is the Dirichlet law with parameters `(2, 2, 2)`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem symmetricDirichlet_three_six : symmetricDirichlet 3 6 = dirichletMeasure ![2, 2, 2] := by
  change dirichletMeasure (fun _ : Fin 3 => (6 : ℝ) / ((2 + 1 : ℕ) : ℝ)) = _
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- **Test: the symmetric Dirichlet prior with no components.** The law `symmetricDirichlet 0 5`
is the Dirac measure at the unique point of `Fin 0 → ℝ`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem symmetricDirichlet_zero_five : symmetricDirichlet 0 5 = Measure.dirac 0 := rfl

/-- **Test: a component law in dataset `0`.** The component law with parameter `true` gives
the measurement `true` probability `3/4`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eqs. (1)–(2). -/
theorem componentLaw_M0_zero : M0.componentLaw 0 true {true} = ENNReal.ofReal (3 / 4) := by
  rw [Model.componentLaw, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton]
  simp [M0, testDensity, emit]

/-- **Test: a component law in dataset `1`.** The component law with parameter `true` gives
the measurement `false` probability `1/3`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eqs. (1)–(2). -/
theorem componentLaw_M0_one : M0.componentLaw 1 true {false} = ENNReal.ofReal (1 / 3) := by
  rw [Model.componentLaw, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton]
  simp [M0, testDensity, emitc]

/-- **Test: the proportion marginal of a dataset prior.** The first marginal of the prior of
dataset `1` is the symmetric Dirichlet law with mass parameter `6`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem datasetPrior_M0_fst : (M0.datasetPrior 1).map Prod.fst = symmetricDirichlet 2 6 := by
  rw [Model.datasetPrior, Measure.map_fst_prod]
  simp [M0]

/-- **Test: the association marginal of the parameter prior.** The second marginal of the
parameter prior is the association prior, the Dirac measure at the all-ones matrix.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
theorem paramPrior_M0_snd : M0.paramPrior.map Prod.snd = Measure.dirac fun _ _ => 1 := by
  have : ∀ k, IsProbabilityMeasure (M0.datasetPrior k) := fun k => by
    have := isProbabilityMeasure_symmetricDirichlet 2 (M0.mass_pos k)
    rw [Model.datasetPrior]; infer_instance
  rw [Model.paramPrior, Measure.map_snd_prod, measure_univ, one_smul]
  rfl

/-- **Test: the joint law for zero genes.** With no genes the joint law has total mass `1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
theorem jointLaw_M0_zero_genes : M0.jointLaw 0 Set.univ = 1 := by
  have := M0.isProbabilityMeasure_paramPrior
  have := M0.sigmaFinite_ref
  have hu : (Set.univ : Set (Fin 0 → Fin 2 → Fin 2)) = {fun i => i.elim0} :=
    (Set.eq_univ_of_forall fun c => Set.mem_singleton_iff.2 (Subsingleton.elim c _)).symm
  rw [Model.jointLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [Model.jointDensity, univ_eq_empty, prod_empty, ENNReal.ofReal_one, mul_one,
    lintegral_const, one_mul]
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, ← Set.univ_prod_univ,
    Measure.prod_prod, hu, Measure.count_singleton, Measure.pi_univ]
  simp

/-- **Test: the parameter-marginal density for zero genes.** With no genes the
parameter-marginal joint density is `1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.2 and
2.4. -/
theorem allocationMass_M0_zero_genes (c : Fin 0 → Fin 2 → Fin 2)
    (x : Fin 0 → ∀ _ : Fin 2, Bool) : M0.allocationMass 0 c x = 1 := by
  have := M0.isProbabilityMeasure_paramPrior
  simp [Model.allocationMass, Model.jointDensity]

/-- **Test model with a measurement-only density.** The model `M0` with the component density
replaced by the density `1` at the measurement `true` and `0` at `false`, whatever the component
parameter.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.3.
-/
noncomputable def M1 : Model 2 2 (fun _ => Bool) (fun _ => Bool) :=
  { M0 with
    density := fun _ _ x => ENNReal.ofReal (if x then 1 else 0)
    measurable_density := fun _ => measurable_of_countable _
    lintegral_density := fun _ _ => by
      rw [lintegral_fintype]
      simp [M0] }

/-- **Test: the joint law vanishes where the density does.** For one gene, the joint law of the
model `M1` gives the measurements with `x 0 0 = false` mass `0`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
theorem jointLaw_M1_false :
    M1.jointLaw 1 (Set.univ ×ˢ (Set.univ ×ˢ {x : Fin 1 → ∀ _ : Fin 2, Bool | x 0 0 = false})) =
      0 := by
  have hB : MeasurableSet {x : Fin 1 → ∀ _ : Fin 2, Bool | x 0 0 = false} :=
    (measurableSet_singleton false).preimage (by fun_prop)
  rw [Model.jointLaw, withDensity_apply _ (MeasurableSet.univ.prod (MeasurableSet.univ.prod hB))]
  refine (setLIntegral_congr_fun (MeasurableSet.univ.prod (MeasurableSet.univ.prod hB))
    fun p hp => ?_).trans (lintegral_zero)
  have hx : p.2.2 0 0 = false := hp.2.2
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ 0) (prod_eq_zero (mem_univ 0) ?_))
  simp [M1, hx]

/-- **Test: the parameter-marginal density vanishes where the density does.** For one gene, the
model `M1` gives every allocation together with measurements `x` with `x 0 0 = false`
parameter-marginal density `0`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.2 and
2.4. -/
theorem allocationMass_M1_false (c : Fin 1 → Fin 2 → Fin 2) :
    M1.allocationMass 1 c (fun _ _ => false) = 0 := by
  rw [Model.allocationMass]
  refine (lintegral_congr fun ψ => ?_).trans lintegral_zero
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ 0) (prod_eq_zero (mem_univ 0) ?_))
  simp [M1]

/-! ### The allocation prior and the joint density for one gene -/

/-- **Test proportions.** The proportion vectors `(1/4, 3/4)` and `(1/3, 2/3)` of two datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
noncomputable def π2 : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 3 / 4], ![1 / 3, 2 / 3]]

/-- **Test association parameters.** The matrix with `φ 0 1 = 2`, `φ 1 0 = 100` and diagonal
entries `7`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def φ2 : Fin 2 → Fin 2 → ℝ := ![![7, 2], ![100, 7]]

/-- **Test: the MDI prior probability of agreeing allocations.** For the test proportions and
association parameters the allocations `(1, 1)` have prior probability `9/13`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem agreementProb_π2_φ2 : agreementProb π2 φ2 ![1, 1] = 9 / 13 := by
  rw [agreementProb, agreementNormalizer_fin_two φ2 (by simp [π2, Fin.sum_univ_two]; norm_num)
    (by simp [π2, Fin.sum_univ_two]; norm_num)]
  simp [agreementWeight, agreementFactor_fin_two, Fin.prod_univ_two, Fin.sum_univ_two, π2, φ2]
  norm_num

/-- **Test: the MDI conditional prior at agreeing allocations.** The conditional prior with the
test proportions and association parameters gives `{(1, 1)}` probability `9/13`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem allocationPrior_π2_φ2 : allocationPrior π2 φ2 {![1, 1]} = ENNReal.ofReal (9 / 13) := by
  rw [allocationPrior, agreementLaw_singleton, agreementProb_π2_φ2]

/-- **Test: the MDI conditional prior without association.** With all association parameters
zero the conditional prior gives `{(1, 1)}` probability `3/4 · 2/3 = 1/2`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
the paragraph after Eq. (3). -/
theorem allocationPrior_π2_zero : allocationPrior π2 0 {![1, 1]} = ENNReal.ofReal (1 / 2) := by
  rw [allocationPrior, agreementLaw_singleton, agreementProb,
    agreementNormalizer_fin_two 0 (by simp [π2, Fin.sum_univ_two]; norm_num)
      (by simp [π2, Fin.sum_univ_two]; norm_num)]
  congr 1
  simp [agreementWeight, Fin.prod_univ_two, π2]
  norm_num

/-- **Test: a DMA joint density.** In dataset `0` with proportions `(1/4, 3/4)` and component
parameters `(true, false)`, one gene allocated to component `1` with measurement `true` has
density `3/4 · 1/4`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1,
Eq. (2). -/
theorem dmaDensity_M0 :
    M0.dmaDensity (n := 1) 0 (π2 0, ![true, false]) ![1] ![true] =
      ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 4) := by
  simp [Model.dmaDensity, M0, testDensity, emitc, π2]

/-- **Test parameters.** Dataset `0` has proportions `(1/4, 3/4)` and component parameters
`(true, false)`, dataset `1` has proportions `(1/3, 2/3)` and component parameters
`(false, true)`, and the association parameters are `φ2`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
noncomputable def ψ0 : Params 2 2 (fun _ => Bool) :=
  (![(π2 0, ![true, false]), (π2 1, ![false, true])], φ2)

/-- **Test: the joint density of one gene.** With the test parameters, allocations `(1, 1)` and
measurements `(true, true)` have joint density `9/13 · (1/4 · 2/3)`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Sections 2.1–2.2,
Eqs. (2)–(3). -/
theorem jointDensity_M0_ψ0 :
    M0.jointDensity 1 ψ0 ![![1, 1]] ![fun _ => true] =
      ENNReal.ofReal (9 / 13) * (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (2 / 3)) := by
  have hπ : (fun k => (ψ0.1 k).1) = π2 := by
    funext k; fin_cases k <;> rfl
  rw [Model.jointDensity, hπ]
  simp only [Fin.prod_univ_one, Fin.prod_univ_two]
  have hc : (![![1, 1]] : Fin 1 → Fin 2 → Fin 2) 0 = ![1, 1] := rfl
  rw [hc, show ψ0.2 = φ2 from rfl, agreementProb_π2_φ2]
  simp [M0, testDensity, emit, emitc, ψ0]

/-! ### Posterior and fusion probabilities -/

/-- **Sums over the allocations of one gene in two datasets.** A sum over allocations
`c : Fin 1 → Fin 2 → Fin 2` is the double sum over `(c 0 0, c 0 1)`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem sum_alloc_one {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Fin 2 → Fin 2) → M) :
    ∑ c, f c = ∑ a, ∑ b, f fun _ => ![a, b] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2 → Fin 2)).symm.sum_comp,
    ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg f ?_
  funext i j
  fin_cases i
  fin_cases j <;> rfl

/-- **Test masses.** The masses `1, 2, 3, 4` of the allocations `(0, 0), (0, 1), (1, 0), (1, 1)`
of one gene in two datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def m1 (c : Fin 1 → Fin 2 → Fin 2) : ℝ≥0∞ :=
  ENNReal.ofReal ((![![1, 2], ![3, 4]] : Fin 2 → Fin 2 → ℝ) (c 0 0) (c 0 1))

/-- **Test masses with more agreement.** The masses `1, 2, 3, 5` of the allocations
`(0, 0), (0, 1), (1, 0), (1, 1)` of one gene in two datasets.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def m2 (c : Fin 1 → Fin 2 → Fin 2) : ℝ≥0∞ :=
  ENNReal.ofReal ((![![1, 2], ![3, 5]] : Fin 2 → Fin 2 → ℝ) (c 0 0) (c 0 1))

/-- **Test: membership in a fusion event.** The allocation `(1, 1)` of gene `0` lies in the
fusion event across datasets `{0, 1}`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem mem_fusionEvent_11 :
    (fun _ => ![1, 1] : Fin 1 → Fin 2 → Fin 2) ∈ fusionEvent 1 {0, 1} 0 := by
  decide

/-- **Test: non-membership in a fusion event.** The allocation `(0, 1)` of gene `0` does not lie
in the fusion event across datasets `{0, 1}`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem not_mem_fusionEvent_01 :
    (fun _ => ![0, 1] : Fin 1 → Fin 2 → Fin 2) ∉ fusionEvent 1 {0, 1} 0 := by
  decide

/-- **Test: total mass of `m1`.** The masses `m1` sum to `10`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem sum_m1 : ∑ c, m1 c = ENNReal.ofReal 10 := by
  rw [sum_alloc_one]
  simp only [m1, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Test: posterior probability of one allocation.** Under the masses `m1` the allocation
`(1, 0)` has posterior probability `3/10`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem posteriorProb_m1_10 :
    posteriorProb m1 {fun _ => ![1, 0]} = ENNReal.ofReal (3 / 10) := by
  rw [posteriorProb, sum_singleton, sum_m1,
    show m1 (fun _ => ![1, 0]) = ENNReal.ofReal 3 by simp [m1],
    ← ENNReal.ofReal_div_of_pos (by norm_num)]

/-- **Test: the posterior law at one allocation.** Under the masses `m1` the posterior law
gives the allocation `(1, 0)` mass `3/10`, computed from the definition of the law.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem posteriorMeasure_m1_10 :
    posteriorMeasure m1 {fun _ => ![1, 0]} = ENNReal.ofReal (3 / 10) := by
  rw [← posteriorProb_m1_10]
  simp [posteriorMeasure, Set.indicator_apply]

/-- **Test: posterior fusion probability at the boundary.** Under the masses `m1` the posterior
fusion probability of gene `0` across datasets `{0, 1}` is `(1 + 4)/10 = 1/2`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_m1 : fusionProb m1 {0, 1} 0 = ENNReal.ofReal (1 / 2) := by
  have hev : ∑ c ∈ fusionEvent 1 {0, 1} 0, m1 c = ENNReal.ofReal 5 := by
    rw [fusionEvent, sum_filter, sum_alloc_one]
    simp +decide [m1, Fin.sum_univ_two]
    norm_num
  rw [fusionProb, posteriorProb, hev, sum_m1, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **Test: fusion across one dataset.** Under the masses `m1` the posterior fusion probability
of gene `0` across dataset `{1}` is `10/10 = 1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_m1_single : fusionProb m1 {1} 0 = 1 := by
  have hev : fusionEvent 1 {1} 0 = (univ : Finset (Fin 1 → Fin 2 → Fin 2)) := by decide
  rw [fusionProb, posteriorProb, hev, sum_m1, ENNReal.div_self (by simp) (by simp)]

/-- **Test: a gene with fusion probability exactly one half is not fused.** Under the masses
`m1` no gene is fused across datasets `{0, 1}`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusedGenes_m1 : fusedGenes m1 {0, 1} = ∅ := by
  ext i
  fin_cases i
  simp [fusedGenes, fusionProb_m1]

/-- **Test: posterior fusion probability over one half.** Under the masses `m2` the posterior
fusion probability of gene `0` across datasets `{0, 1}` is `(1 + 5)/11 = 6/11`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_m2 : fusionProb m2 {0, 1} 0 = ENNReal.ofReal (6 / 11) := by
  have hev : ∑ c ∈ fusionEvent 1 {0, 1} 0, m2 c = ENNReal.ofReal 6 := by
    rw [fusionEvent, sum_filter, sum_alloc_one]
    simp +decide [m2, Fin.sum_univ_two]
    norm_num
  have htot : ∑ c, m2 c = ENNReal.ofReal 11 := by
    rw [sum_alloc_one]
    simp only [m2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [fusionProb, posteriorProb, hev, htot, ← ENNReal.ofReal_div_of_pos (by norm_num)]

/-- **Test: a gene with fusion probability over one half is fused.** Under the masses `m2`
gene `0` is fused across datasets `{0, 1}`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusedGenes_m2 : fusedGenes m2 {0, 1} = {0} := by
  have h : (2⁻¹ : ℝ≥0∞) < ENNReal.ofReal (6 / 11) := by
    rw [← one_div, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  ext i
  fin_cases i
  simp [fusedGenes, fusionProb_m2, h]

/-- **Test samples.** Three sampled allocations of one gene: `(0, 0)`, `(0, 1)` and `(1, 1)`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
def samples3 : Fin 3 → Fin 1 → Fin 2 → Fin 2 :=
  ![fun _ => ![0, 0], fun _ => ![0, 1], fun _ => ![1, 1]]

/-- **Test: a sample fusion fraction.** Two of the three test samples have equal allocations
in datasets `0` and `1`, so the fraction is `2/3`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionFraction_samples3 : fusionFraction samples3 {0, 1} 0 = 2 / 3 := by
  have h : (univ.filter fun t => samples3 t ∈ fusionEvent 1 {0, 1} 0).card = 2 := by decide
  rw [fusionFraction, h]
  norm_num

/-- **Test: a sample fusion fraction across one dataset.** Every test sample is in the fusion
event across dataset `{1}`, so the fraction is `1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionFraction_samples3_single : fusionFraction samples3 {1} 0 = 1 := by
  have h : (univ.filter fun t => samples3 t ∈ fusionEvent 1 {1} 0).card = 3 := by decide
  rw [fusionFraction, h]
  norm_num

/-! ### Two genes and the association prior -/

/-- **Test: the fusion event of a gene ignores the other genes.** For two genes allocated to
`(0, 0)` and `(0, 1)`, the allocation lies in the fusion event of gene `0` across datasets
`{0, 1}` and not in the fusion event of gene `1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionEvent_two_genes :
    (![![0, 0], ![0, 1]] : Fin 2 → Fin 2 → Fin 2) ∈ fusionEvent 2 {0, 1} 0 ∧
      (![![0, 0], ![0, 1]] : Fin 2 → Fin 2 → Fin 2) ∉ fusionEvent 2 {0, 1} 1 := by
  decide

/-- **Test masses for two genes.** The mass `1` on the allocation of two genes in two datasets
with gene `0` at `(0, 0)` and gene `1` at `(0, 1)`, and the mass `0` on every other allocation.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
noncomputable def mPt (c : Fin 2 → Fin 2 → Fin 2) : ℝ≥0∞ :=
  if c = ![![0, 0], ![0, 1]] then 1 else 0

/-- **Test: fusion probabilities of two genes.** Under the masses `mPt` gene `0` is fused across
datasets `{0, 1}` with posterior probability `1` and gene `1` with posterior probability `0`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusionProb_mPt :
    fusionProb mPt {0, 1} 0 = 1 ∧ fusionProb mPt {0, 1} 1 = 0 := by
  refine ⟨?_, ?_⟩
  · simp [fusionProb, posteriorProb, mPt, fusionEvent_two_genes.1]
  · simp [fusionProb, posteriorProb, mPt, fusionEvent_two_genes.2]

/-- **Test: only the gene with agreeing allocations is fused.** Under the masses `mPt` the set
of genes fused across datasets `{0, 1}` is `{0}`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4. -/
theorem fusedGenes_mPt : fusedGenes mPt {0, 1} = {0} := by
  ext i
  fin_cases i <;> simp [fusedGenes, fusionProb_mPt.1, fusionProb_mPt.2, ENNReal.inv_lt_one]

/-- **Test: an association prior with a negative entry gives no model.** No MDI model of two
datasets of binary measurements with two components has as association prior the Dirac measure
at the matrix with every entry `-1`.

Source: P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated
clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2,
Eq. (3). -/
theorem not_exists_model_negative_coupling :
    ¬ ∃ M : Model 2 2 (fun _ => Bool) (fun _ => Bool),
      (M.couplingPrior : Measure (Fin 2 → Fin 2 → ℝ)) = Measure.dirac fun _ _ => -1 := by
  rintro ⟨M, hM⟩
  have h := M.coupling_nonneg
  rw [hM, ae_dirac_eq, Filter.eventually_pure] at h
  have := h 0 0
  norm_num at this

end DomainsTest.Biology.Omics.MultipleDatasetIntegration
