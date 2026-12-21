/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PlateEffects
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure

/-!
# Tests for `Domains.Biology.Omics.PlateEffects`

* An explicit plate-effect model with two plates of two cells: plate effects `1/2` or `3/2` with
  probability `1/2` each (mean `1`, variance `1/4`), cell biases `1`, and counts equal to their
  conditional means `δ_k θ_j c`. It satisfies every hypothesis of `IsPlateEffectModel`, and in it
  * two cells of one plate have covariance `c² / 4` and, for `c ≠ 0`, are not independent, while
    the two plate sums are independent (genuine replicates);
  * every cell has variance `c² / 4`, and the mean of the four cells has variance `c² / 8`, twice
    the value `c² / 16` for independent cells (pseudo-replication);
  * every conditional variance given the full effects is `0`, yet the plate sum has variance at
    least `c²`: conditional and unconditional variance differ.
* A second model with constant effects `1`, the trivial conditioning σ-algebra and counts
  `c + ε_j` with independent noise `ε_j = ±1` of mean `0`. It satisfies every hypothesis of
  `IsPlateEffectModel` with `v = 0`, every count has conditional variance `1` given the effects,
  and the plate sum of two cells has conditional variance `2` (`condVar_sum_count`).
* For `a ≥ 0` and `φ > 0`, independent negative binomial counts with mean `a` and size `1 / φ`
  have variance `a + φ a²`, the mean–variance relation `condCV2_sum_count_of_negBinomial` assumes,
  and a sum of `n` of them has variance `n a + n φ a²`.
* Expectations of logarithms are not ratios of means: for independent counts equal to `1` or `3`
  with probability `1/2` each, the mean of a pair is distributed with the same mean `2` as one
  count, but its expected logarithm differs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open Domains.Biology.Omics.PlateEffects MathlibExt.Biology.Omics.Pseudobulk

namespace DomainsTest.Biology.Omics.PlateEffects

/-! ### The two-point law -/

/-- The law putting mass `1/2` on each of `a` and `b`. -/
noncomputable def twoPoint (a b : ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • (Measure.dirac a + Measure.dirac b)

instance (a b : ℝ) : IsProbabilityMeasure (twoPoint a b) := by
  constructor
  simp only [twoPoint, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem integral_twoPoint (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂twoPoint a b = (g a + g b) / 2 := by
  rw [twoPoint, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem ae_twoPoint (a b : ℝ) : ∀ᵐ x ∂twoPoint a b, x = a ∨ x = b := by
  rw [twoPoint]
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (Or.inl rfl)
  · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (Or.inr rfl)

theorem memLp_id_twoPoint (a b : ℝ) : MemLp id 2 (twoPoint a b) :=
  ((memLp_dirac (by simp)).add_measure (memLp_dirac (by simp))).smul_measure (by simp)

/-! ### An explicit plate-effect model -/

/-- Effects are indexed by the two plates and the four cells `(plate, slot)`. -/
abbrev Idx : Type := Fin 2 ⊕ Fin 2 × Fin 2

/-- Laws of the effects: plate effects `1/2` or `3/2`, cell biases `1`. -/
noncomputable def law : Idx → Measure ℝ :=
  Sum.elim (fun _ ↦ twoPoint (1 / 2) (3 / 2)) fun _ ↦ Measure.dirac 1

instance (i : Idx) : IsProbabilityMeasure (law i) := by
  cases i <;> simp only [law, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- Independent effects. -/
noncomputable abbrev P : Measure (Idx → ℝ) := Measure.pi law

/-- Plate effects. -/
def δ (k : Fin 2) (ω : Idx → ℝ) : ℝ := ω (Sum.inl k)

/-- Cell biases. -/
def θ (j : Fin 2 × Fin 2) (ω : Idx → ℝ) : ℝ := ω (Sum.inr j)

/-- Counts equal to their conditional means. -/
def Y (c : ℝ) (j : Fin 2 × Fin 2) (ω : Idx → ℝ) : ℝ := δ j.1 ω * θ j ω * c

theorem ae_eval {i : Idx} {p : ℝ → Prop} (h : ∀ᵐ x ∂law i, p x) : ∀ᵐ ω ∂P, p (ω i) :=
  (measurePreserving_eval law i).quasiMeasurePreserving.ae h

theorem integral_eval (i : Idx) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω i) ∂P = ∫ x, g x ∂law i := by
  rw [← (measurePreserving_eval law i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]

theorem memLp_eval (i : Idx) : MemLp (fun ω : Idx → ℝ ↦ ω i) 2 P := by
  have h : MemLp id 2 (law i) := by
    cases i
    · exact memLp_id_twoPoint _ _
    · exact memLp_dirac (by simp)
  exact h.comp_measurePreserving (measurePreserving_eval law i)

theorem ae_bound (j : Fin 2 × Fin 2) :
    ∀ᵐ ω ∂P, (ω (Sum.inl j.1) = 1 / 2 ∨ ω (Sum.inl j.1) = 3 / 2) ∧ ω (Sum.inr j) = 1 := by
  filter_upwards [ae_eval (i := Sum.inl j.1) (ae_twoPoint _ _),
    ae_eval (i := Sum.inr j) (p := fun x ↦ x = 1) (by
      change ∀ᵐ x ∂Measure.dirac (1 : ℝ), x = 1
      rw [ae_dirac_eq]; exact Filter.eventually_pure.2 rfl)] with ω h1 h2
  exact ⟨h1, h2⟩

theorem measurable_Y (c : ℝ) (j : Fin 2 × Fin 2) : Measurable (Y c j) := by
  unfold Y δ θ; fun_prop

theorem memLp_Y (c : ℝ) (j : Fin 2 × Fin 2) : MemLp (Y c j) 2 P := by
  refine MemLp.of_bound (measurable_Y c j).aestronglyMeasurable (3 / 2 * |c|) ?_
  filter_upwards [ae_bound j] with ω ⟨h1, h2⟩
  simp only [Y, δ, θ, Real.norm_eq_abs, abs_mul, h2, mul_one]
  rcases h1 with h1 | h1
  · rw [h1]; norm_num; nlinarith [abs_nonneg c]
  · rw [h1]; norm_num

/-- The explicit model satisfies every hypothesis of the plate-effect model, with the full
σ-algebra of the effects as conditioning σ-algebra. -/
theorem isPlateEffectModel (c : ℝ) :
    IsPlateEffectModel (inferInstance : MeasurableSpace (Idx → ℝ)) P Prod.fst δ θ (Y c) c
      (1 / 4) where
  le := le_rfl
  stronglyMeasurable_plateEffect k := (measurable_pi_apply _).stronglyMeasurable
  stronglyMeasurable_cellBias j := (measurable_pi_apply _).stronglyMeasurable
  iIndepFun_effects := by
    have : Sum.elim δ θ = fun i (ω : Idx → ℝ) ↦ id (ω i) := by
      funext i ω; cases i <;> rfl
    rw [this]
    exact iIndepFun_pi fun i ↦ aemeasurable_id
  plateEffect_pos k := by
    filter_upwards [ae_eval (i := Sum.inl k) (ae_twoPoint _ _)] with ω h
    simp only [δ]; rcases h with h | h <;> rw [h] <;> norm_num
  cellBias_pos j := by
    filter_upwards [ae_bound (j.1, j.2)] with ω h
    simp only [θ, h.2]; norm_num
  memLp_plateEffect k := memLp_eval _
  integral_plateEffect k := by
    rw [show (∫ ω, δ k ω ∂P) = ∫ ω, id (ω (Sum.inl k)) ∂P from rfl,
      integral_eval _ measurable_id]
    simp only [law, Sum.elim_inl]
    rw [integral_twoPoint]; norm_num
  variance_plateEffect k := by
    have h : Var[fun ω ↦ ω (Sum.inl k); P] = Var[id; law (Sum.inl k)] :=
      (measurePreserving_eval law (Sum.inl k)).variance_fun_comp (f := id) aemeasurable_id
    rw [show δ k = fun ω ↦ ω (Sum.inl k) from rfl, h]
    change Var[id; twoPoint (1 / 2) (3 / 2)] = 1 / 4
    rw [variance_eq_sub (memLp_id_twoPoint _ _)]
    simp only [Pi.pow_apply, id]
    rw [integral_twoPoint, integral_twoPoint]; norm_num
  memLp_cellBias j := memLp_eval _
  integral_cellBias j := by
    rw [show (∫ ω, θ j ω ∂P) = ∫ ω, id (ω (Sum.inr j)) ∂P from rfl,
      integral_eval _ measurable_id]
    simp [law]
  memLp_count := memLp_Y c
  condExp_count j := by
    rw [condExp_of_stronglyMeasurable le_rfl (measurable_Y c j).stronglyMeasurable
      ((memLp_Y c j).integrable one_le_two)]
    rfl
  condExp_mul_count j j' _ := by
    rw [condExp_of_stronglyMeasurable le_rfl
        ((measurable_Y c j).mul (measurable_Y c j')).stronglyMeasurable
        ((memLp_Y c j).integrable_mul (memLp_Y c j')),
      condExp_of_stronglyMeasurable le_rfl (measurable_Y c j).stronglyMeasurable
        ((memLp_Y c j).integrable one_le_two),
      condExp_of_stronglyMeasurable le_rfl (measurable_Y c j').stronglyMeasurable
        ((memLp_Y c j').integrable one_le_two)]

/-! ### Pseudo-replication versus genuine independence -/

/-- Two cells of one plate have covariance `c² / 4`. -/
example (c : ℝ) : cov[Y c (0, 0), Y c (0, 1); P] = c ^ 2 * (1 / 4) :=
  (isPlateEffectModel c).covariance_count_samePlate (by decide) rfl

/-- For `c ≠ 0`, two cells of one plate are not independent. -/
example {c : ℝ} (hc : c ≠ 0) : ¬ IndepFun (Y c (0, 0)) (Y c (0, 1)) P :=
  (isPlateEffectModel c).not_indepFun_samePlate hc (by norm_num) (by decide) rfl

/-- Cells of different plates are uncorrelated. -/
example (c : ℝ) : cov[Y c (0, 0), Y c (1, 1); P] = 0 :=
  (isPlateEffectModel c).covariance_count_otherPlate (by decide)

/-- Every cell has variance `c² / 4`: its count is `c δ_k` almost surely. -/
theorem variance_Y (c : ℝ) (j : Fin 2 × Fin 2) : Var[Y c j; P] = c ^ 2 * (1 / 4) := by
  have hae : Y c j =ᵐ[P] fun ω ↦ c * δ j.1 ω := by
    filter_upwards [ae_bound j] with ω h
    simp only [Y, θ, h.2, mul_one]; ring
  rw [variance_congr hae, variance_const_mul, (isPlateEffectModel c).variance_plateEffect]

/-- **Pseudo-replication.** The cell-level mean of the four cells has variance `c² / 8`, twice the
value `c² / 16` that treating the cells as independent replicates gives. -/
example {c : ℝ} (hc : c ≠ 0) :
    Var[cellMean (Y c); P] = c ^ 2 / 8 ∧ c ^ 2 / 16 < Var[cellMean (Y c); P] := by
  obtain ⟨h1, h2⟩ := (isPlateEffectModel c).pseudoreplication (variance_Y c) (by simp) hc
    (by norm_num)
  simp only [trueVar, Fintype.card_fin] at h1 h2
  norm_num at h1 h2
  rw [h1] at h2 ⊢
  refine ⟨by ring, by linarith⟩

/-- The total count of the two cells of plate `0` has variance larger than the sum of the two
cell variances. -/
example {c : ℝ} (hc : c ≠ 0) :
    ∑ j ∈ plateCells (Prod.fst : Fin 2 × Fin 2 → Fin 2) 0, Var[Y c j; P]
      < Var[plateSum Prod.fst (Y c) 0; P] :=
  (isPlateEffectModel c).sum_variance_lt_variance_sum_count hc (by norm_num)
    (j₀ := (0, 0)) (j₁ := (0, 1)) (by decide) (by decide) (by decide) rfl

/-- The direct group-mean theorem applies to one distinct pair on a plate. -/
example {c : ℝ} (hc : c ≠ 0) :
    (∑ j, Var[Y c j; P]) / (Fintype.card (Fin 2 × Fin 2) : ℝ) ^ 2 <
      Var[fun ω => (∑ j, Y c j ω) / Fintype.card (Fin 2 × Fin 2); P] :=
  (isPlateEffectModel c).sum_variance_div_sq_lt_variance_mean hc (by norm_num)
    (j₀ := (0, 0)) (j₁ := (0, 1)) (by decide) rfl

theorem plateCells_zero : plateCells (Prod.fst : Fin 2 × Fin 2 → Fin 2) 0 = {(0, 0), (0, 1)} := by
  decide

theorem plateCells_one : plateCells (Prod.fst : Fin 2 × Fin 2 → Fin 2) 1 = {(1, 0), (1, 1)} := by
  decide

/-- **The two plate sums are independent**: they are functions of disjoint sets of independent
effects. -/
theorem indepFun_plateSum (c : ℝ) :
    IndepFun (plateSum Prod.fst (Y c) 0) (plateSum Prod.fst (Y c) 1) P := by
  let S0 : Finset Idx := {Sum.inl 0, Sum.inr (0, 0), Sum.inr (0, 1)}
  let S1 : Finset Idx := {Sum.inl 1, Sum.inr (1, 0), Sum.inr (1, 1)}
  have hd : Disjoint S0 S1 := by decide
  have hind := (iIndepFun_pi (μ := law) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun_finset
    S0 S1 hd fun i ↦ measurable_pi_apply i
  let g0 : (S0 → ℝ) → ℝ := fun x ↦
    x ⟨Sum.inl 0, by decide⟩ * x ⟨Sum.inr (0, 0), by decide⟩ * c +
      x ⟨Sum.inl 0, by decide⟩ * x ⟨Sum.inr (0, 1), by decide⟩ * c
  let g1 : (S1 → ℝ) → ℝ := fun x ↦
    x ⟨Sum.inl 1, by decide⟩ * x ⟨Sum.inr (1, 0), by decide⟩ * c +
      x ⟨Sum.inl 1, by decide⟩ * x ⟨Sum.inr (1, 1), by decide⟩ * c
  have hg0 : Measurable g0 := by fun_prop
  have hg1 : Measurable g1 := by fun_prop
  have h := hind.comp hg0 hg1
  convert h using 1
  · funext ω
    simp [plateSum, plateCells_zero, Y, δ, θ, g0]
  · funext ω
    simp [plateSum, plateCells_one, Y, δ, θ, g1]

/-! ### Conditional versus unconditional variance -/

/-- **Conditional and unconditional variance differ.** Given the full effects, the plate sum has
conditional variance `0`; its unconditional variance is at least `v (E Z)² = c²`. -/
example (c : ℝ) :
    Var[plateSum Prod.fst (Y c) 0; P | (inferInstance : MeasurableSpace (Idx → ℝ))] =ᵐ[P] 0 ∧
      c ^ 2 ≤ Var[plateSum Prod.fst (Y c) 0; P] := by
  have h := isPlateEffectModel c
  have hZm : Measurable (plateSum Prod.fst (Y c) 0) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_Y c j
  have hZ : MemLp (plateSum Prod.fst (Y c) 0) 2 P :=
    memLp_finsetSum _ fun j _ ↦ memLp_Y c j
  refine ⟨?_, ?_⟩
  · rw [condVar_of_stronglyMeasurable (hm := le_rfl) hZm.stronglyMeasurable (by
      rw [condExp_of_stronglyMeasurable le_rfl hZm.stronglyMeasurable
        (hZ.integrable one_le_two), sub_self]
      simp)]
    rw [condExp_of_stronglyMeasurable le_rfl hZm.stronglyMeasurable (hZ.integrable one_le_two)]
    exact Eventually.of_forall fun ω ↦ by simp
  · have := h.mul_sq_integral_le_variance_plateSum 0
    rw [h.integral_plateSum, plateCells_zero] at this
    simp at this
    nlinarith [this]

/-! ### A model with nonzero conditional variance -/

/-- Indices of the second model: the effects, then one noise term per cell. -/
abbrev Idx₂ : Type := Idx ⊕ Fin 2 × Fin 2

/-- Laws of the second model: every effect is `1`, and the noise of each cell is `-1` or `1` with
probability `1/2` each. -/
noncomputable def law₂ : Idx₂ → Measure ℝ :=
  Sum.elim (fun _ ↦ Measure.dirac 1) fun _ ↦ twoPoint (-1) 1

instance (i : Idx₂) : IsProbabilityMeasure (law₂ i) := by
  cases i <;> simp only [law₂, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- Independent coordinates. -/
noncomputable abbrev P₂ : Measure (Idx₂ → ℝ) := Measure.pi law₂

/-- Counts `c + ε_j`, with the centered noise `ε_j` of cell `j`. -/
def Y₂ (c : ℝ) (j : Fin 2 × Fin 2) (ω : Idx₂ → ℝ) : ℝ := c + ω (Sum.inr j)

theorem memLp_eval₂ (i : Idx₂) : MemLp (fun ω : Idx₂ → ℝ ↦ ω i) 2 P₂ := by
  have h : MemLp id 2 (law₂ i) := by
    cases i
    · exact memLp_dirac (by simp)
    · exact memLp_id_twoPoint _ _
  exact h.comp_measurePreserving (measurePreserving_eval law₂ i)

theorem integral_noise_fun (j : Fin 2 × Fin 2) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω (Sum.inr j)) ∂P₂ = (g (-1) + g 1) / 2 := by
  rw [show (∫ ω, g (ω (Sum.inr j)) ∂P₂) = ∫ x, g x ∂(P₂.map fun ω ↦ ω (Sum.inr j)) from
      (integral_map (measurable_pi_apply _).aemeasurable hg.aestronglyMeasurable).symm,
    (measurePreserving_eval law₂ (Sum.inr j)).map_eq]
  simp only [law₂, Sum.elim_inr]
  exact integral_twoPoint _ _ g

theorem integral_Y₂ (c : ℝ) (j : Fin 2 × Fin 2) : ∫ ω, Y₂ c j ω ∂P₂ = c := by
  unfold Y₂
  have h := integral_noise_fun j measurable_id
  simp only [id] at h
  rw [integral_add (integrable_const c) ((memLp_eval₂ _).integrable one_le_two), h]
  simp

/-- With constant effects `1`, the trivial conditioning σ-algebra and centered noise, the counts
`c + ε_j` satisfy every hypothesis of the plate-effect model, with `v = 0`. Given the effects, a
count keeps its noise. -/
theorem isPlateEffectModel₂ (c : ℝ) :
    IsPlateEffectModel ⊥ P₂ Prod.fst (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) (Y₂ c) c 0 where
  le := bot_le
  stronglyMeasurable_plateEffect _ := stronglyMeasurable_const
  stronglyMeasurable_cellBias _ := stronglyMeasurable_const
  iIndepFun_effects := by
    have h := ((iIndepFun_pi (μ := law₂) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp
      Sum.inl_injective).comp (fun _ (_ : ℝ) ↦ (1 : ℝ)) fun _ ↦ measurable_const
    convert h using 1
    funext i ω
    cases i <;> rfl
  plateEffect_pos _ := ae_of_all _ fun _ ↦ one_pos
  cellBias_pos _ := ae_of_all _ fun _ ↦ one_pos
  memLp_plateEffect _ := memLp_const 1
  integral_plateEffect _ := by simp
  variance_plateEffect _ := by
    rw [variance_eq_sub (memLp_const 1)]
    simp
  memLp_cellBias _ := memLp_const 1
  integral_cellBias _ := by simp
  memLp_count j := (memLp_const c).add (memLp_eval₂ (Sum.inr j))
  condExp_count j := by
    rw [condExp_bot]
    exact Eventually.of_forall fun _ ↦ by simp [integral_Y₂]
  condExp_mul_count j j' hj := by
    rw [condExp_bot, condExp_bot, condExp_bot]
    have hind := (iIndepFun_pi (μ := law₂) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
      (fun e ↦ hj (Sum.inr_injective e) : (Sum.inr j : Idx₂) ≠ Sum.inr j')
    have hY := hind.comp (measurable_const_add c) (measurable_const_add c)
    refine Eventually.of_forall fun _ ↦ ?_
    exact hY.integral_mul_eq_mul_integral
      ((measurable_const_add c).comp (measurable_pi_apply _)).aestronglyMeasurable
      ((measurable_const_add c).comp (measurable_pi_apply _)).aestronglyMeasurable

/-- In the second model every count has conditional variance `1` given the effects. -/
theorem condVar_Y₂ (c : ℝ) (j : Fin 2 × Fin 2) :
    Var[Y₂ c j; P₂ | ⊥] = fun _ ↦ 1 := by
  rw [condVar_bot (X := Y₂ c j)
    ((measurable_const_add c).comp (measurable_pi_apply (Sum.inr j))).aemeasurable]
  funext
  unfold Y₂
  rw [variance_const_add (measurable_pi_apply _).aestronglyMeasurable,
    variance_eq_sub (memLp_eval₂ _)]
  simp only [Pi.pow_apply]
  have h1 := integral_noise_fun j (measurable_id.pow_const 2)
  have h2 := integral_noise_fun j measurable_id
  simp only [id] at h1 h2
  rw [h1, h2]
  norm_num

/-- The plate sum of plate `0` has conditional variance `2` given the effects, the sum of the
conditional variances of its two cells (`condVar_sum_count`). -/
example (c : ℝ) :
    Var[plateSum Prod.fst (Y₂ c) 0; P₂ | ⊥] =ᵐ[P₂] fun _ ↦ 2 := by
  filter_upwards [(isPlateEffectModel₂ c).condVar_sum_count (plateCells Prod.fst 0)] with ω h
  rw [show plateSum Prod.fst (Y₂ c) 0 = fun ω ↦ ∑ j ∈ plateCells Prod.fst 0, Y₂ c j ω from rfl, h]
  simp [condVar_Y₂, plateCells_zero]

/-! ### Negative binomial counts -/

/-- For `a ≥ 0` and `φ > 0`, the negative binomial law with mean `a` and size `1 / φ` has the
mean–variance relation `Var = a + φ a²`. -/
theorem variance_negBinomialMeasure {a φ : ℝ} (ha : 0 ≤ a) (hφ : 0 < φ) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (negBinomialMeasure φ⁻¹ a) ∧
      ∫ k, (k : ℝ) ∂negBinomialMeasure φ⁻¹ a = a ∧
      Var[fun k : ℕ ↦ (k : ℝ); negBinomialMeasure φ⁻¹ a] = a + φ * a ^ 2 := by
  have hθ : 0 < φ⁻¹ := inv_pos.2 hφ
  have := isProbabilityMeasure_negBinomialMeasure hθ ha
  obtain ⟨hint, hint2⟩ := integrable_and_integral_negBinomialMeasure_of_hasSum hθ ha
    (f := fun k : ℕ ↦ (k : ℝ) ^ 2) (fun k ↦ sq_nonneg _) (hasSum_sq_negBinomialReal hθ ha)
  have hL : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (negBinomialMeasure φ⁻¹ a) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hint
  refine ⟨hL, integral_negBinomialMeasure hθ ha, ?_⟩
  rw [variance_eq_sub hL, integral_negBinomialMeasure hθ ha]
  simp only [Pi.pow_apply]
  rw [hint2, div_inv_eq_mul]
  ring

/-- For `a ≥ 0` and `φ > 0`, a sum of `n` independent negative binomial counts of mean `a` and
size `1 / φ` has variance `n a + n φ a²`. -/
example {n : ℕ} {a φ : ℝ} (ha : 0 ≤ a) (hφ : 0 < φ) :
    Var[fun ω : Fin n → ℕ ↦ ∑ j, (ω j : ℝ); Measure.pi fun _ ↦ negBinomialMeasure φ⁻¹ a]
      = n * a + n * φ * a ^ 2 := by
  have hθ : 0 < φ⁻¹ := inv_pos.2 hφ
  have := isProbabilityMeasure_negBinomialMeasure hθ ha
  obtain ⟨hL, -, hV⟩ := variance_negBinomialMeasure ha hφ
  have hfun : (fun ω : Fin n → ℕ ↦ ∑ j, (ω j : ℝ))
      = ∑ j ∈ Finset.univ, (fun k : ℕ ↦ (k : ℝ)) ∘ Function.eval j := by
    funext ω; simp [Finset.sum_apply]
  have hind := iIndepFun_pi (μ := fun _ : Fin n ↦ negBinomialMeasure φ⁻¹ a)
    (X := fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ (measurable_of_countable _).aemeasurable
  rw [hfun, IndepFun.variance_sum (fun j _ ↦ hL.comp_measurePreserving
      (measurePreserving_eval _ j)) fun j _ j' _ hj ↦ hind.indepFun hj]
  have hj : ∀ j : Fin n, Var[(fun k : ℕ ↦ (k : ℝ)) ∘ Function.eval j;
      Measure.pi fun _ ↦ negBinomialMeasure φ⁻¹ a] = a + φ * a ^ 2 := fun j ↦ by
    rw [Function.comp_def,
      (measurePreserving_eval (fun _ : Fin n ↦ negBinomialMeasure φ⁻¹ a) j).variance_fun_comp
      (f := fun k : ℕ ↦ (k : ℝ)) (measurable_of_countable _).aemeasurable, hV]
  simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Expectations of logarithms are not ratios of means -/

theorem integral_prod_twoPoint (a b : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ x, g x ∂(twoPoint a b).prod (twoPoint a b)
      = (g (a, a) + g (a, b) + g (b, a) + g (b, b)) / 4 := by
  have hd : ∀ p : ℝ × ℝ, Integrable g (Measure.dirac p) := fun p ↦ integrable_dirac (by simp)
  simp only [twoPoint, Measure.prod_smul_left, Measure.prod_smul_right, Measure.add_prod,
    Measure.prod_add, Measure.dirac_prod_dirac]
  have hI : ∀ p q : ℝ × ℝ,
      Integrable g ((2⁻¹ : ENNReal) • (Measure.dirac p + Measure.dirac q)) := fun p q ↦
    ((hd p).add_measure (hd q)).smul_measure (by simp)
  rw [integral_smul_measure, integral_add_measure (hI _ _) (hI _ _), integral_smul_measure,
    integral_smul_measure, integral_add_measure (hd _) (hd _),
    integral_add_measure (hd _) (hd _), integral_dirac, integral_dirac, integral_dirac,
    integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- With independent counts `X₁`, `X₂` equal to `1` or `3` with probability `1/2` each, the pair
mean `(X₁ + X₂) / 2` and one count `X₁` have the same mean `2`, but different expected logarithms,
`(2 log 2 + log 3) / 4` and `log 3 / 2`. The fold changes of `log_ratio_integral_plateSum` are
logarithms of ratios of means, not differences of expected logarithms. -/
example :
    ∫ x, (x.1 + x.2) / 2 ∂(twoPoint 1 3).prod (twoPoint 1 3)
        = ∫ x, x.1 ∂(twoPoint 1 3).prod (twoPoint 1 3) ∧
      ∫ x, Real.log ((x.1 + x.2) / 2) ∂(twoPoint 1 3).prod (twoPoint 1 3)
        ≠ ∫ x, Real.log x.1 ∂(twoPoint 1 3).prod (twoPoint 1 3) := by
  rw [integral_prod_twoPoint, integral_prod_twoPoint, integral_prod_twoPoint,
    integral_prod_twoPoint]
  refine ⟨by norm_num, ?_⟩
  norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  intro h
  linarith

/-! ### Joint-model helper API -/

example
    {Ω I G K : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (J : G → Type*) (plate : ∀ g, J g → K)
    (effects : I → G → K → Ω → ℝ) (bias : ∀ g, J g → Ω → ℝ)
    (count : I → ∀ g, J g → Ω → ℝ) (mean : I → G → ℝ) (v : ℝ)
    (h : IsJointPlateEffectModel Q m hm J plate effects bias count mean v) :
    (∀ i g, IsPlateEffectModel m Q (plate g) (effects i g) (bias g)
      (count i g) (mean i g) v) ∧
    ∀ i g j, ∃ κ : Kernel (ℝ × ℝ) ℝ, ∀ᵐ ω ∂Q,
      condDistrib (count i g j)
        (fun ω => ((fun i g k => effects i g k ω), fun g j => bias g j ω)) Q
        ((fun i g k => effects i g k ω), fun g j => bias g j ω) =
        κ (effects i g (plate g j) ω, bias g j ω) :=
  ⟨h.moment_model, h.count_condLaw⟩

end DomainsTest.Biology.Omics.PlateEffects
