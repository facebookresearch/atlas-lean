/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Positivity

/-!
# A finite Poisson configuration conditional on counts in disjoint windows

Under evidence of positive probability, the points in each observed cell form an unordered
sample of the given size, the cells whose counts were not observed retain their original
Poisson laws, and all the cells are independent. The conditioning operator returns the zero
measure on impossible evidence, not an arbitrarily chosen probability measure.
-/

noncomputable section

namespace MathlibExt.Probability.PoissonPointProcess

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Nat

variable {E : Type*} [MeasurableSpace E]

/-- **Unordered fixed-size sample from a finite intensity.** Normalize the intensity and push the
product law of $n$ samples forward to their counting measure. Equal locations retain their
multiplicity. At zero intensity the empty sample still exists; a positive-size sample has
zero measure, matching the convention for conditioning on impossible evidence.

Source: L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and
point patterns*, [§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23),
for positive finite intensities. The zero-intensity conventions are included here. -/
@[expose] public def fixedSample (μ : Measure E) (n : ℕ) : Measure (Measure E) :=
  (Measure.pi fun _ : Fin n ↦ cond μ univ).map countingMeasure

private abbrev shell (n : ℕ) := {η : Measure E | η univ = n}
private lemma shell_meas (n : ℕ) : MeasurableSet (shell (E := E) n) :=
  (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _)
private abbrev tupleLaw (μ : Measure E) (n : ℕ) :=
  (Measure.pi fun _ : Fin n ↦ μ).map countingMeasure
private abbrev factor (μ : Measure E) (n : ℕ) :=
  ENNReal.ofReal (Real.exp (-μ.real univ) / n.factorial)
private abbrev weight (μ : Measure E) (n : ℕ) := factor μ n * μ univ ^ n

private lemma pi_scale {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (A B : ι → Measure X) [∀ i, IsFiniteMeasure (A i)] [∀ i, IsFiniteMeasure (B i)]
    (r : ι → ℝ≥0∞) (eq : ∀ i, A i = r i • B i) :
    Measure.pi A = (∏ i, r i) • Measure.pi B := by
  apply Measure.pi_eq; intro s _
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _; rw [eq i, smul_apply, smul_eq_mul]

private lemma factor_pos (μ : Measure E) (n : ℕ) : 0 < factor μ n :=
  ENNReal.ofReal_pos.mpr (by positivity)

private lemma slice (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    (poissonPointProcess μ).restrict (shell n) = factor μ n • tupleLaw μ n := by
  have eval {j : ℕ} (x : Fin j → E) : countingMeasure x univ = j := by
    simp [countingMeasure, sum_apply]
  ext1 s hs
  rw [Measure.restrict_apply hs, poissonPointProcess, Measure.sum_apply _ (hs.inter (shell_meas n)),
    tsum_eq_single n]
  · simp only [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_countingMeasure _) (hs.inter (shell_meas n)),
      Measure.map_apply (measurable_countingMeasure _) hs]
    congr 2; ext x; simp [shell, eval]
  · intro j ne
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_countingMeasure _) (hs.inter (shell_meas n))]
    have e : (countingMeasure : (Fin j → E) → Measure E) ⁻¹' (s ∩ shell n) = ∅ := by
      ext x; simp [shell, eval, ne]
    rw [e, measure_empty, mul_zero]

private lemma shell_mass (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    poissonPointProcess μ (shell n) = weight μ n := by
  have h := congrArg (fun m : Measure (Measure E) ↦ m univ) (slice μ n)
  simpa [Measure.restrict_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_countingMeasure _), Measure.pi_univ] using h

private lemma sample_scale (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    fixedSample μ n = (μ univ)⁻¹ ^ n • tupleLaw μ n := by
  have h := pi_scale (fun _ : Fin n ↦ cond μ univ) (fun _ ↦ μ) (fun _ ↦ (μ univ)⁻¹)
    (fun _ ↦ by simp [ProbabilityTheory.cond])
  rw [fixedSample, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Measure.map_smul _ (measurable_countingMeasure n).aemeasurable]

/-- **Poisson law given its total count.** The probability that the count is $n$ is
$e^{-m}m^n/n!$ with $m=\mu(E)$. On that event the conditional law of the entire counting
measure is the law of $n$ independent samples from the normalized intensity, with ordering
forgotten. At zero intensity, conditioning on a positive count gives the zero measure.

Source: Leskelä, [§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23).
The conditional identity is extracted from the mixed-binomial formula. -/
public theorem total_count_bridge (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    poissonPointProcess μ {η | η univ = n} =
      ENNReal.ofReal (Real.exp (-μ.real univ) / n.factorial) * μ univ ^ n ∧
      cond (poissonPointProcess μ) {η | η univ = n} = fixedSample μ n := by
  refine ⟨shell_mass μ n, ?_⟩
  change (poissonPointProcess μ (shell n))⁻¹ • (poissonPointProcess μ).restrict (shell n) = _
  rw [shell_mass, slice, sample_scale, smul_smul]; congr 1
  rw [show weight μ n = factor μ n * μ univ ^ n from rfl,
    ENNReal.mul_inv (Or.inl (factor_pos μ n).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel (factor_pos μ n).ne' ENNReal.ofReal_ne_top, one_mul, ENNReal.inv_pow]

private lemma sample_mass (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    fixedSample μ n univ = if n = 0 ∨ μ univ ≠ 0 then 1 else 0 := by
  rw [fixedSample, Measure.map_apply (measurable_countingMeasure _) MeasurableSet.univ,
    preimage_univ, Measure.pi_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; by_cases hz : μ univ = 0
  · cases n <;> simp [ProbabilityTheory.cond, hz]
  · let := cond_isProbabilityMeasure hz; simp [hz]

private instance finite_sample (μ : Measure E) (n : ℕ) : IsFiniteMeasure (fixedSample μ n) :=
  inferInstanceAs (IsFiniteMeasure ((Measure.pi fun _ : Fin n ↦ cond μ univ).map countingMeasure))

private lemma cond_map_pre {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X)
    {F : X → Y} (hf : Measurable F) {s : Set Y} (hs : MeasurableSet s) :
    (cond P (F ⁻¹' s)).map F = cond (P.map F) s := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.restrict_map hf hs, Measure.map_apply hf hs]

private lemma cond_rect {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (P : ι → Measure X) [∀ i, IsFiniteMeasure (P i)] (s : ι → Set X) :
    cond (Measure.pi P) (univ.pi s) = Measure.pi fun i ↦ cond (P i) (s i) := by
  symm; have h := pi_scale (fun i ↦ cond (P i) (s i)) (fun i ↦ (P i).restrict (s i))
    (fun i ↦ (P i (s i))⁻¹) (fun _ ↦ rfl)
  rw [h, ProbabilityTheory.cond, Measure.restrict_pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib]
  intro i _ j _ _; exact Or.inr (measure_ne_top _ _)

/-- **Windows with a separate exterior cell.** A label `some i` is the given window $A_i$;
`none` is the part of the space outside every observed window.

Source: notation here for the disjoint restrictions in the mixed-binomial construction,
Leskelä, [§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
@[expose] public def windowCell {ι : Type*} (A : ι → Set E) : Option ι → Set E
  | none => (⋃ i, A i)ᶜ
  | some i => A i

/-- **Conditional law of one cell.** In a window with prescribed count $k_i$, take the
counting measure of a fixed-size iid sample from the restricted, normalized intensity.
In the unobserved exterior use the original Poisson process restricted to that region.

Source: derived from the finite mixed-binomial law in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23) and disjoint restriction. -/
@[expose] public def bridgeComponent {ι : Type*} (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (k : ι → ℕ) : Option ι → Measure (Measure E)
  | none => poissonPointProcess (μ.restrict (windowCell A none))
  | some i => fixedSample (μ.restrict (A i)) (k i)

public instance instIsFiniteMeasureBridgeComponent {ι : Type*} (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (k : ι → ℕ) (j : Option ι) : IsFiniteMeasure (bridgeComponent μ A k j) := by
  cases j with
  | none => exact inferInstanceAs (IsFiniteMeasure (poissonPointProcess (μ.restrict _)))
  | some i => exact finite_sample _ _

private lemma cell_meas {ι : Type*} [Countable ι] {A : ι → Set E} (hm : ∀ i, MeasurableSet (A i)) :
    ∀ j, MeasurableSet (windowCell A j)
  | none => (MeasurableSet.iUnion hm).compl
  | some i => hm i

omit [MeasurableSpace E] in
private lemma cell_disj {ι : Type*} {A : ι → Set E} (hd : Pairwise (Disjoint on A)) :
    Pairwise (Disjoint on windowCell A) := by
  intro i j ne; cases i with
  | none => cases j with
    | none => exact (ne rfl).elim
    | some j => exact Set.disjoint_left.mpr fun x hx hj ↦ hx (mem_iUnion.mpr ⟨j, hj⟩)
  | some i => cases j with
    | none => exact Set.disjoint_left.mpr fun x hi hx ↦ hx (mem_iUnion.mpr ⟨i, hi⟩)
    | some j => exact hd (fun e ↦ ne (congrArg some e))

private abbrev observe {ι : Type*} (A : ι → Set E) (η : Measure E) (j : Option ι) :=
  η.restrict (windowCell A j)
private lemma obs_meas {ι : Type*} [Countable ι] {A : ι → Set E} (hm : ∀ i, MeasurableSet (A i)) :
    Measurable (observe A) := by
  apply Measurable.of_eval; intro j; apply Measure.measurable_measure.2; intro s hs
  simp only [observe, Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter (cell_meas hm j))
private abbrev tests {ι : Type*} (k : ι → ℕ) : Option ι → Set (Measure E)
  | none => univ
  | some i => shell (k i)
private lemma test_meas {ι : Type*} (k : ι → ℕ) : ∀ j, MeasurableSet (tests (E := E) k j)
  | none => MeasurableSet.univ
  | some i => shell_meas (k i)
private lemma obs_event {ι : Type*} (A : ι → Set E) (k : ι → ℕ) :
    observe A ⁻¹' univ.pi (tests k) = {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} := by
  ext η; simp only [mem_preimage, mem_univ_pi, Set.mem_ofPred_eq]; constructor
  · intro h i; simpa [observe, tests, shell, windowCell] using h (some i)
  · intro h j; cases j with
    | none => exact mem_univ _
    | some i => simpa [observe, tests, shell, windowCell] using h i

/-- **Probability and feasibility of window-count evidence.** The probability of any
vector of counts in finitely many disjoint measurable windows is the product of their
individual Poisson masses. Evidence is possible exactly when each positive count belongs
to a window of positive intensity. No condition is imposed on the exterior.

Source: finite-window consequence of Poisson independence and the mass formula in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem window_evidence {ι : Type*} [Fintype ι] (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) :
    poissonPointProcess μ {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} =
      ∏ i, ENNReal.ofReal (Real.exp (-μ.real (A i)) / (k i).factorial) * μ (A i) ^ k i ∧
      (poissonPointProcess μ {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} ≠ 0 ↔
        ∀ i, k i = 0 ∨ μ (A i) ≠ 0) := by
  classical
  have H := congrArg (fun P : Measure (Option ι → Measure E) ↦ P (univ.pi (tests k)))
    (map_restrict_pi μ (windowCell A) (cell_meas hm) (cell_disj hd))
  change ((poissonPointProcess μ).map (observe A)) _ = _ at H
  rw [Measure.map_apply (obs_meas hm) (MeasurableSet.univ_pi (test_meas k)), obs_event,
    Measure.pi_pi, Fintype.prod_option] at H
  simp only [tests, windowCell, measure_univ, one_mul, shell_mass, weight, factor,
    measureReal_restrict_apply_univ, Measure.restrict_apply_univ] at H
  refine ⟨H, ?_⟩; rw [H, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_ne_zero_iff]
  apply forall_congr'; intro i
  have pos : 0 < ENNReal.ofReal (Real.exp (-μ.real (A i)) / (k i).factorial) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  by_cases h : k i = 0 <;> by_cases z : μ (A i) = 0 <;> simp [h, z, pos.ne', Real.exp_pos]

/-- **Poisson window-count bridge, including the exterior.** Take a finite family of pairwise
disjoint measurable windows and a finite intensity. Given the window counts, the restricted
configurations have the product of the cell laws, not just independent count totals. The exterior
retains its original Poisson law on possible evidence. If a positive count is imposed in a
zero-intensity window both sides are the zero measure.

Source: derived here from the count-mixture identity in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23), by conditioning the
disjoint-restriction product law on a rectangle. -/
public theorem window_count_bridge {ι : Type*} [Fintype ι] (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) :
    (cond (poissonPointProcess μ) {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)}).map
        (fun η j ↦ η.restrict (windowCell A j)) =
      Measure.pi (bridgeComponent μ A k) := by
  rw [← obs_event, cond_map_pre _ (obs_meas hm) (MeasurableSet.univ_pi (test_meas k)),
    map_restrict_pi μ (windowCell A) (cell_meas hm) (cell_disj hd), cond_rect]
  congr 1; funext j; cases j with
  | none => exact cond_univ _
  | some i => exact (total_count_bridge _ _).2

/-- **Reconstruction of the entire conditioned point pattern.** For a finite family of pairwise
disjoint measurable windows and a finite intensity, add the independent cell configurations,
including the exterior. The resulting random counting measure has exactly the conditional Poisson
law given the window counts, with no loss of multiplicities.

Source: finite-partition consequence of the mixed-binomial representation in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem superpose_bridge {ι : Type*} [Fintype ι] (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) (k : ι → ℕ) :
    (Measure.pi (bridgeComponent μ A k)).map (fun y ↦ ∑ j, y j) =
      cond (poissonPointProcess μ) {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} := by
  have rebuild (η : Measure E) : ∑ j, observe A η j = η := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (cell_disj hd) (cell_meas hm)]
    have cover : (⋃ j, windowCell A j) = univ := by
      apply Set.eq_univ_of_forall; intro x; by_cases mem : x ∈ ⋃ i, A i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem; exact Set.mem_iUnion.mpr ⟨some i, hi⟩
      · exact Set.mem_iUnion.mpr ⟨none, mem⟩
    rw [cover, Measure.restrict_univ]
  have ms : Measurable fun y : Option ι → Measure E ↦ ∑ j, y j :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [← window_count_bridge μ A hm hd k, Measure.map_map ms (obs_meas hm)]
  convert Measure.map_id (μ := cond (poissonPointProcess μ)
    {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)}) using 2
  funext η; exact rebuild η

private lemma zero_sample (μ : Measure E) : fixedSample μ 0 = Measure.dirac 0 := by
  have e : (countingMeasure : (Fin 0 → E) → Measure E) = fun _ ↦ 0 := by
    funext w; simp [countingMeasure]
  rw [fixedSample, e, Measure.map_const]; simp

private lemma normalized_mean (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) (hμ : μ univ ≠ 0)
    {B : Set E} (hB : MeasurableSet B) :
    ∫⁻ η, η B ∂fixedSample μ n = n * (cond μ univ) B := by
  let P := cond μ univ
  let : IsProbabilityMeasure P := cond_isProbabilityMeasure hμ
  rw [fixedSample, lintegral_map (Measure.measurable_coe hB) (measurable_countingMeasure n)]
  simp_rw [countingMeasure_apply _ hB]
  rw [lintegral_finsetSum (f := fun i (x : Fin n → E) ↦ B.indicator (1 : E → ℝ≥0∞) (x i))
    Finset.univ
    (fun i _ ↦ (measurable_one.indicator hB).comp (measurable_pi_apply i))]
  have h (i : Fin n) : (∫⁻ x, B.indicator 1 (x i) ∂Measure.pi (fun _ : Fin n ↦ P)) = P B := by
    rw [lintegral_pi_eval P i (measurable_one.indicator hB), measure_univ, one_pow, one_mul]
    simp [lintegral_indicator hB, Pi.one_def]
  change ∑ i, (∫⁻ x, B.indicator 1 (x i) ∂Measure.pi (fun _ : Fin n ↦ P)) = _
  simp_rw [h]; simp [P]

private lemma sample_ident {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ ≠ 0) (hn : ν univ ≠ 0) {n : ℕ} (pos : 0 < n) :
    fixedSample μ n = fixedSample ν n ↔ cond μ univ = cond ν univ := by
  constructor
  · intro eq; ext1 B hB
    have h := congrArg (fun m : Measure (Measure E) ↦ ∫⁻ η, η B ∂m) eq
    rw [normalized_mean μ n hm hB, normalized_mean ν n hn hB] at h
    have nz : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
    simpa only [ENNReal.inv_mul_cancel_left nz (ENNReal.natCast_ne_top _)] using
      congrArg ((n : ℝ≥0∞)⁻¹ * ·) h
  · intro e; unfold fixedSample; rw [e]

/-- **A single positive total count identifies the intensity shape.** The whole-pattern
bridges at any fixed $n>0$ are equal exactly when the two nonzero intensities are proportional.
The factor is the ratio of total masses. Coincidences or atoms do not erase this information:
the expected count on each measurable set is $n$ times its normalized intensity.

Source: consequence of the iid sampling law in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem total_bridge_identifies (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ ≠ 0) (hn : ν univ ≠ 0) {n : ℕ} (pos : 0 < n) :
    cond (poissonPointProcess μ) {η | η univ = n} = cond (poissonPointProcess ν) {η | η univ = n} ↔
      ν = (ν univ / μ univ) • μ := by
  rw [(total_count_bridge μ n).2, (total_count_bridge ν n).2, sample_ident hm hn pos]
  simp only [ProbabilityTheory.cond, Measure.restrict_univ]; constructor
  · intro eq; have H := congrArg (ν univ • ·) eq
    change ν univ • ((μ univ)⁻¹ • μ) = ν univ • ((ν univ)⁻¹ • ν) at H
    simpa [smul_smul, ENNReal.mul_inv_cancel hn (measure_ne_top _ _), div_eq_mul_inv] using H.symm
  · intro eq
    refine Eq.trans ?_ (congrArg ((ν univ)⁻¹ • ·) eq.symm)
    rw [smul_smul, div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hn (measure_ne_top _ _), one_mul]

private lemma poisson_inj {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (eq : poissonPointProcess μ = poissonPointProcess ν) : μ = ν := by
  ext1 B hB
  have mean (m : Measure E) [IsFiniteMeasure m] : (∫⁻ η, η B ∂poissonPointProcess m) = m B := by
    simpa [lintegral_indicator hB, Pi.one_def] using lintegral_lintegral m
      (measurable_one.indicator hB : Measurable (B.indicator (fun _ ↦ (1 : ℝ≥0∞))))
  rw [← mean μ, eq, mean]

/-- **When a window bridge factor is a probability measure.** The exterior factor always has
mass one. An observed cell has mass one exactly when its prescribed count is zero or its
intensity is positive. This is a property of that cell, even if another count is impossible.

Source: derived from the finite iid product in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem bridgeComponent_isProbabilityMeasure_iff {ι : Type*} (μ : Measure E)
    [IsFiniteMeasure μ] (A : ι → Set E) (k : ι → ℕ) (j : Option ι) :
    IsProbabilityMeasure (bridgeComponent μ A k j) ↔ ∀ i, j = some i → k i = 0 ∨ μ (A i) ≠ 0 := by
  cases j with
  | none => simp [bridgeComponent, isProbabilityMeasure_iff]
  | some i =>
    rw [isProbabilityMeasure_iff]; change fixedSample _ _ univ = 1 ↔ _
    rw [sample_mass]; by_cases h : k i = 0 ∨ μ (A i) ≠ 0 <;> simp_all

/-- **Exactly what the window counts leave identifiable.** For a finite family of pairwise
disjoint measurable windows, two finite intensities and evidence possible under both, the two
entire conditional configurations have the same law precisely when the exterior intensities agree
and the normalized location laws agree in every positive-count window. A zero-count window imposes
no equality constraint on its intensities.

Source: derived here by projecting the window product law and using the first count moment;
the fixed-size sampling input is in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem window_bridge_identifies {ι : Type*} [Finite ι] (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) (k : ι → ℕ)
    (left : ∀ i, k i = 0 ∨ μ (A i) ≠ 0) (right : ∀ i, k i = 0 ∨ ν (A i) ≠ 0) :
    cond (poissonPointProcess μ) {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} =
        cond (poissonPointProcess ν) {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} ↔
      μ.restrict (windowCell A none) = ν.restrict (windowCell A none) ∧
        ∀ i, 0 < k i → cond (μ.restrict (A i)) univ = cond (ν.restrict (A i)) univ := by
  classical
  let _ := Fintype.ofFinite ι
  let : ∀ j, IsProbabilityMeasure (bridgeComponent μ A k j) := fun j =>
    (bridgeComponent_isProbabilityMeasure_iff μ A k j).2 fun i _ => left i
  let : ∀ j, IsProbabilityMeasure (bridgeComponent ν A k j) := fun j =>
    (bridgeComponent_isProbabilityMeasure_iff ν A k j).2 fun i _ => right i
  constructor
  · intro eq
    have obsEq := congrArg (fun Q : Measure (Measure E) ↦ Q.map (observe A)) eq
    have joint := (window_count_bridge μ A hm hd k).symm.trans
      (obsEq.trans (window_count_bridge ν A hm hd k))
    have part j : bridgeComponent μ A k j = bridgeComponent ν A k j := by
      have H := congrArg (fun Q : Measure (Option ι → Measure E) ↦ Q.map (eval j)) joint
      simpa [Measure.pi_map_eval] using H
    refine ⟨poisson_inj (part none), fun i pos ↦ ?_⟩
    exact (sample_ident (by simpa using (left i).resolve_left pos.ne')
      (by simpa using (right i).resolve_left pos.ne') pos).mp (part (some i))
  · rintro ⟨ext, inside⟩
    have eq : bridgeComponent μ A k = bridgeComponent ν A k := by
      funext j; cases j with
      | none =>
        change poissonPointProcess _ = poissonPointProcess _; unfold poissonPointProcess; rw [ext]
      | some i =>
        change fixedSample _ (k i) = fixedSample _ (k i)
        rcases Nat.eq_zero_or_pos (k i) with z | pos
        · rw [z, zero_sample, zero_sample]
        · unfold fixedSample; rw [inside i pos]
    rw [← superpose_bridge μ A hm hd k, ← superpose_bridge ν A hm hd k, eq]

private lemma fixed_void (μ : Measure E) (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    fixedSample μ n {η | η B = 0} = (cond μ univ Bᶜ) ^ n := by
  classical
  have meas : MeasurableSet {η : Measure E | η B = 0} :=
    (Measure.measurable_coe hB) (measurableSet_singleton _)
  rw [fixedSample, Measure.map_apply (measurable_countingMeasure n) meas]
  have e : (countingMeasure : (Fin n → E) → Measure E) ⁻¹' {η | η B = 0} =
      univ.pi (fun _ ↦ Bᶜ) := by
    ext x; simp [countingMeasure_apply x hB, Set.indicator_apply]
  rw [e, Measure.pi_pi]; simp

private lemma outside_void (μ : Measure E) [IsFiniteMeasure μ] {B : Set E} (hB : MeasurableSet B) :
    poissonPointProcess μ {η | η B = 0} = ENNReal.ofReal (Real.exp (-μ.real B)) := by
  let A (_ : Unit) := B
  let k (_ : Unit) := 0
  have H := (window_evidence μ A (fun _ ↦ hB) (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim) k).1
  simpa [A, k] using H

/-- **Void probability after observing window counts.** For a finite family of pairwise disjoint
measurable windows, a finite intensity and a measurable query set $B$, each of the $k_i$ points in
window $i$ must avoid $B$, whereas the exterior contributes its ordinary Poisson void factor. The
formula includes impossible evidence and empty windows, with $0^0=1$.

Source: derived from the finite mixed-binomial law in Leskelä,
[§7.3, (7.4), p. 23](https://arxiv.org/pdf/2404.00294v2#page=23) and disjoint restriction. -/
public theorem bridge_void {ι : Type*} [Fintype ι] (μ : Measure E) [IsFiniteMeasure μ]
    (A : ι → Set E) (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (k : ι → ℕ) {B : Set E} (hB : MeasurableSet B) :
    cond (poissonPointProcess μ) {η : Measure E | ∀ i, η (A i) = (k i : ℝ≥0∞)} {η | η B = 0} =
      ENNReal.ofReal (Real.exp (-(μ.restrict (windowCell A none)).real B)) *
        ∏ i, (cond (μ.restrict (A i)) univ Bᶜ) ^ (k i) := by
  let sumAll (y : Option ι → Measure E) := ∑ j, y j
  have hsum : Measurable sumAll := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have pre : sumAll ⁻¹' {η : Measure E | η B = 0} =
      univ.pi (fun _ ↦ {η : Measure E | η B = 0}) := by
    ext y; simp [sumAll, sum_apply, Option.forall]
  have meas : MeasurableSet {η : Measure E | η B = 0} :=
    (Measure.measurable_coe hB) (measurableSet_singleton _)
  rw [← superpose_bridge μ A hm hd k]
  change ((Measure.pi (bridgeComponent μ A k)).map sumAll) _ = _
  rw [Measure.map_apply hsum meas, pre, Measure.pi_pi, Fintype.prod_option]
  simp only [bridgeComponent, outside_void _ hB, fixed_void _ _ hB]

end MathlibExt.Probability.PoissonPointProcess
