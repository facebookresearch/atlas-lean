/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularOptimalAuction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Clients, boundary cases, and negative controls for J Lemma 1

1. Two heterogeneous finite triangular buyers (`TRI(4, q = 1/2)`, `TRI(2, q = 1/2)`):
   - exact descending SPM revenue `5/2`,
   - `IsGreatest` over both `IsSupportAdmissible` and `IsBayesianAdmissible` mechanisms,
   - `sequentialPostedPriceBenchmark = ENNReal.ofReal (5/2)`,
   - negative control: ascending order (`Equiv.swap 0 1`) earns `2 < 5/2`.
2. Tied top values with a `q = 1` point mass (`TRI(4, q = 1/2)` and `Measure.dirac 4`):
   - both descending orders earn `4` and attain `IsGreatest`.
3. Mixed triangular + point-mass + zero-value (`v = ![4, 2, 0]`) and empty `Fin 0` boundaries.
4. Scope checks:
   - the index-order revenue formula needs no descending order: with the tops `![2, 4]` in index
     order it gives `2`;
   - `descendingOrder ![1, 2, 1]` keeps the tied buyers `0` and `2` in index order;
   - the top-payment identity with a buyer whose law is not triangular next to the top buyer;
   - one buyer valued `1` with probability `3/4` and `2` otherwise, a law that is not finite
     triangular: posting the top `2` earns `1/2`, posting `1` earns `1`, so the benchmark identity
     fails, and the law has no finite triangular parameters `(2, 1/4)`.
5. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularOptimalAuction

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private def θ4 : TriParam := ⟨4, 4, by norm_num, by norm_num⟩
private def θ2 : TriParam := ⟨2, 2, by norm_num, by norm_num⟩

private noncomputable def νHetero : Fin 2 → Measure ℝ := ![triLaw θ4, triLaw θ2]
private def vHetero : Fin 2 → ℝ := ![4, 2]
private noncomputable def qHetero : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem hHetero :
    ∀ i : Fin 2, IsFiniteTriangularLawWith (νHetero i) (vHetero i) (qHetero i) := by
  intro i
  fin_cases i
  · simpa [νHetero, vHetero, qHetero, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νHetero, vHetero, qHetero, θ2, show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ2

private theorem hdescHetero : Antitone (vHetero ∘ (1 : Equiv.Perm (Fin 2))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vHetero]
  norm_num

/-- Exact descending SPM revenue on `![TRI(4, 1/2), TRI(2, 1/2)]` is `5/2`. -/
theorem hetero_descending_revenue :
    sequentialPostedPriceRevenue νHetero 1 vHetero = 5 / 2 := by
  rw [sequentialPostedPriceRevenue_finiteTriangular_one νHetero hHetero, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
  norm_num [vHetero, qHetero]

/-- `5/2` is the exact `IsGreatest` over both `IsSupportAdmissible` and `IsBayesianAdmissible`
mechanisms, and equals `sequentialPostedPriceBenchmark`. -/
theorem hetero_optimal_and_benchmark :
    IsGreatest
      {R | ∃ S p x, IsSupportAdmissible νHetero S p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi νHetero) = R} (5 / 2) ∧
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible νHetero p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi νHetero) = R} (5 / 2) ∧
    sequentialPostedPriceBenchmark νHetero = ENNReal.ofReal (5 / 2) := by
  rw [← hetero_descending_revenue]
  exact ⟨isGreatest_finiteTriangular_supportOptimalRevenue νHetero hHetero hdescHetero,
    isGreatest_finiteTriangular_optimalRevenue νHetero hHetero hdescHetero,
    sequentialPostedPriceBenchmark_finiteTriangular νHetero hHetero hdescHetero⟩

/-- **Negative control:** offering the lower-top buyer first (`Equiv.swap 0 1`) earns `2 < 5/2`. -/
theorem hetero_ascending_lt :
    sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero = 2 ∧
      sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero <
        sequentialPostedPriceRevenue νHetero 1 vHetero := by
  have hasc : sequentialPostedPriceRevenue νHetero (Equiv.swap 0 1) vHetero = 2 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular νHetero hHetero (Equiv.swap 0 1),
      Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
    norm_num [vHetero, qHetero]
  refine ⟨hasc, ?_⟩
  rw [hasc, hetero_descending_revenue]
  norm_num

/-! ### Tied top values with a `q = 1` point mass (`v₀ = v₁ = 4`) -/

private noncomputable def νTie : Fin 2 → Measure ℝ := ![triLaw θ4, Measure.dirac 4]
private def vTie : Fin 2 → ℝ := ![4, 4]
private noncomputable def qTie : Fin 2 → ℝ := ![1 / 2, 1]

private theorem hTie :
    ∀ i : Fin 2, IsFiniteTriangularLawWith (νTie i) (vTie i) (qTie i) := by
  intro i
  fin_cases i
  · simpa [νTie, vTie, qTie, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νTie, vTie, qTie] using IsFiniteTriangularLawWith.dirac (show (0 : ℝ) ≤ 4 by norm_num)

private theorem hdescTie1 : Antitone (vTie ∘ (1 : Equiv.Perm (Fin 2))) := by
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [vTie]

private theorem hdescTieSwap : Antitone (vTie ∘ Equiv.swap (0 : Fin 2) 1) := by
  intro i j _; fin_cases i <;> fin_cases j <;> norm_num [vTie]

/-- Both descending orders across tied top values (`triLaw` and `Measure.dirac`) earn `4`
and attain the exact optimum. -/
theorem tie_orders_both_optimal :
    sequentialPostedPriceRevenue νTie 1 vTie = 4 ∧
      sequentialPostedPriceRevenue νTie (Equiv.swap 0 1) vTie = 4 ∧
      IsGreatest
        {R | ∃ S p x, IsSupportAdmissible νTie S p x ∧
          ∫ t, ∑ i, x t i ∂(Measure.pi νTie) = R} 4 := by
  have h1 : sequentialPostedPriceRevenue νTie 1 vTie = 4 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one νTie hTie, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
    norm_num [vTie, qTie]
  have h2 : sequentialPostedPriceRevenue νTie (Equiv.swap 0 1) vTie = 4 := by
    rw [← sequentialPostedPriceRevenue_descending_eq νTie (fun i => (hTie i).v_nonneg)
      hdescTie1 hdescTieSwap, h1]
  refine ⟨h1, h2, ?_⟩
  rw [← h1]
  exact isGreatest_finiteTriangular_supportOptimalRevenue νTie hTie hdescTie1

/-! ### Mixed triangular + point mass + `v = 0` and empty `Fin 0` boundaries -/

private noncomputable def νMix : Fin 3 → Measure ℝ :=
  ![triLaw θ4, Measure.dirac 2, Measure.dirac 0]
private def vMix : Fin 3 → ℝ := ![4, 2, 0]
private noncomputable def qMix : Fin 3 → ℝ := ![1 / 2, 1, 1]

private theorem hMix :
    ∀ i : Fin 3, IsFiniteTriangularLawWith (νMix i) (vMix i) (qMix i) := by
  intro i
  fin_cases i
  · simpa [νMix, vMix, qMix, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
      IsFiniteTriangularLawWith.tri θ4
  · simpa [νMix, vMix, qMix] using IsFiniteTriangularLawWith.dirac (show (0 : ℝ) ≤ 2 by norm_num)
  · simpa [νMix, vMix, qMix] using IsFiniteTriangularLawWith.dirac le_rfl

private theorem hdescMix : Antitone (vMix ∘ (1 : Equiv.Perm (Fin 3))) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vMix]
  norm_num

/-- On `![TRI(4, 1/2), dirac 2, dirac 0]`, optimal revenue is `3`. -/
theorem mix_zero_optimal :
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible νMix p x ∧ ∫ t, ∑ i, x t i ∂(Measure.pi νMix) = R} 3 := by
  have hrev : sequentialPostedPriceRevenue νMix 1 vMix = 3 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one νMix hMix, Fin.sum_univ_three]
    have hf0 : Finset.univ.filter (fun j : Fin 3 => j < 0) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 3 => j < 1) = {0} := by decide
    have hf2 : Finset.univ.filter (fun j : Fin 3 => j < 2) = {0, 1} := by decide
    rw [hf0, hf1, hf2, Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [vMix, qMix]
  rw [← hrev]
  exact isGreatest_finiteTriangular_optimalRevenue νMix hMix hdescMix

/-- Empty buyer set `Fin 0` has optimal revenue `0`. -/
example :
    IsGreatest
      {R | ∃ p x, IsBayesianAdmissible (Fin.elim0 : Fin 0 → Measure ℝ) p x ∧
        ∫ t, ∑ i, x t i ∂(Measure.pi (Fin.elim0 : Fin 0 → Measure ℝ)) = R} 0 := by
  have h0 : ∀ i : Fin 0, IsFiniteTriangularLawWith (Fin.elim0 i) (Fin.elim0 i) (Fin.elim0 i) :=
    fun i => i.elim0
  have hdesc : Antitone ((Fin.elim0 : Fin 0 → ℝ) ∘ (1 : Equiv.Perm (Fin 0))) :=
    fun i => i.elim0
  have hrev : sequentialPostedPriceRevenue (Fin.elim0 : Fin 0 → Measure ℝ) 1 Fin.elim0 = 0 := by
    rw [sequentialPostedPriceRevenue_finiteTriangular_one _ h0]
    simp
  rw [← hrev]
  exact isGreatest_finiteTriangular_optimalRevenue _ h0 hdesc

/-! ### Scope checks -/

private noncomputable def νUp : Fin 2 → Measure ℝ := ![triLaw θ2, triLaw θ4]
private def vUp : Fin 2 → ℝ := ![2, 4]

/-- Posting the tops in index order needs no descending order: with the tops `![2, 4]` the formula
gives `2`, the ascending revenue. -/
example : sequentialPostedPriceRevenue νUp 1 vUp = 2 := by
  have h : ∀ i : Fin 2, IsFiniteTriangularLawWith (νUp i) (vUp i) (qHetero i) := by
    intro i
    fin_cases i
    · simpa [νUp, vUp, qHetero, θ2, show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num] using
        IsFiniteTriangularLawWith.tri θ2
    · simpa [νUp, vUp, qHetero, θ4, show (4 : ℝ) / (4 + 4) = 1 / 2 by norm_num] using
        IsFiniteTriangularLawWith.tri θ4
  rw [sequentialPostedPriceRevenue_finiteTriangular_one νUp h, Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton]
  norm_num [vUp, qHetero]

/-- `descendingOrder` is the stable sort of `-v`: the tied buyers `0` and `2` of `![1, 2, 1]` keep
their index order. -/
example :
    (descendingOrder ![(1 : ℝ), 2, 1]).symm 0 < (descendingOrder ![(1 : ℝ), 2, 1]).symm 2 := by
  have hs := (Tuple.isStable_iff (fun i : Fin 3 => -(![(1 : ℝ), 2, 1] i))
    (descendingOrder ![(1 : ℝ), 2, 1])).1 (Tuple.isStable_sort _)
  have hle := (hs (i := 0) (j := 2) (by simp)).1 (by decide)
  refine lt_of_le_of_ne hle fun h => ?_
  exact absurd ((descendingOrder ![(1 : ℝ), 2, 1]).symm.injective h) (by decide)

/-- A buyer valued `1` with probability `3/4` and `2` otherwise. -/
private noncomputable def νTwo : Measure ℝ :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 1 + ENNReal.ofReal (1 / 4) • Measure.dirac 2

private theorem ofReal_three_quarters_add :
    ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem νTwo_eval {s : Set ℝ} (hs : MeasurableSet s) :
    νTwo s =
      ENNReal.ofReal (3 / 4) * s.indicator 1 1 + ENNReal.ofReal (1 / 4) * s.indicator 1 2 := by
  simp only [νTwo, add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

private instance : IsProbabilityMeasure νTwo := by
  constructor
  rw [νTwo_eval MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  exact ofReal_three_quarters_add

private theorem νTwo_Ici_one : νTwo (Ici 1) = 1 := by
  rw [νTwo_eval measurableSet_Ici, indicator_of_mem (by norm_num), indicator_of_mem (by norm_num)]
  simp only [Pi.one_apply, mul_one]
  exact ofReal_three_quarters_add

private theorem νTwo_Ici_two : νTwo (Ici 2) = ENNReal.ofReal (1 / 4) := by
  rw [νTwo_eval measurableSet_Ici, indicator_of_notMem (by norm_num),
    indicator_of_mem (by norm_num)]
  simp only [Pi.one_apply, mul_one, mul_zero, zero_add]

/-- The top-payment identity asks for a finite triangular law only at the differentiated buyer:
here buyer `0` is a point mass at `3` and buyer `1` has the two-point law. -/
example :
    (3 : ℝ) * 1 * MathlibExt.GameTheory.MechanismDesign.SingleParameter.interimAlloc
        (Measure.pi ![Measure.dirac (3 : ℝ), νTwo]) (fun _ _ => (1 : ℝ)) 0 3 =
      ∫ t, (if (3 : ℝ) ≤ t 0 then (3 : ℝ) else 0) * 1
        ∂(Measure.pi ![Measure.dirac (3 : ℝ), νTwo]) := by
  have : ∀ j : Fin 2, IsProbabilityMeasure (![Measure.dirac (3 : ℝ), νTwo] j) := by
    intro j; fin_cases j <;> simp <;> infer_instance
  exact top_mul_interimAlloc_eq_integral (ι := Fin 2) ![Measure.dirac (3 : ℝ), νTwo] (i := 0)
    (by simpa using IsFiniteTriangularLawWith.dirac (v := (3 : ℝ)) (by norm_num))
    measurable_const fun _ => ⟨zero_le_one, le_rfl⟩

private theorem revTwo (r : ℝ) :
    sequentialPostedPriceRevenue (fun _ : Fin 1 => νTwo) 1 (fun _ => r) =
      r * (νTwo (Ici r)).toReal := by
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_one,
    Finset.filter_eq_empty_iff.2 fun j _ => by simp [Subsingleton.elim j 0],
    Finset.prod_empty, mul_one, measureReal_def]

/-- Posting the top `2` earns `1/2`. -/
theorem revTwo_top :
    sequentialPostedPriceRevenue (fun _ : Fin 1 => νTwo) 1 (fun _ => 2) = 1 / 2 := by
  rw [revTwo, νTwo_Ici_two, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Posting `1` earns `1`. -/
theorem revTwo_one : sequentialPostedPriceRevenue (fun _ : Fin 1 => νTwo) 1 (fun _ => 1) = 1 := by
  rw [revTwo, νTwo_Ici_one]; simp

/-- So the benchmark exceeds the revenue of posting the top. -/
theorem revTwo_top_lt_benchmark :
    ENNReal.ofReal (sequentialPostedPriceRevenue (fun _ : Fin 1 => νTwo) 1 (fun _ => 2)) <
      sequentialPostedPriceBenchmark (fun _ : Fin 1 => νTwo) := by
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (((1 : Equiv.Perm (Fin 1)), fun _ => (1 : ℝ)))
    ⟨mem_univ _, fun _ => zero_le_one⟩ le_rfl)
  rw [revTwo_top, revTwo_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  norm_num

/-- The two-point law has no finite triangular parameters with top `2` and top mass `1/4`:
otherwise the benchmark identity would equate the two sides above. -/
example : ¬ IsFiniteTriangularLawWith νTwo 2 (1 / 4) := fun h =>
  (revTwo_top_lt_benchmark).ne (sequentialPostedPriceBenchmark_finiteTriangular
    (fun _ : Fin 1 => νTwo) (v := fun _ => 2) (q := fun _ => 1 / 4) (fun _ => h)
    (σ := 1) fun _ _ _ => le_rfl).symm

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_descendingSPM_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_descendingSPM_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_sum_payment_le_descendingSPM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_descendingSPM

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_finiteTriangular_supportOptimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_finiteTriangular_supportOptimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_finiteTriangular_optimalRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_finiteTriangular_optimalRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceBenchmark_finiteTriangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceBenchmark_finiteTriangular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.sequentialPostedPriceRevenue_descending_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sequentialPostedPriceRevenue_descending_eq

end MathlibExtTest.GameTheory.MechanismDesign.TriangularOptimalAuction
