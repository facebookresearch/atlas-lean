/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiasedVoterStackedLattice

/-! Tests for the biased voter model on stacked lattices.

* lattice: the unit steps, neighbourhoods and neighbour counts of `ℤ² × ℤ_w` for
  `w ∈ {0, 1, 2, 3, 4, 7}`, with the vertical steps collapsing to one step for `w = 2` and to none
  for `w = 1`, and `p_w` as the fraction of same-layer neighbours for `w = 2`;
* configurations: division rates, replacements, type-1 births and flips at the single mutant
  `{0}`, and a function of the type at the origin, which depends on `{0}` but not on `∅`;
* generator: at the single mutant the origin flips at rate `1` and its neighbour `(1, 0, 0)` at
  rate `(1 + β) / 6` for `w = 3`; the generator of the type at the origin is `-1` there, over `{0}`
  and over `{0, (1, 0, 0)}`; the dual generator gives the same `-1` and vanishes at `univ`;
* finite clones: boundary pairs and outer boundaries of one site and of two adjacent sites, and
  the total rates `1 + β` and `1` of the single mutant;
* speed formula: its value `√(π / e)` at `w = 1`, `β = e⁻¹`, its Lean value `0` at `β = 1`, the
  constants `a_1 = √π` and `a_3 = (2 / 3) √(3 π)`, `h(e⁻¹) = e` and the thickness factor
  `(2 / 3) √3` for `w = 3`;
* shapes: the closed unit disc has the lattice symmetries and a point does not; the path of
  sites over `t • B`, `B = [-1, 1]²`, has the eventual sandwich around `B` with tolerance `1 / 2`,
  while the path over `(2 t) • B` has none, its site `(⌊2 t⌋, 0, 0)` lying outside
  `((3 / 2) t) • B`; four lattice points are not convex and so are no asymptotic shape;
* processes: the constant paths `∅` and `univ` are biased voter processes started from `∅` and
  `univ` (non-vacuity of `IsBiasedVoterProcess`), while the constant path `{0}` is none, since the
  type at the origin would have the deterministic compensated value `1 + t`. -/

@[expose] public section

open MeasureTheory Filter Domains.Biology.CancerGenomics.BiasedVoterStackedLattice
open scoped NNReal Real Pointwise

namespace DomainsTest.Biology.CancerGenomics.BiasedVoterStackedLattice

/-! ### Steps, neighbourhoods and `p_w` -/

example : ((1, 2, 0) : Site 3) + (0, 0, 2) = (1, 2, 2) := by decide
example : ((0, 0, 1) : Site 3) ∈ unitSteps 3 := by decide
example : ((1, 1, 0) : Site 3) ∉ unitSteps 3 := by decide
example : (horizontalSteps 5).card = 4 := by decide
example : ((0, 0, 1) : Site 5) ∉ horizontalSteps 5 := by decide
example : verticalSteps 1 = ∅ := by decide
example : verticalSteps 2 = {(0, 0, 1)} := by decide
example : verticalSteps 3 = {(0, 0, 1), (0, 0, 2)} := by decide
example : (0 : Site 3) ∉ verticalSteps 3 := by decide
example : neighbors 1 (0 : Site 1) = {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} := by decide
example : ((0, 0, 2) : Site 3) ∈ neighbors 3 0 := by decide
example : ((0, 0, 2) : Site 4) ∉ neighbors 4 0 := by decide
example : ((5, 5, 1) : Site 3) ∉ neighbors 3 (5, 5, 1) := by decide
example : degree 1 = 4 := by decide
example : degree 2 = 5 := by decide
example : degree 3 = 6 := by decide
example : degree 7 = 6 := by decide
example : degree 0 = 6 := by simp [degree_eq]
example : degree 2 ≠ 6 := by decide
example : ((neighbors 2 (0 : Site 2)).filter (fun y ↦ y.2.2 = 0)).card = 4 := by decide
example : sameLayerProb 1 = 1 := by norm_num [sameLayerProb]
example : sameLayerProb 2 = 4 / 5 := by norm_num [sameLayerProb]
example : sameLayerProb 7 = 2 / 3 := by norm_num [sameLayerProb]
example : sameLayerProb 2 ≠ 2 / 3 := by norm_num [sameLayerProb]
example : horizontalPart ((2, -3, 1) : Site 3) = (2, -3) := by simp [horizontalPart]

/-! ### Configurations -/

open Classical in
/-- The type at the origin: `1` if `0 ∈ η` and `0` otherwise. -/
noncomputable def originType (w : ℕ) (η : Set (Site w)) : ℝ := if (0 : Site w) ∈ η then 1 else 0

theorem originType_singleton (w : ℕ) : originType w {0} = 1 := by simp [originType]

theorem originType_empty (w : ℕ) : originType w ∅ = 0 := by simp [originType]

theorem dependsOnSites_originType (w : ℕ) : DependsOnSites {0} (originType w) := by
  classical
  intro ξ η h
  have h0 : (0 : Site w) ∈ ξ ↔ (0 : Site w) ∈ η := by simpa using Set.ext_iff.1 h 0
  simp only [originType, h0]

example (w : ℕ) : ¬ DependsOnSites ∅ (originType w) := by
  intro h
  have := h ∅ {0} (by simp)
  simp [originType] at this

example (β : ℝ) : divisionRate β ({0} : Set (Site 3)) 0 = 1 + β := by simp [divisionRate]
example (β : ℝ) : divisionRate β ({0} : Set (Site 3)) (1, 0, 0) = 1 := by simp [divisionRate]
example : replaceSite ({0} : Set (Site 3)) 0 (1, 0, 0) = {(1, 0, 0), 0} := by
  simp [replaceSite]
example : replaceSite ({0} : Set (Site 3)) (1, 0, 0) 0 = ∅ := by simp [replaceSite]
example : birthSite ({0} : Set (Site 3)) 0 (1, 0, 0) = {(1, 0, 0), 0} := by simp [birthSite]
example : birthSite ({0} : Set (Site 3)) (1, 0, 0) 0 = {0} := by simp [birthSite]
example : flipSite ({0} : Set (Site 3)) 0 = ∅ := by simp [flipSite]
example : flipSite (∅ : Set (Site 3)) 0 = {0} := by simp [flipSite]

/-! ### Flip rates and generators -/

theorem flipRate_singleton_self (w : ℕ) (β : ℝ) : flipRate w β ({0} : Set (Site w)) 0 = 1 := by
  classical
  have hc : ∀ y ∈ neighbors w 0, y ∉ ({0} : Set (Site w)) := fun y hy h0 ↦
    self_notMem_neighbors (0 : Site w) (by rwa [Set.mem_singleton_iff.1 h0] at hy)
  have hd : (degree w : ℝ) ≠ 0 := by exact_mod_cast (degree_pos w).ne'
  have hcard : ((neighbors w 0).filter (· ∉ ({0} : Set (Site w)))).card = degree w := by
    rw [Finset.filter_true_of_mem hc, card_neighbors]
  simp only [flipRate, Set.mem_singleton (0 : Site w), ↓reduceIte]
  convert div_self hd using 3
  convert hcard

example (β : ℝ) : flipRate 3 β ({0} : Set (Site 3)) (1, 0, 0) = (1 + β) / 6 := by
  have hc : ((neighbors 3 ((1, 0, 0) : Site 3)).filter (· = (0 : Site 3))).card = 1 := by decide
  have hx : ((1, 0, 0) : Site 3) ∉ ({0} : Set (Site 3)) := by simp
  have hd : degree 3 = 6 := by decide
  simp only [flipRate, hx, ↓reduceIte, Set.mem_singleton_iff, hc, hd]
  norm_num

example (w : ℕ) (β : ℝ) (x : Site w) : flipRate w β ∅ x = 0 := by simp [flipRate]

theorem generator_originType (w : ℕ) (β : ℝ) :
    generator w β {0} (originType w) ({0} : Set (Site w)) = -1 := by
  rw [generator_eq_sum_flipRate, Finset.sum_singleton, flipRate_singleton_self]
  simp [flipSite, originType_singleton, originType_empty]

example (w : ℕ) (β : ℝ) :
    generator w β {0, (1, 0, 0)} (originType w) ({0} : Set (Site w)) = -1 := by
  rw [generator_eq_of_subset β (dependsOnSites_originType w) (by simp), generator_originType]

example (w : ℕ) (β : ℝ) : generator w β {0} (originType w) (∅ : Set (Site w)) = 0 :=
  generator_empty β _ _

example : dualityFn ({0} : Set (Site 3)) {0, (1, 0, 0)} = 1 := by simp [dualityFn]
example : dualityFn ({0} : Set (Site 3)) {(1, 0, 0)} = 0 := by simp [dualityFn]

example (w : ℕ) (β : ℝ) : dualGenerator w β (dualityFn ({0} : Set (Site w))) {0} = -1 := by
  classical
  rw [← generator_dualityFn]
  have h : (fun η ↦ dualityFn η ({0} : Finset (Site w))) = originType w := by
    funext η
    simp [dualityFn, originType]
  rw [h, generator_originType]

example (w : ℕ) (β : ℝ) : dualGenerator w β (dualityFn (Set.univ : Set (Site w))) {0} = 0 := by
  simp [dualGenerator, dualityFn]

/-! ### Finite clones -/

example : boundaryPairs ({0} : Finset (Site 3)) = 6 := by decide
example : boundaryPairs ({0, (1, 0, 0)} : Finset (Site 3)) = 10 := by decide
example : boundaryPairs ({0, (1, 0, 0)} : Finset (Site 3)) ≠ 12 := by decide
example : boundaryPairs (∅ : Finset (Site 3)) = 0 := by decide
example : outerBoundary ({0} : Finset (Site 3)) = neighbors 3 0 := by decide
example : (0 : Site 3) ∉ outerBoundary ({0} : Finset (Site 3)) := by decide
example : (outerBoundary ({0, (1, 0, 0)} : Finset (Site 3))).card = 10 := by decide

example (β : ℝ) :
    ∑ x ∈ outerBoundary ({0} : Finset (Site 3)), flipRate 3 β ↑({0} : Finset (Site 3)) x =
      1 + β := by
  have hb : boundaryPairs ({0} : Finset (Site 3)) = 6 := by decide
  have hd : degree 3 = 6 := by decide
  rw [sum_flipRate_outerBoundary, hb, hd]
  norm_num

example (β : ℝ) :
    ∑ x ∈ ({0} : Finset (Site 3)), flipRate 3 β ↑({0} : Finset (Site 3)) x = 1 := by
  have hb : boundaryPairs ({0} : Finset (Site 3)) = 6 := by decide
  have hd : degree 3 = 6 := by decide
  rw [sum_flipRate_self, hb, hd]
  norm_num

/-! ### The speed formula -/

example : speedAsymptote 1 (Real.exp (-1)) = √(π * Real.exp (-1)) := by
  simp [speedAsymptote, sameLayerProb]

example (w : ℕ) : speedAsymptote w 1 = 0 := by simp [speedAsymptote]

example : speedConstant 1 = √π := by simp [speedConstant, sameLayerProb]

example : speedConstant 3 = 2 / 3 * √(π * 3) := by norm_num [speedConstant, sameLayerProb]

example : selectionScale (Real.exp (-1)) = Real.exp 1 := by
  simp [selectionScale, Real.exp_neg]

example : selectionScale 1 = 0 := by simp [selectionScale]

example {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    speedAsymptote 3 β / speedAsymptote 1 β = 2 / 3 * √3 := by
  rw [speedAsymptote_div_speedAsymptote_one 3 hβ0 hβ1]
  norm_num [sameLayerProb]

/-! ### Shapes -/

example : IsLatticeSymmetric {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  intro a b (h : a ^ 2 + b ^ 2 ≤ 1)
  exact ⟨(by nlinarith : (-a) ^ 2 + b ^ 2 ≤ 1), (by nlinarith : a ^ 2 + (-b) ^ 2 ≤ 1),
    (by nlinarith : (-b) ^ 2 + a ^ 2 ≤ 1)⟩

example : ¬ IsLatticeSymmetric {((1 : ℝ), (0 : ℝ))} := by
  intro h
  have := (h 1 0 rfl).1
  norm_num at this

/-- The closed square `[-1, 1]²`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

theorem mem_smul_unitSquare {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    p ∈ r • unitSquare ↔ |p.1| ≤ r ∧ |p.2| ≤ r := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', unitSquare, Set.mem_prod, Set.mem_Icc,
    Set.mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, abs_le, abs_le,
    le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr, le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr, mul_neg,
    mul_one]

example : HasShapeSandwich (w := 3) (fun t ↦ {z | horizontalPart z ∈ (t : ℝ) • unitSquare})
    unitSquare (1 / 2) := by
  unfold HasShapeSandwich
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_smul_unitSquare (by linarith)] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · change horizontalPart z ∈ (t : ℝ) • unitSquare at hz
    rw [mem_smul_unitSquare (by linarith)] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

example : ¬ HasShapeSandwich (w := 3)
    (fun t ↦ {z | horizontalPart z ∈ (2 * (t : ℝ)) • unitSquare}) unitSquare (1 / 2) := by
  intro h
  unfold HasShapeSandwich at h
  obtain ⟨t, ⟨-, hout⟩, ht⟩ := (h.and (eventually_ge_atTop (2 : ℝ≥0))).exists
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hfl : 2 * (t : ℝ) - 1 < ⌊2 * (t : ℝ)⌋ := Int.sub_one_lt_floor _
  have hle : (⌊2 * (t : ℝ)⌋ : ℝ) ≤ 2 * t := Int.floor_le _
  have hz : ((⌊2 * (t : ℝ)⌋, 0, 0) : Site 3) ∈
      {z : Site 3 | horizontalPart z ∈ (2 * (t : ℝ)) • unitSquare} := by
    change horizontalPart _ ∈ (2 * (t : ℝ)) • unitSquare
    rw [mem_smul_unitSquare (by linarith)]
    simp only [horizontalPart, Int.cast_zero, abs_zero]
    exact ⟨abs_le.2 ⟨by linarith, hle⟩, by linarith⟩
  have := (mem_smul_unitSquare (by linarith) _).1 (hout _ hz)
  simp only [horizontalPart] at this
  linarith [le_abs_self (⌊2 * (t : ℝ)⌋ : ℝ), this.1]

example (w : ℕ) (β : ℝ) :
    ¬ IsAsymptoticShape w β {((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1), (0, -1)} := by
  intro h
  have hmid := h.1 (by simp : ((1 : ℝ), (0 : ℝ)) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} :
    Set (ℝ × ℝ))) (by simp : ((-1 : ℝ), (0 : ℝ)) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} :
    Set (ℝ × ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num at hmid

example (w : ℕ) (β : ℝ) : ¬ IsAsymptoticShape w β {((1 : ℝ), (0 : ℝ))} := by
  intro h
  have := (h.2.1 1 0 rfl).1
  norm_num at this

/-! ### Processes -/

/-- The path that stays empty is a biased voter process started from `∅`. -/
theorem isBiasedVoterProcess_empty (w : ℕ) (β : ℝ) :
    IsBiasedVoterProcess w β (Measure.dirac ()) ⊥ (fun _ _ ↦ (∅ : Set (Site w))) ∅ where
  isProbabilityMeasure := inferInstance
  initial _ := rfl
  adapted _ _ := by simp
  rightConst _ _ _ := Eventually.of_forall fun _ ↦ Iff.rfl
  leftConst _ x _ _ := ⟨x ∈ (∅ : Set (Site w)), Eventually.of_forall fun _ ↦ Iff.rfl⟩
  martingale F f _ := by
    simp only [generator_empty, intervalIntegral.integral_zero, sub_zero]
    exact martingale_const _ _ _

/-- The path that stays full is a biased voter process started from `univ`. -/
theorem isBiasedVoterProcess_univ (w : ℕ) (β : ℝ) :
    IsBiasedVoterProcess w β (Measure.dirac ()) ⊥ (fun _ _ ↦ (Set.univ : Set (Site w)))
      Set.univ where
  isProbabilityMeasure := inferInstance
  initial _ := rfl
  adapted _ _ := by simp
  rightConst _ _ _ := Eventually.of_forall fun _ ↦ Iff.rfl
  leftConst _ x _ _ := ⟨x ∈ (Set.univ : Set (Site w)), Eventually.of_forall fun _ ↦ Iff.rfl⟩
  martingale F f _ := by
    simp only [generator_univ, intervalIntegral.integral_zero, sub_zero]
    exact martingale_const _ _ _

/-- The path that stays at the single mutant `{0}` is no biased voter process. -/
theorem not_isBiasedVoterProcess_const (w : ℕ) (β : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    ¬ IsBiasedVoterProcess w β P ℱ (fun _ _ ↦ ({0} : Set (Site w))) {0} := by
  intro h
  have := h.isProbabilityMeasure
  have hm := (h.martingale {0} (originType w) (dependsOnSites_originType w)).condExp_ae_eq
    (zero_le_one : (0 : ℝ≥0) ≤ 1)
  simp only [generator_originType, intervalIntegral.integral_const, smul_eq_mul, NNReal.coe_one,
    NNReal.coe_zero, sub_zero, originType_singleton, condExp_const (ℱ.le 0)] at hm
  have h2 : ∀ᵐ _ ∂P, (2 : ℝ) = 1 := by
    filter_upwards [hm] with ω hω
    norm_num at hω
  obtain ⟨_, hω⟩ := h2.exists
  norm_num at hω

end DomainsTest.Biology.CancerGenomics.BiasedVoterStackedLattice
