/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.ConstraintSampling
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Tests for constraint sampling

* At most `d` support constraints: the form with unique minimizers of the programs with one
  constraint removed; and on the line (`d = 1`), with `X = [0, 3]`, the objective `x` and the
  constraints `x ≥ 0`, `x ≥ 1`, `x ≥ 2`, the minimizer is `2` and only removing `x ≥ 2` allows a
  better point (`1`): exactly `1 = d` support constraint.
* The bound `d / (N + 1)` is attained: on the line, with `X = [0, 1]`, the objective `x`, the
  constraints `x ≥ δ` for `δ` uniform on `[0, 1]` and `N = 1`, the minimizer is `δ₁` and violates a
  new constraint with probability `1 - δ₁`, whose expectation is `1 / 2 = d / (N + 1)`.
* Approximate linear programming: with `K` features `Φ`, a law `ψ` on state-action pairs and the
  constraints `(Φ r)(s) ≥ R(s, a) + γ ∑_y P(s, a, y) (Φ r)(y)` for `N` sampled pairs, if the sampled
  programs have unique minimizers, the programs with `N + 1` constraints attain their minimum and
  the violation event is measurable, the minimizer violates in expectation at most a fraction `K /
  (N + 1)` of the constraints under `ψ`.
-/

open MeasureTheory Module Finset
open MathlibExt.Analysis.Convex.ConstraintSampling

namespace MathlibExtTest.Analysis.Convex.ConstraintSampling

/-! ### At most `d` support constraints -/

-- The form with minimizers: if removing the constraint `i` leaves the unique minimizer `y i`, then
-- `y i ≠ x` for at most `d` indices.
example {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    {X : Set E} (hX : Convex ℝ X) {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i)) {ℓ : E → ℝ}
    (hℓ : ∀ t, Convex ℝ {x | ℓ x < t}) {x : E} (hx : x ∈ X ∩ ⋂ i, C i)
    (hxmin : ∀ z ∈ X ∩ ⋂ i, C i, ℓ x ≤ ℓ z) {y : ι → E}
    (hy : ∀ i, y i ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j)
    (hyuniq : ∀ i, ∀ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, z ≠ y i → ℓ (y i) < ℓ z) :
    {i | y i ≠ x}.ncard ≤ finrank ℝ E := by
  have hsub : {i | y i ≠ x} ⊆ {i | ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x} :=
    fun i hi => by
      refine ⟨y i, hy i, hyuniq i x ⟨hx.1, ?_⟩ (Ne.symm hi)⟩
      simp only [Set.mem_iInter]
      exact fun j _ => Set.mem_iInter.1 hx.2 j
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (ncard_support_le_finrank hX hC hℓ hx hxmin)

-- The constraint sets `x ≥ 0`, `x ≥ 1` and `x ≥ 2`.
private def threeC (i : Fin 3) : Set ℝ := {x | (i : ℝ) ≤ x}

-- On `[0, 3]` with the objective `x` and the minimizer `2`, only the constraint `x ≥ 2` is a
-- support constraint: without it the point `1` is better, while without `x ≥ 0` or `x ≥ 1` every
-- feasible point is at least `2`.
example : {i : Fin 3 | ∃ z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ i), threeC j, z < 2}.ncard ≤
      finrank ℝ ℝ ∧
    {i : Fin 3 | ∃ z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ i), threeC j, z < 2}.ncard = 1 := by
  have hmem : ∀ (i : Fin 3) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ i), threeC j ↔
      0 ≤ z ∧ z ≤ 3 ∧ ∀ j, j ≠ i → (j : ℝ) ≤ z := fun i z => by
    simp [threeC, and_assoc]
  refine ⟨ncard_support_le_finrank (convex_Icc (0 : ℝ) 3) (C := threeC) (fun i => convex_Ici _)
    (ℓ := id) (fun t => convex_Iio t) (x := 2) ?_ ?_, ?_⟩
  · refine ⟨by norm_num, Set.mem_iInter.2 fun i => ?_⟩
    fin_cases i <;> norm_num [threeC]
  · intro z hz
    simp only [Set.mem_inter_iff, Set.mem_iInter, threeC] at hz
    simpa using hz.2 2
  · -- without `x ≥ 0` or `x ≥ 1` the constraint `x ≥ 2` remains; without `x ≥ 2`, `1` is feasible
    have hno : ∀ i : Fin 3, i ≠ 2 →
        ¬ ∃ z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ i), threeC j, z < 2 := by
      rintro i hi ⟨z, hz, hlt⟩
      have := ((hmem i z).1 hz).2.2 2 (Ne.symm hi)
      norm_num at this
      linarith
    have hyes : ∃ z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ (2 : Fin 3)), threeC j, z < 2 := by
      refine ⟨1, (hmem 2 1).2 ⟨by norm_num, by norm_num, fun j hj => ?_⟩, by norm_num⟩
      revert hj
      fin_cases j <;> norm_num
    have : {i : Fin 3 | ∃ z ∈ Set.Icc (0 : ℝ) 3 ∩ ⋂ j, ⋂ (_ : j ≠ i), threeC j, z < 2} = {2} := by
      ext i
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · by_contra h
        exact hno i h hi
      · rw [Set.mem_singleton_iff.1 hi]
        exact hyes
    rw [this, Set.ncard_singleton]

/-! ### The bound is attained -/

open scoped unitInterval

-- One constraint `x ≥ δ₁`, `δ₁` uniform on `[0, 1]`, and `X = [0, 1]`: the minimizer `δ₁`
-- violates a new constraint with probability `1 - δ₁`, of expectation `1 / 2`, and the bound of
-- the theorem is `d / (N + 1) = 1 / 2` too.
example :
    ∫ T : Fin 1 → I, (volume : Measure I).real {δ | ((T 0 : ℝ)) ∉ {x : ℝ | (δ : ℝ) ≤ x}}
        ∂Measure.pi (fun _ => volume) = 1 / 2 ∧
      ∫ T : Fin 1 → I, (volume : Measure I).real {δ | ((T 0 : ℝ)) ∉ {x : ℝ | (δ : ℝ) ≤ x}}
        ∂Measure.pi (fun _ => volume) ≤ 1 / 2 := by
  -- the violation probability of `t` is `1 - t`
  have hV : ∀ t : I, (volume : Measure I).real {δ | ((t : ℝ)) ∉ {x : ℝ | (δ : ℝ) ≤ x}} =
      1 - t := fun t => by
    have : {δ : I | ((t : ℝ)) ∉ {x : ℝ | (δ : ℝ) ≤ x}} = Set.Ioi t := by
      ext δ
      simp
    rw [this, measureReal_def, unitInterval.volume_Ioi, ENNReal.toReal_ofReal]
    linarith [t.2.2]
  -- its expectation is `1 / 2`
  have hE : ∫ T : Fin 1 → I, (volume : Measure I).real {δ | ((T 0 : ℝ)) ∉ {x : ℝ | (δ : ℝ) ≤ x}}
      ∂Measure.pi (fun _ => volume) = 1 / 2 := by
    simp only [hV]
    have h1 := (measurePreserving_funUnique (volume : Measure I) (Fin 1)).integral_comp'
      (fun t : I => (1 : ℝ) - t)
    have h2 := unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe (fun t : ℝ => 1 - t)
    rw [show (∫ T : Fin 1 → I, (1 : ℝ) - (T 0 : ℝ) ∂Measure.pi fun _ => volume) =
      ∫ t : I, 1 - (t : ℝ) from h1, h2, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_id]
    norm_num
  -- the hypotheses of the theorem
  have hthm := integral_measureReal_violation_le (E := ℝ) (μ := (volume : Measure I))
    (convex_Icc (0 : ℝ) 1) (C := fun δ : I => {x : ℝ | (δ : ℝ) ≤ x}) (fun δ => convex_Ici _)
    (ℓ := id) (fun t => convex_Iio t) (N := 1) (fun T => (T 0 : ℝ))
    (fun T => by
      refine ⟨⟨⟨(T 0).2.1, (T 0).2.2⟩, Set.mem_iInter.2 fun i => ?_⟩, fun z hz hne => ?_⟩
      · rw [Subsingleton.elim i 0]; simp
      · have := Set.mem_iInter.1 hz.2 0
        exact lt_of_le_of_ne this (Ne.symm hne))
    (fun S => by
      refine ⟨max (S 0 : ℝ) (S 1), ⟨⟨le_max_of_le_left (S 0).2.1, max_le (S 0).2.2 (S 1).2.2⟩,
        Set.mem_iInter.2 fun i => ?_⟩, fun w hw => ?_⟩
      · fin_cases i <;> simp
      · exact max_le (Set.mem_iInter.1 hw.2 0) (Set.mem_iInter.1 hw.2 1))
    ((measurableSet_le (by fun_prop) (by fun_prop)).compl)
  refine ⟨hE, hthm.1.trans (le_of_eq ?_)⟩
  rw [finrank_self]
  norm_num

/-! ### Approximate linear programming -/

-- The Bellman constraint of a state-action pair is a half-space.
private theorem convex_bellman {S A : Type*} [Fintype S] {K : ℕ} (Φ : S → Fin K → ℝ)
    (R : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ) (p : S × A) :
    Convex ℝ {r : Fin K → ℝ | R p.1 p.2 + γ * ∑ y, P p.1 p.2 y * (Φ y ⬝ᵥ r) ≤ Φ p.1 ⬝ᵥ r} := by
  have hlin : IsLinearMap ℝ fun r : Fin K → ℝ =>
      γ * ∑ y, P p.1 p.2 y * (Φ y ⬝ᵥ r) - Φ p.1 ⬝ᵥ r := by
    constructor
    · intro r r'
      simp only [dotProduct_add, mul_add, sum_add_distrib]
      ring
    · intro c r
      simp only [dotProduct_smul, smul_eq_mul]
      rw [mul_sub]
      congr 1
      rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
  have h := convex_halfSpace_le hlin (-R p.1 p.2)
  have e : {r : Fin K → ℝ | R p.1 p.2 + γ * ∑ y, P p.1 p.2 y * (Φ y ⬝ᵥ r) ≤ Φ p.1 ⬝ᵥ r} =
      {r | γ * ∑ y, P p.1 p.2 y * (Φ y ⬝ᵥ r) - Φ p.1 ⬝ᵥ r ≤ -R p.1 p.2} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [e]
  exact h

-- Approximate linear programming with `K` features: if the programs with `N` sampled Bellman
-- constraints have unique minimizers, the programs with `N + 1` of them attain their minimum and
-- the violation event is measurable, then the minimizer of the program with `N` constraints
-- violates in expectation at most a fraction `K / (N + 1)` of the Bellman constraints under the
-- sampling law `ψ`.
example {S A : Type*} [Fintype S] [MeasurableSpace (S × A)] {ψ : Measure (S × A)}
    [IsProbabilityMeasure ψ] {K : ℕ} (Φ : S → Fin K → ℝ) (R : S → A → ℝ) (P : S → A → S → ℝ)
    (γ : ℝ) (c : Fin K → ℝ) {X : Set (Fin K → ℝ)} (hX : Convex ℝ X) {N : ℕ}
    (r : (Fin N → S × A) → Fin K → ℝ)
    (hr : ∀ T, r T ∈ X ∩ ⋂ i, {r : Fin K → ℝ | R (T i).1 (T i).2 +
        γ * ∑ y, P (T i).1 (T i).2 y * (Φ y ⬝ᵥ r) ≤ Φ (T i).1 ⬝ᵥ r} ∧
      ∀ z ∈ X ∩ ⋂ i, {r : Fin K → ℝ | R (T i).1 (T i).2 +
        γ * ∑ y, P (T i).1 (T i).2 y * (Φ y ⬝ᵥ r) ≤ Φ (T i).1 ⬝ᵥ r}, z ≠ r T →
        c ⬝ᵥ r T < c ⬝ᵥ z)
    (hex : ∀ T : Fin (N + 1) → S × A, ∃ z ∈ X ∩ ⋂ i, {r : Fin K → ℝ | R (T i).1 (T i).2 +
        γ * ∑ y, P (T i).1 (T i).2 y * (Φ y ⬝ᵥ r) ≤ Φ (T i).1 ⬝ᵥ r},
      ∀ w ∈ X ∩ ⋂ i, {r : Fin K → ℝ | R (T i).1 (T i).2 +
        γ * ∑ y, P (T i).1 (T i).2 y * (Φ y ⬝ᵥ r) ≤ Φ (T i).1 ⬝ᵥ r}, c ⬝ᵥ z ≤ c ⬝ᵥ w)
    (hmeas : MeasurableSet {q : (Fin N → S × A) × (S × A) | r q.1 ∉
      {r : Fin K → ℝ | R q.2.1 q.2.2 + γ * ∑ y, P q.2.1 q.2.2 y * (Φ y ⬝ᵥ r) ≤
        Φ q.2.1 ⬝ᵥ r}}) :
    ∫ T, ψ.real {p | r T ∉ {r : Fin K → ℝ | R p.1 p.2 + γ * ∑ y, P p.1 p.2 y * (Φ y ⬝ᵥ r) ≤
        Φ p.1 ⬝ᵥ r}} ∂Measure.pi (fun _ => ψ) ≤ (K : ℝ) / (N + 1) := by
  have h := (integral_measureReal_violation_le (E := Fin K → ℝ) (μ := ψ) hX
    (convex_bellman Φ R P γ)
    (ℓ := fun r => c ⬝ᵥ r)
    (fun t => convex_halfSpace_lt ⟨fun r r' => dotProduct_add c r r',
      fun a r => dotProduct_smul a c r⟩ t) r hr hex hmeas).1
  rwa [finrank_fin_fun] at h

end MathlibExtTest.Analysis.Convex.ConstraintSampling
