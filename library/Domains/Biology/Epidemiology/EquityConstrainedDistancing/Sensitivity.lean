/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.IntegralSwap

/-!
# Sensitivity of the infection pressure to a small deviating group

A group of mass `ε` of type-`j` agents switches from the type's mixed strategy `μ j / n j` to a
mixed strategy `ν`, so that the actions of type `j` become `μ j + ε (ν - μ j / n j)`
(`Model.deviate`). This file shows that the infection pressure `F` has a right derivative in `ε`
at `0`, given by integrating one continuous function `φ`, which does not depend on `ν`, against
`ν - μ j / n j` (`hasDerivWithinAt_infectionPressure_deviate`).

## Implementation notes

The deviation changes the reduced system of `Domains.Biology.Epidemiology.
EquityConstrainedDistancing.Dynamics` through its coefficient `κ j` and its initial point, both
affinely in `ε`. Adding `ε` as a constant coordinate gives an autonomous field on
`(Fin 3 → ℝ) × ℝ`, to which the smooth dependence on initial data of
`MathlibExt.Analysis.ODE.SmoothDependence` applies; the field is clamped to a box to have
solutions from every initial point, and a priori bounds keep the relevant solutions inside the box.
The derivative of the infection pressure is then read off the variational equation through an
adjoint solution, and Fubini's theorem writes it as the integral of `φ`.

## References

* I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity
  Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146,
  Appendix B (Lemmas 5 and 6).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.EquityConstrainedDistancing

namespace Model

variable (M : Model)

/-- **Deviation of a small group in the two-type distancing game.** A group of mass `ε` of
type-`j` agents switches from the type's mixed strategy `μ j / n j` to the mixed strategy `ν`:
the actions of type `j` become `(1 - ε / n j) μ j + ε ν = μ j + ε (ν - μ j / n j)`, with
coefficients `ENNReal.ofReal (1 - ε / n j)` and `ENNReal.ofReal ε` (so the formula is the
deviation for `0 ≤ ε ≤ n j`), and the other type is unchanged.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Section 4. -/
noncomputable def deviate (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ) (ε : ℝ) :
    Fin 2 → Measure ℝ :=
  Function.update μ j (ENNReal.ofReal (1 - ε / M.n j) • μ j + ENNReal.ofReal ε • ν)

section Deviate

variable {M} {μ : Fin 2 → Measure ℝ} {j : Fin 2} {ν : Measure ℝ}

@[simp] theorem deviate_self (ε : ℝ) :
    M.deviate μ j ν ε j = ENNReal.ofReal (1 - ε / M.n j) • μ j + ENNReal.ofReal ε • ν := by
  simp [deviate]

theorem deviate_of_ne {k : Fin 2} (hk : k ≠ j) (ε : ℝ) : M.deviate μ j ν ε k = μ k := by
  simp [deviate, hk]

@[simp] theorem deviate_zero : M.deviate μ j ν 0 = μ := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · exact deviate_of_ne hk 0

theorem isActionDistribution_deviate (hμ : M.IsActionDistribution μ) [IsProbabilityMeasure ν]
    (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j)) :
    M.IsActionDistribution (M.deviate μ j ν ε) := by
  intro k
  by_cases hk : k = j
  · subst hk
    have hn := M.n_pos k
    have h1 : 0 ≤ 1 - ε / M.n k := sub_nonneg.2 ((div_le_one hn).2 hε.2)
    constructor
    · simp only [deviate_self, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, (hμ k).1, measure_univ, mul_one]
      rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add (mul_nonneg h1 hn.le) hε.1]
      congr 1
      field_simp
      ring
    · simp only [deviate_self, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, (hμ k).2, hν, mul_zero, add_zero]
  · rw [deviate_of_ne hk]
    exact hμ k

theorem integral_deviate_self {f : ℝ → ℝ}
    (hf : Integrable f (μ j)) (hfν : Integrable f ν) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j)) :
    ∫ u, f u ∂M.deviate μ j ν ε j = (1 - ε / M.n j) * ∫ u, f u ∂μ j + ε * ∫ u, f u ∂ν := by
  have hn := M.n_pos j
  have h1 : 0 ≤ 1 - ε / M.n j := sub_nonneg.2 ((div_le_one hn).2 hε.2)
  rw [deviate_self, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hfν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal hε.1, smul_eq_mul, smul_eq_mul]

end Deviate

/-! ### The reduced system with the deviation as a coordinate -/

section Augmented

-- The reduced field with coefficients `κ k + e δκ k`, together with the constant parameter
-- `e`, on `(Fin 3 → ℝ) × ℝ`.
private noncomputable def augField (κ δκ : Fin 2 → ℝ → ℝ) (w : (Fin 3 → ℝ) × ℝ) :
    (Fin 3 → ℝ) × ℝ :=
  (M.reducedField (fun k x => κ k x + w.2 * δκ k x) w.1, 0)

private theorem contDiff_augField {κ δκ : Fin 2 → ℝ → ℝ} (hκ : ∀ k, ContDiff ℝ 1 (κ k))
    (hδκ : ∀ k, ContDiff ℝ 1 (δκ k)) : ContDiff ℝ 1 (M.augField κ δκ) := by
  refine ContDiff.prodMk ?_ contDiff_const
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [reducedField_zero]
    fun_prop
  · simp only [reducedField_succ]
    have := hκ k
    have := hδκ k
    fun_prop

-- The upper corner `(zBound + 1, sBound + 1, sBound + 1)` of the clamping box.
private noncomputable def boxHi (i : Fin 3) : ℝ :=
  (Fin.cons (M.zBound + 1) (fun _ => M.sBound + 1) : Fin 3 → ℝ) i

-- The field `augField` evaluated at the point clamped to
-- `[-1, boxHi] × [-a, a]`.
private noncomputable def augClamped (κ δκ : Fin 2 → ℝ → ℝ) (a : ℝ) (w : (Fin 3 → ℝ) × ℝ) :
    (Fin 3 → ℝ) × ℝ :=
  M.augField κ δκ (fun i => max (-1) (min (M.boxHi i) (w.1 i)), max (-a) (min a w.2))

private theorem boxHi_pos (i : Fin 3) : 0 < M.boxHi i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [boxHi, Fin.cons_zero, Model.zBound]
    linarith [mul_nonneg M.T_nonneg M.sBound_nonneg]
  · simp only [boxHi, Fin.cons_succ]; linarith [M.sBound_nonneg]

private theorem augClamped_eq {κ δκ : Fin 2 → ℝ → ℝ} {a : ℝ} {w : (Fin 3 → ℝ) × ℝ}
    (hw : ∀ i, -1 ≤ w.1 i ∧ w.1 i ≤ M.boxHi i) (ha : |w.2| ≤ a) :
    M.augClamped κ δκ a w = M.augField κ δκ w := by
  have h1 : (fun i => max (-1) (min (M.boxHi i) (w.1 i))) = w.1 := by
    funext i
    rw [min_eq_right (hw i).2, max_eq_right (hw i).1]
  have h2 : max (-a) (min a w.2) = w.2 := by
    rw [abs_le] at ha
    rw [min_eq_right ha.2, max_eq_right ha.1]
  simp only [augClamped, h1, h2]

private theorem lipschitzWith_augClamped {κ δκ : Fin 2 → ℝ → ℝ} (hκ : ∀ k, ContDiff ℝ 1 (κ k))
    (hδκ : ∀ k, ContDiff ℝ 1 (δκ k)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K, LipschitzWith K (M.augClamped κ δκ a) := by
  set lo : Fin 3 → ℝ := fun _ => -1
  set B : Set ((Fin 3 → ℝ) × ℝ) := Icc lo M.boxHi ×ˢ Icc (-a) a
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
    (M.contDiff_augField hκ hδκ).locallyLipschitz.locallyLipschitzOn
  set p : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ := fun w =>
    (fun i => max (-1) (min (M.boxHi i) (w.1 i)), max (-a) (min a w.2))
  have hpB : ∀ w, p w ∈ B := by
    intro w
    refine ⟨⟨fun i => le_max_left _ _, fun i => max_le (by linarith [M.boxHi_pos i])
      (min_le_left _ _)⟩, le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hplip : LipschitzWith 1 p := by
    have h1 : LipschitzWith 1 fun w : (Fin 3 → ℝ) × ℝ =>
        fun i => max (-1) (min (M.boxHi i) (w.1 i)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro i
      calc dist (max (-1) (min (M.boxHi i) (x.1 i))) (max (-1) (min (M.boxHi i) (y.1 i)))
          ≤ dist (x.1 i) (y.1 i) := by
            simpa using ((LipschitzWith.id.const_min (M.boxHi i)).const_max (-1)).dist_le_mul
              (x.1 i) (y.1 i)
        _ ≤ dist x.1 y.1 := dist_le_pi_dist x.1 y.1 i
        _ ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : LipschitzWith 1 fun w : (Fin 3 → ℝ) × ℝ => max (-a) (min a w.2) := by
      simpa [Function.comp_def] using
        ((LipschitzWith.id.const_min a).const_max (-a)).comp LipschitzWith.prod_snd
    simpa using h1.prodMk h2
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  calc dist (M.augClamped κ δκ a x) (M.augClamped κ δκ a y)
      = dist (M.augField κ δκ (p x)) (M.augField κ δκ (p y)) := rfl
    _ ≤ K * dist (p x) (p y) := hK.dist_le_mul _ (hpB x) _ (hpB y)
    _ ≤ K * dist x y := by
        gcongr
        simpa using hplip.dist_le_mul x y


variable {κ δκ : Fin 2 → ℝ → ℝ} {a : ℝ}

-- The flow of the clamped field, from every initial point, jointly continuous.
private theorem exists_augFlow (hκ : ∀ k, ContDiff ℝ 1 (κ k)) (hδκ : ∀ k, ContDiff ℝ 1 (δκ k))
    (ha : 0 ≤ a) :
    ∃ θ : ℝ → (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ, (∀ w, θ 0 w = w) ∧
      (∀ w t, HasDerivAt (fun t => θ t w) (M.augClamped κ δκ a (θ t w)) t) ∧
      Continuous fun q : ℝ × ((Fin 3 → ℝ) × ℝ) => θ q.1 q.2 := by
  obtain ⟨K, hK⟩ := M.lipschitzWith_augClamped hκ hδκ ha
  have h := fun w =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => M.augClamped κ δκ a) 0 w K (hK.continuous.comp continuous_snd)
      fun _ => hK).exists
  choose γ hγ using h
  refine ⟨fun t w => γ w t, fun w => (hγ w).1, fun w t => (hγ w).2 t, ?_⟩
  have := ODE.continuousOn_solutions_of_locallyLipschitzOn (U := univ) (U₀ := univ) (J := univ)
    (V := M.augClamped κ δκ a) (θ := fun q => γ q.2 q.1) (t₀ := 0) isOpen_univ isOpen_univ
    ordConnected_univ hK.locallyLipschitz.locallyLipschitzOn (mapsTo_univ _ _)
    (fun w _ => (hγ w).1) (fun w _ t _ => ((hγ w).2 t).hasDerivWithinAt) (mem_univ 0)
  rw [univ_prod_univ, continuousOn_univ] at this
  exact this

-- Uniqueness for the clamped field on `[0, b]`.
private theorem augClamped_eqOn (hκ : ∀ k, ContDiff ℝ 1 (κ k)) (hδκ : ∀ k, ContDiff ℝ 1 (δκ k))
    (ha : 0 ≤ a) {γ η : ℝ → (Fin 3 → ℝ) × ℝ} {b : ℝ}
    (hγ : ∀ t ∈ Icc 0 b, HasDerivAt γ (M.augClamped κ δκ a (γ t)) t)
    (hη : ∀ t ∈ Icc 0 b, HasDerivAt η (M.augClamped κ δκ a (η t)) t) (h0 : γ 0 = η 0) :
    EqOn γ η (Icc 0 b) := by
  obtain ⟨K, hK⟩ := M.lipschitzWith_augClamped hκ hδκ ha
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => M.augClamped κ δκ a)
    (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith)
    (fun t ht => (hγ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hη t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hη t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) h0

-- The linearization of `augField` at a point with parameter `0`, applied to `v`.
private noncomputable def augLin (κ κ' δκ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) (v : (Fin 3 → ℝ) × ℝ) :
    Fin 3 → ℝ :=
  Fin.cons (v.1 1 + v.1 2) fun k => M.c * (κ' k (y 0) * v.1 0 + v.2 * δκ k (y 0)) *
    (y 1 + y 2) + M.c * κ k (y 0) * (v.1 1 + v.1 2) - M.α k * v.1 k.succ

private theorem augLin_zero (κ κ' δκ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) (v : (Fin 3 → ℝ) × ℝ) :
    M.augLin κ κ' δκ y v 0 = v.1 1 + v.1 2 := rfl

private theorem augLin_one (κ κ' δκ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) (v : (Fin 3 → ℝ) × ℝ) :
    M.augLin κ κ' δκ y v 1 = M.c * (κ' 0 (y 0) * v.1 0 + v.2 * δκ 0 (y 0)) * (y 1 + y 2) +
      M.c * κ 0 (y 0) * (v.1 1 + v.1 2) - M.α 0 * v.1 1 := rfl

private theorem augLin_two (κ κ' δκ : Fin 2 → ℝ → ℝ) (y : Fin 3 → ℝ) (v : (Fin 3 → ℝ) × ℝ) :
    M.augLin κ κ' δκ y v 2 = M.c * (κ' 1 (y 0) * v.1 0 + v.2 * δκ 1 (y 0)) * (y 1 + y 2) +
      M.c * κ 1 (y 0) * (v.1 1 + v.1 2) - M.α 1 * v.1 2 := rfl

private theorem fderiv_augField_apply {κ' δκ' : Fin 2 → ℝ → ℝ}
    (hκd : ∀ k x, HasDerivAt (κ k) (κ' k x) x) (hδκd : ∀ k x, HasDerivAt (δκ k) (δκ' k x) x)
    (y : Fin 3 → ℝ) (v : (Fin 3 → ℝ) × ℝ)
    (hdiff : DifferentiableAt ℝ (M.augField κ δκ) (y, 0)) :
    fderiv ℝ (M.augField κ δκ) (y, 0) v = (M.augLin κ κ' δκ y v, 0) := by
  have hℓ : HasDerivAt (fun t : ℝ => ((y, 0) : (Fin 3 → ℝ) × ℝ) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((y, 0) : (Fin 3 → ℝ) × ℝ)
  have hd : HasFDerivAt (M.augField κ δκ) (fderiv ℝ (M.augField κ δκ) (y, 0))
      (((y, 0) : (Fin 3 → ℝ) × ℝ) + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hdiff.hasFDerivAt
  have h1 := hd.comp_hasDerivAt (0 : ℝ) hℓ
  have h2 : HasDerivAt (M.augField κ δκ ∘ fun t : ℝ => ((y, 0) : (Fin 3 → ℝ) × ℝ) + t • v)
      (M.augLin κ κ' δκ y v, 0) 0 := by
    have heq : (M.augField κ δκ ∘ fun t : ℝ => ((y, 0) : (Fin 3 → ℝ) × ℝ) + t • v) = fun t =>
        (M.reducedField (fun k x => κ k x + (t * v.2) * δκ k x) (y + t • v.1), 0) := by
      funext t
      simp [augField]
    rw [heq]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    rw [hasDerivAt_pi]
    intro i
    have hlin : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => y i + t * v.1 i) (v.1 i) 0 := fun i =>
      (hasDerivAt_mul_const (v.1 i)).const_add (y i)
    induction i using Fin.cases with
    | zero =>
      simp only [reducedField_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, augLin,
        Fin.cons_zero]
      exact (hlin 1).add (hlin 2)
    | succ k =>
      simp only [reducedField_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, augLin,
        Fin.cons_succ]
      have hκk : HasDerivAt (fun t : ℝ => κ k (y 0 + t * v.1 0)) (κ' k (y 0) * v.1 0) 0 := by
        have := (hκd k (y 0 + 0 * v.1 0)).comp (0 : ℝ) (hlin 0)
        simp only [zero_mul, add_zero] at this
        exact this
      have hδκk : HasDerivAt (fun t : ℝ => δκ k (y 0 + t * v.1 0)) (δκ' k (y 0) * v.1 0) 0 := by
        have := (hδκd k (y 0 + 0 * v.1 0)).comp (0 : ℝ) (hlin 0)
        simp only [zero_mul, add_zero] at this
        exact this
      have htv : HasDerivAt (fun t : ℝ => t * v.2) v.2 0 := hasDerivAt_mul_const v.2
      have := (((hκk.add (htv.mul hδκk)).const_mul M.c).mul ((hlin 1).add (hlin 2))).sub
        ((hlin k.succ).const_mul (M.α k))
      convert this using 1
      simp only [Pi.add_apply, Pi.mul_apply, zero_mul, add_zero]
  exact h1.unique h2


-- The adjoint field `q ↦ -(Jᵀ q)` along `x`, with `J` the Jacobian of `reducedField κ` at `x t`.
private noncomputable def adjField (κ κ' : Fin 2 → ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) (t : ℝ)
    (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(M.c * κ' 0 (x t 0) * (x t 1 + x t 2) * q 1 + M.c * κ' 1 (x t 0) * (x t 1 + x t 2) * q 2),
    -(q 0 + (M.c * κ 0 (x t 0) - M.α 0) * q 1 + M.c * κ 1 (x t 0) * q 2),
    -(q 0 + M.c * κ 0 (x t 0) * q 1 + (M.c * κ 1 (x t 0) - M.α 1) * q 2)]

-- The derivative of the clamped flow at time `T` along the initial points `(x 0 + ε d, ε)`, read
-- off the variational equation through an adjoint solution `p`.
private theorem hasDerivAt_augFlow {κ' δκ' : Fin 2 → ℝ → ℝ}
    (hκd : ∀ k x, HasDerivAt (κ k) (κ' k x) x) (hκ'c : ∀ k, Continuous (κ' k))
    (hδκd : ∀ k x, HasDerivAt (δκ k) (δκ' k x) x) (hδκ'c : ∀ k, Continuous (δκ' k))
    (ha : 0 < a) {θ : ℝ → (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ} (hθ0 : ∀ w, θ 0 w = w)
    (hθ : ∀ w t, HasDerivAt (fun t => θ t w) (M.augClamped κ δκ a (θ t w)) t)
    (hθc : Continuous fun q : ℝ × ((Fin 3 → ℝ) × ℝ) => θ q.1 q.2)
    {x : ℝ → Fin 3 → ℝ} (hx : ∀ t ∈ Icc 0 M.T, HasDerivAt x (M.reducedField κ (x t)) t)
    (hxbox : ∀ t ∈ Icc 0 M.T, ∀ i, -1 < x t i ∧ x t i < M.boxHi i)
    {p : ℝ → Fin 3 → ℝ} (hp : ∀ t ∈ Icc 0 M.T, HasDerivAt p (M.adjField κ κ' x t (p t)) t)
    (hpT : p M.T = Pi.single 0 1) (d : Fin 3 → ℝ) :
    HasDerivAt (fun ε => (θ M.T (x 0 + ε • d, ε)).1 0)
      (∑ i, p 0 i * d i + ∫ s in (0)..M.T,
        ∑ k : Fin 2, p s k.succ * (M.c * δκ k (x s 0) * (x s 1 + x s 2))) 0 := by
  have hC1 : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → Continuous f' → ContDiff ℝ 1 f :=
    fun hf hf' => contDiff_one_iff_deriv.2 ⟨fun x => (hf x).differentiableAt, by
      rw [show deriv _ = _ from funext fun x => (hf x).deriv]; exact hf'⟩
  have hκC : ∀ k, ContDiff ℝ 1 (κ k) := fun k => hC1 (hκd k) (hκ'c k)
  have hδκC : ∀ k, ContDiff ℝ 1 (δκ k) := fun k => hC1 (hδκd k) (hδκ'c k)
  have hV := M.contDiff_augField hκC hδκC
  set w₀ : (Fin 3 → ℝ) × ℝ := (x 0, 0) with hw₀def
  have hT0 := M.T_nonneg
  -- the clamped flow from `w₀` follows `(x, 0)` on `[0, T]`
  have hκ0 : (fun k x' => κ k x' + (0 : ℝ) * δκ k x') = κ := by
    funext k x'; simp
  have hbase : ∀ t ∈ Icc 0 M.T, θ t w₀ = (x t, 0) := by
    have hγ : ∀ t ∈ Icc 0 M.T, HasDerivAt (fun t => ((x t, 0) : (Fin 3 → ℝ) × ℝ))
        (M.augClamped κ δκ a (x t, 0)) t := by
      intro t ht
      rw [M.augClamped_eq (fun i => ⟨(hxbox t ht i).1.le, (hxbox t ht i).2.le⟩)
        (by simpa using ha.le)]
      simp only [augField, hκ0]
      exact (hx t ht).prodMk (hasDerivAt_const _ _)
    intro t ht
    exact (M.augClamped_eqOn hκC hδκC ha.le (fun t _ => hθ w₀ t) hγ (hθ0 w₀)) ht
  -- an open set on which the clamping is inactive
  set O : Set ((Fin 3 → ℝ) × ℝ) :=
    {w | (∀ i, -1 < w.1 i ∧ w.1 i < M.boxHi i) ∧ |w.2| < a} with hOdef
  have hO : IsOpen O := by
    have hc : ∀ i : Fin 3, Continuous fun w : (Fin 3 → ℝ) × ℝ => w.1 i := fun i =>
      (continuous_apply i).comp continuous_fst
    have h1 : {w : (Fin 3 → ℝ) × ℝ | ∀ i, -1 < w.1 i ∧ w.1 i < M.boxHi i} =
        ⋂ i, ({w | -1 < w.1 i} ∩ {w | w.1 i < M.boxHi i}) := by
      ext w; simp
    have h2 : IsOpen {w : (Fin 3 → ℝ) × ℝ | ∀ i, -1 < w.1 i ∧ w.1 i < M.boxHi i} := by
      rw [h1]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)
    have h3 : IsOpen {w : (Fin 3 → ℝ) × ℝ | |w.2| < a} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    exact h2.inter h3
  have hOclamp : ∀ w ∈ O, M.augClamped κ δκ a w = M.augField κ δκ w := fun w hw =>
    M.augClamped_eq (fun i => ⟨(hw.1 i).1.le, (hw.1 i).2.le⟩) hw.2.le
  -- a neighbourhood `(-δ, T + δ) × ball w₀ δ` of `[0, T] × {w₀}` that the flow maps into `O`
  have hΘ : IsOpen ((fun q : ℝ × ((Fin 3 → ℝ) × ℝ) => θ q.1 q.2) ⁻¹' O) := hO.preimage hθc
  have hK : IsCompact (Icc 0 M.T ×ˢ ({w₀} : Set ((Fin 3 → ℝ) × ℝ))) :=
    isCompact_Icc.prod isCompact_singleton
  have hKΘ : Icc 0 M.T ×ˢ ({w₀} : Set ((Fin 3 → ℝ) × ℝ)) ⊆
      (fun q : ℝ × ((Fin 3 → ℝ) × ℝ) => θ q.1 q.2) ⁻¹' O := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    simp only [mem_preimage, hbase t ht]
    exact ⟨fun i => hxbox t ht i, by simpa using ha⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hΘ hKΘ
  set J := Ioo (-δ) (M.T + δ) with hJdef
  set U₀ := Metric.ball w₀ δ with hU₀def
  have hJU : ∀ t ∈ J, ∀ w ∈ U₀, θ t w ∈ O := by
    intro t ht w hw
    have hmem : (t, w) ∈ Metric.thickening δ (Icc 0 M.T ×ˢ ({w₀} : Set ((Fin 3 → ℝ) × ℝ))) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(max 0 (min M.T t), w₀), ⟨⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩,
        mem_singleton _⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hw⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := ht.1
      have h2 := ht.2
      constructor
      · rcases le_total t M.T with h | h
        · rw [min_eq_right h]
          rcases le_total 0 t with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_left h, max_eq_right hT0]; linarith
      · rcases le_total t M.T with h | h
        · rw [min_eq_right h]
          rcases le_total 0 t with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith
        · rw [min_eq_left h, max_eq_right hT0]; linarith
    exact hthick hmem
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hTJ : M.T ∈ J := ⟨by linarith, by linarith⟩
  have hw₀U : w₀ ∈ U₀ := Metric.mem_ball_self hδ
  have hint : ∀ w ∈ U₀, IsIntegralCurveOn (fun t => (fun q : ℝ × ((Fin 3 → ℝ) × ℝ) =>
      θ q.1 q.2) (t, w)) (fun _ => M.augField κ δκ) J := by
    intro w hw t ht
    have := hθ w t
    rw [hOclamp _ (hJU t ht w hw)] at this
    exact this.hasDerivWithinAt
  -- smooth dependence on the initial point
  have hFd := ODE.hasFDerivAt_solutions_initial (θ := fun q : ℝ × ((Fin 3 → ℝ) × ℝ) =>
      θ q.1 q.2) isOpen_univ Metric.isOpen_ball isOpen_Ioo ordConnected_Ioo hV.contDiffOn
    (mapsTo_univ _ _) (fun w _ => hθ0 w) hint h0J hTJ hw₀U
  have hL : HasFDerivAt (fun y => θ M.T y) (fderiv ℝ (fun y => θ M.T y) w₀) w₀ :=
    hFd.differentiableAt.hasFDerivAt
  have hι : HasDerivAt (fun ε : ℝ => ((x 0 + ε • d, ε) : (Fin 3 → ℝ) × ℝ)) (d, 1) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => x 0 + ε • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (x 0)
    exact h1.prodMk (hasDerivAt_id 0)
  have hι0 : ((x 0 + (0 : ℝ) • d, (0 : ℝ)) : (Fin 3 → ℝ) × ℝ) = w₀ := by simp [hw₀def]
  have hcomp : HasDerivAt (fun ε => θ M.T (x 0 + ε • d, ε))
      (fderiv ℝ (fun y => θ M.T y) w₀ (d, 1)) 0 := by
    have hL' : HasFDerivAt (fun y => θ M.T y) (fderiv ℝ (fun y => θ M.T y) w₀)
        ((fun ε : ℝ => ((x 0 + ε • d, ε) : (Fin 3 → ℝ) × ℝ)) 0) := by
      rw [show ((fun ε : ℝ => ((x 0 + ε • d, ε) : (Fin 3 → ℝ) × ℝ)) 0) = w₀ from hι0]
      exact hL
    exact HasFDerivAt.comp_hasDerivAt (l := fun y => θ M.T y)
      (f := fun ε : ℝ => ((x 0 + ε • d, ε) : (Fin 3 → ℝ) × ℝ)) (0 : ℝ) hL' hι
  -- the variational equation along `(x, 0)`
  set Y : ℝ → (Fin 3 → ℝ) × ℝ := fun s => fderiv ℝ (fun y => θ s y) w₀ (d, 1) with hYdef
  have hY0 : Y 0 = (d, 1) := by
    have : (fun y => θ 0 y) = id := funext hθ0
    simp [hYdef, this]
  have hYd : ∀ s ∈ Icc 0 M.T, HasDerivAt Y (M.augLin κ κ' δκ (x s) (Y s), 0) s := by
    intro s hs
    have hsJ : s ∈ J := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := ODE.hasDerivAt_fderiv_solutions_apply (θ := fun q : ℝ × ((Fin 3 → ℝ) × ℝ) =>
      θ q.1 q.2) isOpen_univ Metric.isOpen_ball isOpen_Ioo ordConnected_Ioo hV.contDiffOn
      (mapsTo_univ _ _) (fun w _ => hθ0 w) hint h0J hsJ hw₀U (d, 1)
    simp only at h1
    rw [hbase s hs, M.fderiv_augField_apply hκd hδκd (x s) _
      (hV.differentiable one_ne_zero _)] at h1
    exact h1
  have hsnd : ∀ {f : ℝ → (Fin 3 → ℝ) × ℝ} {f' : (Fin 3 → ℝ) × ℝ} {s : ℝ},
      HasDerivAt f f' s → HasDerivAt (fun s => (f s).2) f'.2 s := by
    intro f f' s h
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := f s)).comp_hasDerivAt s h
    exact this
  have hfst : ∀ {f : ℝ → (Fin 3 → ℝ) × ℝ} {f' : (Fin 3 → ℝ) × ℝ} {s : ℝ},
      HasDerivAt f f' s → HasDerivAt (fun s => (f s).1) f'.1 s := by
    intro f f' s h
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivAt s h
    exact this
  have hY2 : ∀ s ∈ Icc 0 M.T, (Y s).2 = 1 := by
    have hc := constant_of_has_deriv_right_zero (f := fun s => (Y s).2) (a := 0) (b := M.T)
      (fun s hs => (hsnd (hYd s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hsnd (hYd s (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    intro s hs
    rw [hc s hs, hY0]
  -- the adjoint identity `(p ⬝ Y)' = p ⬝ b` and its integral over `[0, T]`
  have hPd : ∀ s ∈ Icc 0 M.T, HasDerivAt (fun s => ∑ i, p s i * (Y s).1 i)
      (∑ k : Fin 2, p s k.succ * (M.c * δκ k (x s 0) * (x s 1 + x s 2))) s := by
    intro s hs
    have hpi := fun i => hasDerivAt_pi.1 (hp s hs) i
    have hYi := fun i => hasDerivAt_pi.1 (hfst (hYd s hs)) i
    have := HasDerivAt.sum (u := Finset.univ) fun i _ => (hpi i).mul (hYi i)
    convert this using 1
    · funext s'
      simp
    · simp only [Fin.sum_univ_three, Fin.sum_univ_two, adjField, augLin_zero, augLin_one,
        augLin_two, hY2 s hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      ring
  have hpc : ContinuousOn p (Icc 0 M.T) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hxc' : ContinuousOn x (Icc 0 M.T) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
  have hδκc : ∀ k, Continuous (δκ k) := fun k => (hδκC k).continuous
  have hcont : ContinuousOn (fun s => ∑ k : Fin 2, p s k.succ *
      (M.c * δκ k (x s 0) * (x s 1 + x s 2))) (Icc 0 M.T) := by
    have h3 : ContinuousOn (fun s => x s 1) (Icc 0 M.T) :=
      (continuous_apply 1).comp_continuousOn hxc'
    have h4 : ContinuousOn (fun s => x s 2) (Icc 0 M.T) :=
      (continuous_apply 2).comp_continuousOn hxc'
    have hk : ∀ k : Fin 2, ContinuousOn (fun s => p s k.succ *
        (M.c * δκ k (x s 0) * (x s 1 + x s 2))) (Icc 0 M.T) := by
      intro k
      have h1 : ContinuousOn (fun s => p s k.succ) (Icc 0 M.T) :=
        (continuous_apply _).comp_continuousOn hpc
      have h2 : ContinuousOn (fun s => δκ k (x s 0)) (Icc 0 M.T) :=
        (hδκc k).comp_continuousOn ((continuous_apply 0).comp_continuousOn hxc')
      exact h1.mul ((continuousOn_const.mul h2).mul (h3.add h4))
    simp only [Fin.sum_univ_two]
    exact (hk 0).add (hk 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∑ i, p s i * (Y s).1 i)
    (fun s hs => hPd s (by rwa [uIcc_of_le hT0] at hs)) (hcont.intervalIntegrable_of_Icc hT0)
  have hPT : ∑ i, p M.T i * (Y M.T).1 i = (Y M.T).1 0 := by
    simp [hpT, Pi.single_apply]
  have hP0 : ∑ i, p 0 i * (Y 0).1 i = ∑ i, p 0 i * d i := by rw [hY0]
  have hfin := hasDerivAt_pi.1 (hfst hcomp) 0
  convert hfin using 1
  change _ = (Y M.T).1 0
  rw [hftc, hPT, hP0] at *
  ring

end Augmented

/-! ### The derivative of the infection pressure along a deviation -/

section DeviateDerivative

variable {μ : Fin 2 → Measure ℝ} {j : Fin 2} {ν : Measure ℝ}

-- The derivative `κ'(x) = -r ∫ u³ e^{-r x u} dρ(u)` of `κ`.
private noncomputable def kappaDeriv (ρ : Measure ℝ) (x : ℝ) : ℝ :=
  -(M.r * expMoment ρ 3 (-(M.r * x)))

private theorem hasDerivAt_kappa {ρ : Measure ℝ} [IsFiniteMeasure ρ] (h : ρ (Icc M.um M.uM)ᶜ = 0)
    (x : ℝ) : HasDerivAt (M.kappa ρ) (M.kappaDeriv ρ x) x := by
  have h1 := (hasDerivAt_expMoment h 2 (-(M.r * x))).comp x
    (show HasDerivAt (fun y => -(M.r * y)) (-M.r) x by
      convert hasDerivAt_mul_const (-M.r) (x := x) using 1
      funext y
      ring)
  have : (expMoment ρ 2 ∘ fun y => -(M.r * y)) = M.kappa ρ := rfl
  rw [this] at h1
  convert h1 using 1
  simp only [kappaDeriv, Nat.reduceAdd]
  ring

private theorem continuous_kappaDeriv {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h : ρ (Icc M.um M.uM)ᶜ = 0) : Continuous (M.kappaDeriv ρ) :=
  ((continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_expMoment h 3 t).continuousAt).comp (by fun_prop)).const_mul _ |>.neg

-- The coefficient change `δκ k = ε⁻¹ (κ_{μ + ε (ν - μ j / n j)} - κ_μ)` along the deviation.
private noncomputable def kappaDir (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ) (k : Fin 2)
    (x : ℝ) : ℝ :=
  if k = j then M.kappa ν x - M.kappa (μ j) x / M.n j else 0

-- Its derivative.
private noncomputable def kappaDirDeriv (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ)
    (k : Fin 2) (x : ℝ) : ℝ :=
  if k = j then M.kappaDeriv ν x - M.kappaDeriv (μ j) x / M.n j else 0

-- The initial-point change along the deviation.
private noncomputable def initDir (μ : Fin 2 → Measure ℝ) (j : Fin 2) (ν : Measure ℝ) : Fin 3 → ℝ :=
  Fin.cons 0 fun k => if k = j then M.I₀ * ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) else 0

private theorem kappaDir_self :
    M.kappaDir μ j ν j = fun x => M.kappa ν x - M.kappa (μ j) x / M.n j := by
  funext x
  simp [kappaDir]

private theorem kappaDir_of_ne {k : Fin 2} (hk : k ≠ j) : M.kappaDir μ j ν k = fun _ => 0 := by
  funext x
  simp [kappaDir, hk]

private theorem kappaDirDeriv_self :
    M.kappaDirDeriv μ j ν j = fun x => M.kappaDeriv ν x - M.kappaDeriv (μ j) x / M.n j := by
  funext x
  simp [kappaDirDeriv]

private theorem kappaDirDeriv_of_ne {k : Fin 2} (hk : k ≠ j) :
    M.kappaDirDeriv μ j ν k = fun _ => 0 := by
  funext x
  simp [kappaDirDeriv, hk]

private theorem sum_mul_initDir (P : Fin 3 → ℝ) : ∑ i, P i * M.initDir μ j ν i =
    P j.succ * (M.I₀ * ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j)) := by
  have h0 : M.initDir μ j ν 0 = 0 := rfl
  have h1 : M.initDir μ j ν 1 =
      if (0 : Fin 2) = j then M.I₀ * ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) else 0 := rfl
  have h2 : M.initDir μ j ν 2 =
      if (1 : Fin 2) = j then M.I₀ * ((∫ u, u ∂ν) - (∫ u, u ∂μ j) / M.n j) else 0 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  fin_cases j <;> simp

private theorem sum_mul_kappaDir (P : Fin 2 → ℝ) (y S : ℝ) :
    ∑ k, P k * (M.c * M.kappaDir μ j ν k y * S) =
      P j * (M.c * (M.kappa ν y - M.kappa (μ j) y / M.n j) * S) := by
  fin_cases j <;> simp [kappaDir]

private theorem kappa_deviate (hμ : M.IsActionDistribution μ) [IsProbabilityMeasure ν]
    (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j)) (k : Fin 2) (x : ℝ) :
    M.kappa (M.deviate μ j ν ε k) x = M.kappa (μ k) x + ε * M.kappaDir μ j ν k x := by
  by_cases hk : k = j
  · subst hk
    have := hμ.isFiniteMeasure k
    have hf : Continuous fun u : ℝ => u ^ 2 * Real.exp (-(M.r * x) * u) := by fun_prop
    simp only [kappa, kappaDir, expMoment, ↓reduceIte]
    rw [integral_deviate_self (integrable_of_continuousOn (hμ k).2 hf.continuousOn hf.measurable)
      (integrable_of_continuousOn hν hf.continuousOn hf.measurable) hε]
    generalize (∫ u, u ^ 2 * Real.exp (-(M.r * x) * u) ∂μ k) = A
    generalize (∫ u, u ^ 2 * Real.exp (-(M.r * x) * u) ∂ν) = B
    field_simp [(M.n_pos k).ne']
    ring
  · simp [deviate_of_ne hk, kappaDir, hk]

private theorem reducedInit_deviate (hμ : M.IsActionDistribution μ) [IsProbabilityMeasure ν]
    (hν : ν (Icc M.um M.uM)ᶜ = 0) {ε : ℝ} (hε : ε ∈ Icc 0 (M.n j)) :
    M.reducedInit (M.deviate μ j ν ε) = M.reducedInit μ + ε • M.initDir μ j ν := by
  funext i
  induction i using Fin.cases with
  | zero => simp [initDir]
  | succ k =>
    simp only [reducedInit_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, initDir,
      Fin.cons_succ]
    by_cases hk : k = j
    · subst hk
      have := hμ.isFiniteMeasure k
      rw [integral_deviate_self (f := fun u => u) (integrable_of_continuousOn (hμ k).2
        continuousOn_id measurable_id) (integrable_of_continuousOn hν continuousOn_id
        measurable_id) hε]
      simp only [↓reduceIte]
      generalize (∫ u, u ∂μ k) = A
      generalize (∫ u, u ∂ν) = B
      field_simp [(M.n_pos k).ne']
      ring
    · simp [deviate_of_ne hk, hk]


-- Fubini's theorem for the integrals of `κ` along the base trajectory.
private theorem integral_mul_intervalIntegral_eq {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h : ρ (Icc M.um M.uM)ᶜ = 0) {q : ℝ → ℝ} (hq : Continuous q) {x : ℝ → Fin 3 → ℝ}
    (hxc : Continuous x) :
    ∫ u, u ^ 2 * (∫ s in (0)..M.T, q s * Real.exp (-(M.r * x s 0) * u)) ∂ρ =
      ∫ s in (0)..M.T, q s * M.kappa ρ (x s 0) := by
  have hg : Continuous (Function.uncurry fun (u s : ℝ) =>
      u ^ 2 * (q s * Real.exp (-(M.r * x s 0) * u))) := by
    change Continuous fun z : ℝ × ℝ => z.1 ^ 2 * (q z.2 * Real.exp (-(M.r * x z.2 0) * z.1))
    have : Continuous fun z : ℝ × ℝ => x z.2 0 :=
      (continuous_apply 0).comp (hxc.comp continuous_snd)
    have : Continuous fun z : ℝ × ℝ => q z.2 := hq.comp continuous_snd
    fun_prop
  have h1 : (fun u => u ^ 2 * (∫ s in (0)..M.T, q s * Real.exp (-(M.r * x s 0) * u))) =
      fun u => ∫ s in (0)..M.T, u ^ 2 * (q s * Real.exp (-(M.r * x s 0) * u)) := by
    funext u
    rw [intervalIntegral.integral_const_mul]
  rw [h1, integral_intervalIntegral_swap_of_continuous isCompact_Icc h hg 0 M.T]
  congr 1
  funext s
  simp only [kappa, expMoment]
  rw [← integral_const_mul]
  congr 1
  funext u
  ring

/-- **Right derivative of the infection pressure along a deviation.** For action distributions
`μ` of the two-type distancing model and a type `j`, there is a continuous function `φ` such that
for every probability measure `ν` vanishing off `[u_m, u_M]`, the infection pressure of the
deviation `deviate M μ j ν ε` has right derivative `∫ φ dν - (∫ φ dμ j) / n j` at `ε = 0`.

Source: I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, arXiv:2009.00146, Appendix B, Lemma 6
(the directional derivative of `F` along `δμ j = ν - μ j / n j` is `∫ f dδμ j` with `f`
continuous), through the linearized system of Lemma 5. Not stated in the cited source: the
one-sided derivative. -/
theorem hasDerivWithinAt_infectionPressure_deviate (hμ : M.IsActionDistribution μ)
    (j : Fin 2) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ν (Icc M.um M.uM)ᶜ = 0 →
      HasDerivWithinAt (fun ε => M.infectionPressure (M.deviate μ j ν ε))
        ((∫ u, φ u ∂ν) - (∫ u, φ u ∂μ j) / M.n j) (Ici 0) 0 := by
  have hfin := hμ.isFiniteMeasure
  obtain ⟨x, hx0, hxc, hx⟩ := M.exists_reducedSolution hμ
  set κ : Fin 2 → ℝ → ℝ := fun k => M.kappa (μ k) with hκdef
  set κ' : Fin 2 → ℝ → ℝ := fun k => M.kappaDeriv (μ k) with hκ'def
  have hκd : ∀ k y, HasDerivAt (κ k) (κ' k y) y := fun k y => M.hasDerivAt_kappa (hμ k).2 y
  have hκC : ∀ k, ContDiff ℝ 1 (κ k) := fun k => contDiff_kappa (hμ k).2
  have hκc : ∀ k, Continuous (κ k) := fun k => (hκC k).continuous
  have hκ'c : ∀ k, Continuous (κ' k) := fun k => M.continuous_kappaDeriv (hμ k).2
  have hx0c : Continuous fun t => x t 0 := (continuous_apply 0).comp hxc
  have hx1c : Continuous fun t => x t 1 := (continuous_apply 1).comp hxc
  have hx2c : Continuous fun t => x t 2 := (continuous_apply 2).comp hxc
  -- the adjoint solution
  set A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    !![0, -(M.c * κ' 0 (x t 0) * (x t 1 + x t 2)), -(M.c * κ' 1 (x t 0) * (x t 1 + x t 2));
      -1, -(M.c * κ 0 (x t 0) - M.α 0), -(M.c * κ 1 (x t 0));
      -1, -(M.c * κ 0 (x t 0)), -(M.c * κ 1 (x t 0) - M.α 1)] with hAdef
  have hAc : Continuous A := by
    have a0 := (hκ'c 0).comp hx0c
    have a1 := (hκ'c 1).comp hx0c
    have b0 := (hκc 0).comp hx0c
    have b1 := (hκc 1).comp hx0c
    refine continuous_pi fun i => continuous_pi fun l => ?_
    fin_cases i <;> fin_cases l
    all_goals
      simp only [hAdef, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]
      fun_prop
  obtain ⟨Φ, -, -, -, hsolA⟩ :=
    MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      A M.T hAc
  obtain ⟨p, hpT, hpd, -⟩ := hsolA (Pi.single 0 1)
  have hpadj : ∀ t, (A t).mulVec (p t) = M.adjField κ κ' x t (p t) := by
    intro t
    funext i
    fin_cases i <;> simp [hAdef, adjField, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hpjc : Continuous fun s => p s j.succ := (continuous_apply _).comp hpc
  -- the integrand `φ`
  set q : ℝ → ℝ := fun s => p s j.succ * (x s 1 + x s 2) with hqdef
  have hqc : Continuous q := hpjc.mul (hx1c.add hx2c)
  set ψ : ℝ → ℝ := fun u => u ^ 2 * ∫ s in (0)..M.T, q s * Real.exp (-(M.r * x s 0) * u)
    with hψdef
  have hψc : Continuous ψ := by
    have hg : Continuous (Function.uncurry fun (u s : ℝ) =>
        q s * Real.exp (-(M.r * x s 0) * u)) := by
      change Continuous fun z : ℝ × ℝ => q z.2 * Real.exp (-(M.r * x z.2 0) * z.1)
      have : Continuous fun z : ℝ × ℝ => x z.2 0 := hx0c.comp continuous_snd
      have : Continuous fun z : ℝ × ℝ => q z.2 := hqc.comp continuous_snd
      fun_prop
    exact (continuous_pow 2).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 M.T)
  set φ : ℝ → ℝ := fun u => M.r * (p 0 j.succ * M.I₀ * u + M.c * ψ u) with hφdef
  have hφc : Continuous φ := continuous_const.mul
    ((continuous_const.mul continuous_id).add (continuous_const.mul hψc))
  refine ⟨φ, hφc, fun ν _ hν => ?_⟩
  -- the deviation's coefficient change and its derivative
  set δκ : Fin 2 → ℝ → ℝ := M.kappaDir μ j ν with hδκdef
  set δκ' : Fin 2 → ℝ → ℝ := M.kappaDirDeriv μ j ν with hδκ'def
  have hδκd : ∀ k y, HasDerivAt (δκ k) (δκ' k y) y := by
    intro k y
    by_cases hk : k = j
    · rw [hk, hδκdef, hδκ'def, M.kappaDir_self, M.kappaDirDeriv_self]
      exact (M.hasDerivAt_kappa hν y).sub ((M.hasDerivAt_kappa (hμ j).2 y).div_const _)
    · rw [hδκdef, hδκ'def, M.kappaDir_of_ne hk, M.kappaDirDeriv_of_ne hk]
      exact hasDerivAt_const _ _
  have hδκ'c : ∀ k, Continuous (δκ' k) := by
    intro k
    by_cases hk : k = j
    · rw [hk, hδκ'def, M.kappaDirDeriv_self]
      exact (M.continuous_kappaDeriv hν).sub ((M.continuous_kappaDeriv (hμ j).2).div_const _)
    · rw [hδκ'def, M.kappaDirDeriv_of_ne hk]
      exact continuous_const
  have hC1 : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → Continuous f' → ContDiff ℝ 1 f :=
    fun hf hf' => contDiff_one_iff_deriv.2 ⟨fun x => (hf x).differentiableAt, by
      rw [show deriv _ = _ from funext fun x => (hf x).deriv]; exact hf'⟩
  have hδκC : ∀ k, ContDiff ℝ 1 (δκ k) := fun k => hC1 (hδκd k) (hδκ'c k)
  set a : ℝ := M.n j + 1 with hadef
  have ha : 0 < a := by linarith [M.n_pos j]
  obtain ⟨θ, hθ0, hθ, hθc⟩ := M.exists_augFlow hκC hδκC ha.le
  have hxbox : ∀ t ∈ Icc 0 M.T, ∀ i, -1 < x t i ∧ x t i < M.boxHi i := by
    intro t ht i
    obtain ⟨-, hnn, hs, hz⟩ := hx t ht
    refine ⟨by linarith [hnn i], ?_⟩
    induction i using Fin.cases with
    | zero => simp only [boxHi, Fin.cons_zero]; linarith
    | succ k =>
      simp only [boxHi, Fin.cons_succ]
      fin_cases k <;> simp <;> linarith [hnn 1, hnn 2]
  have hD := M.hasDerivAt_augFlow hκd hκ'c hδκd hδκ'c ha hθ0 hθ hθc
    (fun t ht => (hx t ht).1) hxbox (fun t _ => hpadj t ▸ hpd t) hpT (M.initDir μ j ν)
  -- along the deviation, the infection pressure is read off the clamped flow
  have hcoin : ∀ ε ∈ Icc 0 (M.n j), M.infectionPressure (M.deviate μ j ν ε) =
      M.r * (θ M.T (x 0 + ε • M.initDir μ j ν, ε)).1 0 := by
    intro ε hε
    have hdev := M.isActionDistribution_deviate hμ hν hε
    obtain ⟨y, hy0, hyc, hy⟩ := M.exists_reducedSolution hdev
    rw [M.infectionPressure_eq hdev hy0 hyc fun t ht => (hy t ht).1]
    congr 1
    have hfun : (fun k x' => κ k x' + ε * δκ k x') = fun k => M.kappa (M.deviate μ j ν ε k) := by
      funext k x'
      rw [M.kappa_deviate hμ hν hε]
    have hγ : ∀ t ∈ Icc 0 M.T, HasDerivAt (fun t => ((y t, ε) : (Fin 3 → ℝ) × ℝ))
        (M.augClamped κ δκ a (y t, ε)) t := by
      intro t ht
      obtain ⟨hyd, hnn, hs, hz⟩ := hy t ht
      have hbx : ∀ i, -1 ≤ (y t, ε).1 i ∧ (y t, ε).1 i ≤ M.boxHi i := by
        intro i
        refine ⟨by simp only; linarith [hnn i], ?_⟩
        induction i using Fin.cases with
        | zero => simp only [boxHi, Fin.cons_zero]; linarith
        | succ k =>
          simp only [boxHi, Fin.cons_succ]
          fin_cases k <;> simp <;> linarith [hnn 1, hnn 2]
      have hε' : |(y t, ε).2| ≤ a := by
        simp only
        rw [abs_of_nonneg hε.1]
        linarith [hε.2]
      rw [M.augClamped_eq hbx hε']
      simp only [augField, hfun]
      exact hyd.prodMk (hasDerivAt_const _ _)
    have hinit : ((y 0, ε) : (Fin 3 → ℝ) × ℝ) = θ 0 (x 0 + ε • M.initDir μ j ν, ε) := by
      rw [hθ0, hy0, M.reducedInit_deviate hμ hν hε, hx0]
    have heq : ((y M.T, ε) : (Fin 3 → ℝ) × ℝ) = θ M.T (x 0 + ε • M.initDir μ j ν, ε) :=
      M.augClamped_eqOn hκC hδκC ha.le hγ (fun t _ => hθ _ t) hinit ⟨M.T_nonneg, le_rfl⟩
    rw [← heq]
  have hev : (fun ε => M.infectionPressure (M.deviate μ j ν ε)) =ᶠ[𝓝[Ici 0] 0]
      fun ε => M.r * (θ M.T (x 0 + ε • M.initDir μ j ν, ε)).1 0 := by
    filter_upwards [Icc_mem_nhdsGE (M.n_pos j)] with ε hε using hcoin ε hε
  refine ((hD.const_mul M.r).hasDerivWithinAt.congr_of_eventuallyEq hev
    (hcoin 0 ⟨le_rfl, (M.n_pos j).le⟩)).congr_deriv ?_
  -- the value of the derivative
  have hνfin : IsFiniteMeasure ν := inferInstance
  rw [M.sum_mul_initDir (p 0)]
  have hsum2 : ∀ s, ∑ k : Fin 2, p s k.succ * (M.c * δκ k (x s 0) * (x s 1 + x s 2)) =
      M.c * (q s * M.kappa ν (x s 0)) - M.c / M.n j * (q s * M.kappa (μ j) (x s 0)) := by
    intro s
    rw [hδκdef, M.sum_mul_kappaDir (fun k => p s k.succ)]
    simp only [hqdef]
    field_simp [(M.n_pos j).ne']
  have hkc : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Icc M.um M.uM)ᶜ = 0 →
      Continuous fun s => q s * M.kappa ρ (x s 0) := fun ρ _ h =>
    hqc.mul ((contDiff_kappa h).continuous.comp hx0c)
  simp_rw [hsum2]
  rw [intervalIntegral.integral_sub
      (((hkc ν hν).const_mul M.c).intervalIntegrable 0 M.T)
      (((hkc (μ j) (hμ j).2).const_mul _).intervalIntegrable 0 M.T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← M.integral_mul_intervalIntegral_eq hν hqc hxc,
    ← M.integral_mul_intervalIntegral_eq (hμ j).2 hqc hxc]
  have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Icc M.um M.uM)ᶜ = 0 →
      ∫ u, φ u ∂ρ = M.r * (p 0 j.succ * M.I₀ * ∫ u, u ∂ρ + M.c * ∫ u, ψ u ∂ρ) := by
    intro ρ _ h
    have h1 : Integrable (fun u : ℝ => p 0 j.succ * M.I₀ * u) ρ :=
      integrable_of_continuousOn h (by fun_prop) (by fun_prop)
    have h2 : Integrable (fun u => M.c * ψ u) ρ :=
      integrable_of_continuousOn h (hψc.const_mul _).continuousOn (hψc.const_mul _).measurable
    simp only [hφdef]
    rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rw [hint ν hν, hint (μ j) (hμ j).2]
  simp only [hψdef]
  field_simp [(M.n_pos j).ne']
  ring

end DeviateDerivative

end Model

end Domains.Biology.Epidemiology.EquityConstrainedDistancing
