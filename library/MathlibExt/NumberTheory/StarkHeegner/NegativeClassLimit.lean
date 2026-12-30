/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
public import MathlibExt.NumberTheory.StarkHeegner.ReducedCount
import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticImagQuadraticUnitsIsCyclicCard
import MathlibExt.NumberTheory.NumberField.FiniteUnits
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The class-number factor of a negative odd twist

Divide the Dedekind zeta residue by the residue of the Riemann zeta function. This works from
the right of one and does not assign an unconditional sum to the character series at one.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField NumberField.InfinitePlace Filter
open scoped Topology Real NumberField

private theorem quadratic_character_limit (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (kroneckerSym (discr K) n : ℂ)) t)
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K : ℂ)) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  have hc : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ht.mono fun t h ↦ ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    · intro he
      change (t : ℂ) = 1 at he
      exact h.ne' (by exact_mod_cast he)
  have hz := riemannZeta_residue_one.comp hc
  have hdiv := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).div hz (by norm_num)
  rw [div_one] at hdiv
  apply hdiv.congr'
  filter_upwards [ht] with t ht'
  have hr : 1 < (t : ℂ).re := ht'
  have hn : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht'.ne')
  have hζ := riemannZeta_ne_zero_of_one_lt_re hr
  change ((t : ℂ) - 1) * dedekindZeta K t / (((t : ℂ) - 1) * riemannZeta t) = _
  rw [dedekindZeta_eq_riemannZeta_mul_quadraticLSeries hdeg hr]
  field_simp

private theorem imaginary_residue (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hdeg : Module.finrank ℚ K = 2) (hD : discr K < -4) :
    dedekindZeta_residue K = π * classNumber K / Real.sqrt |(discr K : ℝ)| := by
  classical
  have hre := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hpl := card_add_two_mul_card_eq_rank K
  have hc : nrComplexPlaces K = 1 := by omega
  have heq : ∀ v w : InfinitePlace K, v = w := Fintype.card_le_one_iff.mp (by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hc, hre])
  have hreg : Units.regulator K = 1 := by
    have hempty (w : InfinitePlace K) : IsEmpty {v : InfinitePlace K // v ≠ w} :=
      ⟨fun v ↦ v.2 (heq _ _)⟩
    rw [Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]
  have hfinite : Finite (𝓞 K)ˣ := Units.finite_of_finrank_eq_two hdeg
  have htop : Units.torsion K = ⊤ := CommGroup.torsion_eq_top_iff.mpr isMulTorsion_of_finite
  have hcard := (imagQuadratic_units_isCyclic_card hdeg).2
  rw [ite_eq_right (by omega : discr K ≠ -4), ite_eq_right (by omega : discr K ≠ -3)] at hcard
  have hw : Units.torsionOrder K = 2 := by
    rw [Units.torsionOrder, htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
  rw [dedekindZeta_residue_def, hre, hc, hreg, hw]
  push_cast
  ring

/-- **Negative quadratic class-number limit.** Let $d>4$ be squarefree with $d\equiv3\pmod4$.
As the real exponent $t$ tends to one from above, the Dirichlet series with coefficients
$(-d/n)$ tends to $\pi h(-d)/\sqrt d$, where $h(-d)$ counts the primitive reduced forms.

Source: [OpenMaths, *Class numbers II: class number one (and two)* (§1,
(18.2))][openmaths2026classnumbersii]. -/
public theorem negative_quadratic_class_limit {d : ℕ} (hd : 4 < d) (hsq : Squarefree d)
    (hr : d % 4 = 3) :
    Tendsto (fun t : ℝ ↦ LSeries (fun n ↦ (kroneckerSym (-(d : ℤ)) n : ℂ)) t)
      (𝓝[>] 1) (𝓝 ((π * gaussClassNumber (-(d : ℤ)) / Real.sqrt d : ℝ) : ℂ)) := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hd0 : 0 < d := by omega
  have hns : Fact (¬IsSquare (-(d : ℚ))) :=
    ⟨not_isSquare_of_neg (neg_lt_zero.mpr (by exact_mod_cast hd0))⟩
  have kNF : NumberField K := NumberField.of_module_finite ℚ K
  let x : K := QuadraticAlgebra.omega
  have hx : x ^ 2 = -(d : K) := by
    simp [x, K, QuadraticAlgebra.omega_pow_two_eq_add, ← Algebra.algebraMap_eq_smul_one]
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hc : IsTotallyComplex K := by
    constructor
    intro v
    apply not_isReal_iff_isComplex.mp
    intro hv
    have he := congrArg (embedding_of_isReal hv) hx
    rw [map_pow, map_neg, map_natCast] at he
    linarith only [he, sq_nonneg (embedding_of_isReal hv x),
      (by exact_mod_cast hd0 : (0 : ℝ) < d)]
  have hsf : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hsq)
  have hD : discr K = -(d : ℤ) := by
    rw [discr_eq_of_sq_eq hdeg (m := -(d : ℤ)) (by simpa using hx) hsf (by omega),
      ite_eq_left (by omega)]
  have hnum := classNumber_eq_reduced_count (by omega) hsq hdeg hx
  rw [ite_eq_left hr] at hnum
  have hlim := quadratic_character_limit K hdeg
  rw [imaginary_residue K hdeg (by omega), hD, hnum] at hlim
  simpa using hlim

end MetaMathlibExt.StarkHeegner
