/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PolygenicTransmission
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Tests for the Mendelian transmission of a polygenic score -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit transmit_apply)
open Domains.Biology.StatisticalGenetics.PolygenicTransmission

namespace DomainsTest.Biology.StatisticalGenetics.PolygenicTransmission

-- Allele counts are `0`, `1` and `2`, and both orders of a heterozygote count `1`.
example : alleleCount (false, false) = 0 ∧ alleleCount (true, false) = 1 ∧
    alleleCount (false, true) = 1 ∧ alleleCount (true, true) = 2 := by
  decide

example (g : Bool × Bool) : alleleCount g ≤ 2 := by
  obtain ⟨a, b⟩ := g
  cases a <;> cases b <;> decide

-- Two loci with weights `1` and `-2`: the genotype `(AA, Aa)` scores `1 * 2 + (-2) * 1 = 0`, the
-- genotype `(aa, AA)` scores `1 * 0 + (-2) * 2 = -4`, and their mid-parent score is `-2`.
example : polygenicScore ![1, -2] ![(true, true), (true, false)] = 0 := by
  norm_num [polygenicScore, alleleCount, Fin.sum_univ_two]

example :
    midParentScore ![1, -2] ![(true, true), (true, false)] ![(false, false), (true, true)] =
      -2 := by
  norm_num [midParentScore, polygenicScore, alleleCount, Fin.sum_univ_two]

/-- The canonical model of a trio whose parents have genotypes `x` and `y`: the `2M` transmitted
alleles are the coordinates of `Fin M ⊕ Fin M → Bool`, maternal ones on the left, independent with
the laws `transmit (x j)` and `transmit (y j)`. -/
noncomputable abbrev trioLaw {M : ℕ} (x y : Fin M → Bool × Bool) :
    Measure (Fin M ⊕ Fin M → Bool) :=
  Measure.pi fun k => (transmit (Sum.elim x y k)).toMeasure

-- Only the actual parental genotypes have nonzero probability, and conditioning on them changes
-- nothing.
theorem trioLaw_cond {M : ℕ} {x y x' y' : Fin M → Bool × Bool}
    (h : trioLaw x y {_ω : Fin M ⊕ Fin M → Bool | x = x' ∧ y = y'} ≠ 0) :
    x' = x ∧ y' = y ∧ (trioLaw x y)[|{_ω | x = x' ∧ y = y'}] = trioLaw x y := by
  by_cases hxy : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := hxy
    simp
  · simp [hxy] at h

-- Non-vacuity: with constant parental genotypes, the canonical model satisfies every hypothesis
-- of `offspring_polygenicScore_mendelian_expectation`, independence included.
theorem trioLaw_hypotheses {M : ℕ} (x y : Fin M → Bool × Bool) :
    (∀ x' y', trioLaw x y {_ω : Fin M ⊕ Fin M → Bool | x = x' ∧ y = y'} ≠ 0 → ∀ j,
      HasLaw (fun ω : Fin M ⊕ Fin M → Bool => ω (Sum.inl j)) (transmit (x' j)).toMeasure
        ((trioLaw x y)[|{_ω | x = x' ∧ y = y'}])) ∧
    (∀ x' y', trioLaw x y {_ω : Fin M ⊕ Fin M → Bool | x = x' ∧ y = y'} ≠ 0 → ∀ j,
      HasLaw (fun ω : Fin M ⊕ Fin M → Bool => ω (Sum.inr j)) (transmit (y' j)).toMeasure
        ((trioLaw x y)[|{_ω | x = x' ∧ y = y'}])) ∧
    (∀ x' y', trioLaw x y {_ω : Fin M ⊕ Fin M → Bool | x = x' ∧ y = y'} ≠ 0 →
      iIndepFun (fun (k : Fin M ⊕ Fin M) (ω : Fin M ⊕ Fin M → Bool) =>
        Sum.elim (fun j => ω (Sum.inl j)) (fun j => ω (Sum.inr j)) k)
        ((trioLaw x y)[|{_ω | x = x' ∧ y = y'}])) := by
  refine ⟨fun x' y' h j => ?_, fun x' y' h j => ?_, fun x' y' h => ?_⟩
  · obtain ⟨rfl, rfl, hc⟩ := trioLaw_cond h
    rw [hc]
    exact (measurePreserving_eval
      (μ := fun k => (transmit (Sum.elim x' y' k)).toMeasure) (Sum.inl j)).hasLaw
  · obtain ⟨rfl, rfl, hc⟩ := trioLaw_cond h
    rw [hc]
    exact (measurePreserving_eval
      (μ := fun k => (transmit (Sum.elim x' y' k)).toMeasure) (Sum.inr j)).hasLaw
  · obtain ⟨rfl, rfl, hc⟩ := trioLaw_cond h
    rw [hc]
    have hfam : (fun (k : Fin M ⊕ Fin M) (ω : Fin M ⊕ Fin M → Bool) =>
        Sum.elim (fun j => ω (Sum.inl j)) (fun j => ω (Sum.inr j)) k) = fun k ω => ω k := by
      funext k ω
      cases k <;> rfl
    rw [hfam]
    exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

-- The theorem on the canonical model of a trio of two heterozygous parents at one locus with
-- weight `1`: the child's count has mean `1` and variance `1/4 * (1 + 1) = 1/2`, and its
-- deviation from the mid-parent score has mean `0`.
example :
    ∫ ω, polygenicScore ![1] (fun j => (ω (Sum.inl j), ω (Sum.inr j)))
        ∂(trioLaw ![(true, false)] ![(true, false)]) = 1 ∧
      ∫ ω, (polygenicScore ![1] (fun j => (ω (Sum.inl j), ω (Sum.inr j))) -
        midParentScore ![1] ![(true, false)] ![(true, false)])
        ∂(trioLaw ![(true, false)] ![(true, false)]) = 0 ∧
      Var[fun ω => polygenicScore ![1] (fun j => (ω (Sum.inl j), ω (Sum.inr j))) -
        midParentScore ![1] ![(true, false)] ![(true, false)];
        trioLaw ![(true, false)] ![(true, false)]] = 1 / 2 := by
  set x : Fin 1 → Bool × Bool := ![(true, false)]
  obtain ⟨hm, hf, hi⟩ := trioLaw_hypotheses x x
  obtain ⟨h1, h2, h3⟩ := offspring_polygenicScore_mendelian_expectation (P := trioLaw x x) ![1]
    (gm := fun _ => x) (gf := fun _ => x) (Tm := fun ω j => ω (Sum.inl j))
    (Tf := fun ω j => ω (Sum.inr j)) measurable_const measurable_const
    (measurable_of_countable _) (measurable_of_countable _) hm hf
  have hne : trioLaw x x {_ω : Fin 1 ⊕ Fin 1 → Bool | x = x ∧ x = x} ≠ 0 := by simp
  have hc := (trioLaw_cond hne).2.2
  refine ⟨?_, h2, ?_⟩
  · rw [← hc, h1 x x hne]
    norm_num [x, midParentScore, polygenicScore, alleleCount]
  · rw [← hc, h3 x x hne (hi x x hne)]
    norm_num [x, alleleCount]

-- Without independence the mean still holds, and the variance formula need not: two heterozygous
-- parents at one locus of weight `1` who always transmit the same allele, a fair coin
-- (`T^m = T^f`). The child's count, `0` or `2`, has mean `1`, the mid-parent score, and variance
-- `1`, not the `1/4 * (1 + 1) = 1/2` of independent transmissions.
example :
    ∫ ω, polygenicScore ![1] (fun _ => (ω, ω)) ∂(transmit (true, false)).toMeasure = 1 ∧
      Var[fun ω => polygenicScore ![1] (fun _ => (ω, ω)) -
        midParentScore ![1] ![(true, false)] ![(true, false)];
        (transmit (true, false)).toMeasure] = 1 := by
  set x : Fin 1 → Bool × Bool := ![(true, false)]
  set P := (transmit (true, false)).toMeasure
  have hU : {_ω : Bool | x = x ∧ x = x} = Set.univ := Set.eq_univ_of_forall fun _ => ⟨rfl, rfl⟩
  have hlaw :
      HasLaw (fun ω : Bool => ω) (transmit (x 0)).toMeasure (P[|{_ω | x = x ∧ x = x}]) := by
    rw [hU, cond_univ]
    exact HasLaw.id
  obtain ⟨h1, -, -⟩ := offspring_polygenicScore_mendelian_expectation (P := P) ![1]
    (gm := fun _ => x) (gf := fun _ => x) (Tm := fun ω _ => ω) (Tf := fun ω _ => ω)
    measurable_const measurable_const (measurable_of_countable _) (measurable_of_countable _)
    (fun x' y' h j => by
      obtain rfl : x' = x := by by_contra hne; simp [Ne.symm hne] at h
      obtain rfl : y' = x := by by_contra hne; simp [Ne.symm hne] at h
      fin_cases j
      exact hlaw)
    (fun x' y' h j => by
      obtain rfl : x' = x := by by_contra hne; simp [Ne.symm hne] at h
      obtain rfl : y' = x := by by_contra hne; simp [Ne.symm hne] at h
      fin_cases j
      exact hlaw)
  have hne : P {_ω : Bool | x = x ∧ x = x} ≠ 0 := by
    rw [hU, measure_univ]
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · have h := h1 x x hne
    rw [hU, cond_univ] at h
    rw [h]
    norm_num [x, midParentScore, polygenicScore, alleleCount]
  · rw [variance_eq_integral (measurable_of_countable _).aemeasurable, PMF.integral_eq_sum,
      PMF.integral_eq_sum]
    simp only [Fintype.sum_bool, transmit_apply, smul_eq_mul]
    norm_num [x, midParentScore, polygenicScore, alleleCount]

end DomainsTest.Biology.StatisticalGenetics.PolygenicTransmission
