/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MonomialModelRetractions
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.Weight
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Monomial valuations on completion charts

Order the exponents first by real weight, then lexicographically to break ties. For
strictly positive weights and a nonzero series, Dickson's lemma gives a first supported
exponent, and in a product its coefficient cannot cancel.
Exponentiating the negative of its weight gives the prescribed multiplicative norm. The
chart embeds the stalk in the series ring, so this valuation extends to its fraction field.

Sources: Jonsson–Mustaţă, *Valuations and asymptotic invariants for sequences of ideals*,
Proposition 3.1, equation (3.1) (arXiv:1011.3699v3).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MonomialModelRetractions

open MvPowerSeries
open MathlibExt.AlgebraicGeometry.LogPairs
open MathlibExt.AlgebraicGeometry.CenteredValuationSections

variable {d : ℕ} {κ : Type} [Field κ] {w : Fin d → ℝ}

private def exponentKey (w : Fin d → ℝ) (a : Fin d →₀ ℕ) : ℝ ×ₗ Lex (Fin d →₀ ℕ) :=
  toLex (Finsupp.weight w a, toLex a)

private theorem exponentKey_add (a b : Fin d →₀ ℕ) :
    exponentKey w (a + b) = exponentKey w a + exponentKey w b := by
  change (Finsupp.weight w (a + b), toLex (a + b)) =
    (Finsupp.weight w a + Finsupp.weight w b, toLex a + toLex b)
  rw [map_add]; rfl

private theorem exponentKey_injective (w : Fin d → ℝ) : Function.Injective (exponentKey w) :=
  fun _ _ h => congrArg (fun t : ℝ ×ₗ Lex (Fin d →₀ ℕ) => ofLex (ofLex t).2) h

private theorem exponentKey_mono (hw : ∀ i, 0 < w i) : Monotone (exponentKey w) := by
  intro a b hab
  apply Prod.Lex.toLex_mono
  refine ⟨?_, Finsupp.toLex_monotone hab⟩
  simp only [Finsupp.weight_eq_sum, nsmul_eq_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hab i) (hw i).le

private def IsFirst (w : Fin d → ℝ) (f : MvPowerSeries (Fin d) κ) (a : Fin d →₀ ℕ) : Prop :=
  coeff a f ≠ 0 ∧ ∀ b, coeff b f ≠ 0 → exponentKey w a ≤ exponentKey w b

private theorem exists_first (hw : ∀ i, 0 < w i) {f : MvPowerSeries (Fin d) κ} (hf : f ≠ 0) :
    ∃ a, IsFirst w f a := by
  let : WellQuasiOrderedLE (Fin d →₀ ℕ) :=
    ⟨fun s => wellQuasiOrdered_le (α := Fin d → ℕ) (fun n => (s n : Fin d → ℕ))⟩
  let S := {a | coeff a f ≠ 0}
  have hS : S.Nonempty := (ne_zero_iff_exists_coeff_ne_zero f).mp hf
  have hW := ((Set.isPWO_of_wellQuasiOrderedLE S).image_of_monotone (exponentKey_mono hw)).isWF
  have hN := hS.image (exponentKey w)
  obtain ⟨a, ha, hkey⟩ := hW.min_mem hN
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hkey]
  exact hW.min_le hN ⟨b, hb, rfl⟩

private theorem first_mul {f g : MvPowerSeries (Fin d) κ} {a b : Fin d →₀ ℕ}
    (ha : IsFirst w f a) (hb : IsFirst w g b) : IsFirst w (f * g) (a + b) := by
  classical
  constructor
  · rw [coeff_mul, Finset.sum_eq_single_of_mem (a, b) (Finset.mem_antidiagonal.mpr rfl)]
    · exact mul_ne_zero ha.1 hb.1
    · rintro ⟨u, v⟩ huv hne
      by_contra hn
      obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hn
      have hsum := congrArg (exponentKey w) (Finset.mem_antidiagonal.mp huv)
      rw [exponentKey_add, exponentKey_add] at hsum
      rcases trichotomy_of_add_eq_add hsum with he | h | h
      · exact hne (Prod.ext (exponentKey_injective w he.1) (exponentKey_injective w he.2))
      · exact h.not_ge (ha.2 u hu)
      · exact h.not_ge (hb.2 v hv)
  · intro c hc
    obtain ⟨p, hp, hn⟩ : ∃ p ∈ Finset.antidiagonal c, coeff p.1 f * coeff p.2 g ≠ 0 := by
      by_contra! h
      exact hc ((coeff_mul c f g).trans (Finset.sum_eq_zero h))
    rw [← Finset.mem_antidiagonal.mp hp, exponentKey_add, exponentKey_add]
    exact add_le_add (ha.2 _ (left_ne_zero_of_mul hn)) (hb.2 _ (right_ne_zero_of_mul hn))

private def termValue (w : Fin d → ℝ) (a : Fin d →₀ ℕ) : NNReal :=
  Real.toNNReal (Real.exp (-Finsupp.weight w a))

private theorem prod_eq_termValue (a : Fin d →₀ ℕ) :
    ∏ i, Real.toNNReal (Real.exp (-w i)) ^ a i = termValue w a := by
  apply NNReal.eq
  unfold termValue
  rw [NNReal.coe_prod, Real.coe_toNNReal _ (Real.exp_pos _).le, Finsupp.weight_eq_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le, nsmul_eq_mul, ← mul_neg,
    Real.exp_nat_mul]

private theorem termValue_anti {a b : Fin d →₀ ℕ} (h : exponentKey w a ≤ exponentKey w b) :
    termValue w b ≤ termValue w a :=
  Real.toNNReal_mono (Real.exp_le_exp.mpr (neg_le_neg (Prod.Lex.monotone_fst _ _ h)))

private theorem norm_eq_of_first {f : MvPowerSeries (Fin d) κ} {a : Fin d →₀ ℕ}
    (h : IsFirst w f a) : monomialNorm w f = termValue w a := by
  unfold monomialNorm
  simp_rw [prod_eq_termValue]
  have hm : termValue w a ∈ {q | ∃ b, coeff b f ≠ 0 ∧ q = termValue w b} := ⟨a, h.1, rfl⟩
  exact (show IsGreatest _ (termValue w a) from
    ⟨hm, fun _ ⟨b, hb, e⟩ => e ▸ termValue_anti (h.2 b hb)⟩).isLUB.csSup_eq ⟨_, hm⟩

private theorem norm_zero : monomialNorm w (0 : MvPowerSeries (Fin d) κ) = 0 := by
  simp [monomialNorm]

private theorem norm_le_one (hw : ∀ i, 0 < w i) (f : MvPowerSeries (Fin d) κ) :
    monomialNorm w f ≤ 1 := by
  apply csSup_le'
  rintro _ ⟨a, -, rfl⟩
  apply Finset.prod_le_one
  intro i _
  have h : (Real.exp (-w i)).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw i).le))
  exact pow_le_one₀ zero_le h

private theorem termValue_le_norm (hw : ∀ i, 0 < w i) {f : MvPowerSeries (Fin d) κ}
    {a : Fin d →₀ ℕ} (ha : coeff a f ≠ 0) : termValue w a ≤ monomialNorm w f := by
  obtain ⟨b, hb⟩ := exists_first hw (show f ≠ 0 by rintro rfl; simp at ha)
  rw [norm_eq_of_first hb]
  exact termValue_anti (hb.2 a ha)

private theorem norm_eq_one_of_constant (hw : ∀ i, 0 < w i) {f : MvPowerSeries (Fin d) κ}
    (hf : constantCoeff f ≠ 0) : monomialNorm w f = 1 := by
  apply le_antisymm (norm_le_one hw f)
  simpa [termValue] using termValue_le_norm hw (a := 0) (f := f) hf

private theorem norm_lt_one_of_constant (hw : ∀ i, 0 < w i) {f : MvPowerSeries (Fin d) κ}
    (hf : constantCoeff f = 0) : monomialNorm w f < 1 := by
  by_cases h : f = 0
  · simp [h, norm_zero]
  obtain ⟨a, ha⟩ := exists_first hw h
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha.1 hf
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha₀
  have hpos := (hw i).trans_le (Finsupp.le_weight_of_ne_zero (fun j => (hw j).le)
    (Finsupp.mem_support_iff.mp hi))
  rw [norm_eq_of_first ha]
  exact_mod_cast (show (termValue w a : ℝ) < 1 by
    simpa [termValue, Real.coe_toNNReal, (Real.exp_pos _).le] using
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))

private def seriesValuation (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    Valuation (MvPowerSeries (Fin d) κ) NNReal where
  toFun := monomialNorm w
  map_zero' := norm_zero
  map_one' := norm_eq_one_of_constant hw (by simp)
  map_mul' f g := by
    obtain rfl | hf := eq_or_ne f 0
    · simp [norm_zero]
    obtain rfl | hg := eq_or_ne g 0
    · simp [norm_zero]
    obtain ⟨a, ha⟩ := exists_first hw hf
    obtain ⟨b, hb⟩ := exists_first hw hg
    rw [norm_eq_of_first (first_mul ha hb), norm_eq_of_first ha, norm_eq_of_first hb]
    simp only [termValue, map_add, neg_add_rev, Real.exp_add, Real.toNNReal_mul (Real.exp_pos _).le]
    exact mul_comm _ _
  map_add_le_max' f g := by
    apply csSup_le'
    rintro _ ⟨a, ha, rfl⟩
    rw [prod_eq_termValue]
    by_cases hf : coeff a f = 0
    · exact le_max_of_le_right (termValue_le_norm hw (by simpa [map_add, hf] using ha))
    · exact le_max_of_le_left (termValue_le_norm hw hf)

/-- Geometric realization of the supported-monomial formula in the actual function field. -/
def monomialRetraction
    {k : Type} [Field k] {n : ℕ} (V : NormalVariety k n) (x : V.X.left)
    (C : CompletionChart V x) (w : Fin C.dimension → ℝ) (hw : ∀ i, 0 < w i) :
    MonomialRetraction C w := by
  let v : Valuation (LocalRing V x) NNReal := (seriesValuation w hw).comap C.expansion
  have hs : nonZeroDivisors (LocalRing V x) ≤ v.supp.primeCompl := by
    intro a ha
    change monomialNorm w (C.expansion a) ≠ 0
    have hn := C.injective.ne (nonZeroDivisors.ne_zero ha)
    obtain ⟨b, hb⟩ := exists_first hw (show C.expansion a ≠ 0 by simpa using hn)
    rw [norm_eq_of_first hb]
    exact (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne'
  let vf := v.extendToLocalization hs (FunctionField V)
  have hlocal (a : LocalRing V x) :
      vf (localToField V x a) = monomialNorm w (C.expansion a) :=
    v.extendToLocalization_apply_map_apply hs (FunctionField V) a
  refine ⟨⟨vf, x, ?_, fun a => (hlocal a).le.trans (norm_le_one hw _), ?_⟩, rfl, hlocal⟩
  · intro a ha
    let := localAlgebra V x
    let := fractionAlgebra V
    have he : localToField V x (localScalar V x a) = fractionScalar V a :=
      (localToField V x).commutes a
    rw [← he, hlocal]
    apply norm_eq_one_of_constant hw
    rw [C.residue]
    exact (map_ne_zero ((IsLocalRing.residue _).comp (localScalar V x))).mpr ha
  · intro a ha
    rw [hlocal]
    apply norm_lt_one_of_constant hw
    rw [C.residue]
    exact (IsLocalRing.residue_eq_zero_iff a).mpr ha

end MathlibExt.AlgebraicGeometry.MonomialModelRetractions
