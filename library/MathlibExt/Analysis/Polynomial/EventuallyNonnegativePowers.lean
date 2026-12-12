/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Eventual nonnegativity of polynomial powers

A nonconstant real polynomial has nonnegative coefficients in all sufficiently high powers
if and only if it has the form `X ^ k * g.comp (X ^ l)`, where `g` is strongly positive
and satisfies the two-sided positive covering property. The case `l = 0` allows positive
monomials.

The proof is copied from a prior formalization of Michelen and Sahasrabudhe's paper
*A Characterization of Polynomials Whose High Powers Have Non-negative Coefficients*
(arXiv:1910.06890v3), `FormalizedPapers/Analysis/MichelenSahasrabudhe/EventualNonnegativity/Classification.lean`.
The producer of the supplied Lean proof is unverified.
-/

namespace Polynomial

open Filter
open scoped BigOperators

/-- Every coefficient of every sufficiently high natural power is nonnegative.
The threshold is uniform in the coefficient index, including indices outside the support. -/
@[expose] public def EventuallyPowCoeffNonneg (f : ℝ[X]) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, 0 ≤ (f ^ m).coeff n

/-- A nonzero polynomial is strongly positive on complex circles if, on each circle centered
at zero, its value at the nonnegative real point strictly exceeds its evaluation norm at
every other point. This is equation (1) of Michelen and Sahasrabudhe. -/
@[expose] public def StronglyPositiveOnCircles (f : ℝ[X]) : Prop :=
  f ≠ 0 ∧ ∀ z : ℂ, (z.im ≠ 0 ∨ z.re < 0) →
    ‖f.eval₂ Complex.ofRealHom z‖ < f.eval ‖z‖

/-- Every negative coefficient index lies in the `natDegree`-fold sumset of positive indices.
This is the combinatorial part of Definition 2; endpoint positivity is supplied by `PositiveCoeffCover`. -/
@[expose] public def OneSidedPositiveCoeffCover (f : ℝ[X]) : Prop :=
  ∀ n : ℕ, f.coeff n < 0 →
    ∃ s : Fin f.natDegree → ℕ,
      (∀ i, 0 < f.coeff (s i)) ∧ ∑ i, s i = n

/-- Definition 2: positive constant and leading coefficients, with positive covering
for both the polynomial and its canonical reciprocal polynomial. -/
@[expose] public def PositiveCoeffCover (f : ℝ[X]) : Prop :=
  0 < f.coeff 0 ∧ 0 < f.leadingCoeff ∧
    OneSidedPositiveCoeffCover f ∧ OneSidedPositiveCoeffCover f.reverse

private lemma coeffNonnegative_mul {f g : ℝ[X]}
    (hf : ∀ n, 0 ≤ f.coeff n) (hg : ∀ n, 0 ≤ g.coeff n) :
    ∀ n, 0 ≤ (f * g).coeff n := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i.1) (hg i.2)

private lemma coeffNonnegative_pow {f : ℝ[X]} (hf : ∀ n, 0 ≤ f.coeff n) :
    ∀ m n : ℕ, 0 ≤ (f ^ m).coeff n := by
  intro m
  induction m with
  | zero =>
      intro n
      simp only [pow_zero, coeff_one]
      split_ifs <;> positivity
  | succ m ih =>
      rw [pow_succ]
      exact coeffNonnegative_mul ih hf

/-- A polynomial with nonnegative coefficients has nonnegative coefficients in all sufficiently
high powers, in the sense of `EventuallyPowCoeffNonneg` (here, in fact, in every power). -/
public lemma eventuallyPowCoeffNonneg_of_coeff_nonneg {f : ℝ[X]} (hf : ∀ n, 0 ≤ f.coeff n) :
    EventuallyPowCoeffNonneg f := by
  exact ⟨0, fun m _ => coeffNonnegative_pow hf m⟩

private lemma eventuallyNonnegative_X_pow_mul_iff (k : ℕ) (g : ℝ[X]) :
    EventuallyPowCoeffNonneg (X ^ k * g) ↔ EventuallyPowCoeffNonneg g := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun m hm n => ?_⟩
    have h := hM m hm (n + k * m)
    simpa only [mul_pow, ← pow_mul, coeff_X_pow_mul] using h
  · rintro ⟨M, hM⟩
    refine ⟨M, fun m hm n => ?_⟩
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
    split_ifs
    · exact hM m hm _
    · exact le_rfl

private lemma eventuallyNonnegative_expand_iff {l : ℕ} (hl : 0 < l) (g : ℝ[X]) :
    EventuallyPowCoeffNonneg (g.comp (X ^ l)) ↔ EventuallyPowCoeffNonneg g := by
  change EventuallyPowCoeffNonneg (expand ℝ l g) ↔ EventuallyPowCoeffNonneg g
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun m hm n => ?_⟩
    have h := hM m hm (n * l)
    simpa only [← map_pow, coeff_expand_mul hl] using h
  · rintro ⟨M, hM⟩
    refine ⟨M, fun m hm n => ?_⟩
    rw [← map_pow, coeff_expand hl]
    split_ifs
    · exact hM m hm _
    · exact le_rfl

private lemma stronglyPositive_eval_pos {f : ℝ[X]} (hf : StronglyPositiveOnCircles f)
    {r : ℝ} (hr : 0 < r) : 0 < f.eval r := by
  have h := hf.2 (-(r : ℂ)) (Or.inr (by simpa using neg_neg_of_pos hr))
  simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using
    (norm_nonneg _).trans_lt h

private lemma eventuallyNonnegative_reverse {f : ℝ[X]} (hf : EventuallyPowCoeffNonneg f) :
    EventuallyPowCoeffNonneg f.reverse := by
  have hp (m : ℕ) : (f ^ m).reverse = f.reverse ^ m := by
    induction m with
    | zero => simp only [pow_zero]; exact reverse_C 1
    | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, fun m hm n => ?_⟩
  rw [← hp, coeff_reverse]
  exact hM m hm _

private lemma eventuallyNonnegative_eval_nonneg {f : ℝ[X]} (hf : EventuallyPowCoeffNonneg f)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f.eval r := by
  obtain ⟨M, hM⟩ := hf
  have he : 0 ≤ (f ^ (2 * M + 1)).eval r := by
    rw [eval_eq_sum, Polynomial.sum]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (hM _ (by omega) n) (pow_nonneg hr _)
  rw [eval_pow] at he
  exact (Odd.pow_nonneg_iff (by exact ⟨M, rfl⟩)).mp he

private lemma eventuallyNonnegative_coeff_zero_nonneg {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) : 0 ≤ f.coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact eventuallyNonnegative_eval_nonneg hf le_rfl

private lemma eventuallyNonnegative_leadingCoeff_nonneg {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) : 0 ≤ f.leadingCoeff := by
  simpa using eventuallyNonnegative_coeff_zero_nonneg (eventuallyNonnegative_reverse hf)

private lemma cover_of_mem_positive_closure {f : ℝ[X]} (h0 : 0 < f.coeff 0)
    {n : ℕ} (hn : n ≤ f.natDegree)
    (h : n ∈ AddSubmonoid.closure {j : ℕ | 0 < f.coeff j}) :
    ∃ s : Fin f.natDegree → ℕ,
      (∀ i, 0 < f.coeff (s i)) ∧ ∑ i, s i = n := by
  obtain ⟨l, hl, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure h
  let t := l.filter (fun j => j ≠ 0)
  have ht : ∀ j ∈ t, 0 < f.coeff j := by
    intro j hj
    exact hl j (List.mem_of_mem_filter hj)
  have htsum : t.sum = n := by
    have he : ∀ l : List ℕ, (l.filter (fun j => j ≠ 0)).sum = l.sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
          by_cases ha : a = 0
          · simpa [ha] using ih
          · simpa [ha] using congrArg (a + ·) ih
    exact (he l).trans hsum
  have htlen : t.length ≤ f.natDegree := by
    apply le_trans (List.length_le_sum_of_one_le t ?_)
    · rw [htsum]
      exact hn
    · intro j hj
      have hj0 := (List.mem_filter.mp hj).2
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at hj0
      omega
  let u := t ++ List.replicate (f.natDegree - t.length) 0
  have hulen : u.length = f.natDegree := by
    simp [u, Nat.add_sub_of_le htlen]
  have husum : u.sum = n := by simp [u, htsum]
  let s : Fin f.natDegree → ℕ := fun i => u.get (Fin.cast hulen.symm i)
  refine ⟨s, ?_, ?_⟩
  · intro i
    have hi : s i ∈ u := List.get_mem _ _
    rcases List.mem_append.mp hi with hi | hi
    · exact ht _ hi
    · have : s i = 0 := (List.mem_replicate.mp hi).2
      simpa only [this] using h0
  · have hs : List.ofFn s = u := by
      apply List.ext_getElem
      · simp [hulen]
      · intro i hi hj
        simp [s]
    rw [← List.sum_ofFn, hs, husum]

/-- With positive constant coefficient, the finite sumset definition is equivalent
to membership in the additive submonoid generated by the positive coefficient indices. -/
public lemma oneSidedPositiveCoeffCover_iff_mem_closure {f : ℝ[X]} (h0 : 0 < f.coeff 0) :
    OneSidedPositiveCoeffCover f ↔
      ∀ n, f.coeff n < 0 → n ∈ AddSubmonoid.closure {j : ℕ | 0 < f.coeff j} := by
  constructor
  · intro h n hn
    obtain ⟨s, hs, hsum⟩ := h n hn
    rw [← hsum]
    apply AddSubmonoid.sum_mem
    intro i _
    exact AddSubmonoid.subset_closure (hs i)
  · intro h n hn
    exact cover_of_mem_positive_closure h0 (le_natDegree_of_ne_zero hn.ne) (h n hn)

private lemma coeff_pow_zero (f : ℝ[X]) (m : ℕ) : (f ^ m).coeff 0 = f.coeff 0 ^ m :=
  (constantCoeff (R := ℝ)).map_pow f m

private lemma coeff_pow_mem_addSubmonoid {f : ℝ[X]} {S : AddSubmonoid ℕ} {b : ℕ}
    (hf : ∀ i < b, f.coeff i ≠ 0 → i ∈ S) :
    ∀ m i, i < b → (f ^ m).coeff i ≠ 0 → i ∈ S := by
  intro m
  induction m with
  | zero =>
      intro i hi h
      by_cases hi0 : i = 0
      · simpa only [hi0] using S.zero_mem
      · simp only [pow_zero, coeff_one, ite_eq_right hi0, ne_eq, not_true_eq_false] at h
  | succ m ih =>
      intro i hi hn
      rw [pow_succ, coeff_mul] at hn
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      have he : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
      rw [← he]
      exact S.add_mem (ih _ (by omega) (left_ne_zero_of_mul hp0))
        (hf _ (by omega) (right_ne_zero_of_mul hp0))

private lemma coeff_pow_at_first_uncovered {f : ℝ[X]} {S : AddSubmonoid ℕ} {b : ℕ}
    (hb : b ∉ S) (hf : ∀ i < b, f.coeff i ≠ 0 → i ∈ S) :
    ∀ m : ℕ, (f ^ (m + 1)).coeff b = ((m : ℝ) + 1) * f.coeff 0 ^ m * f.coeff b := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ S.zero_mem)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ, coeff_mul]
      rw [← Finset.add_sum_erase _ _
        (show (0, b) ∈ Finset.antidiagonal b from Finset.mem_antidiagonal.mpr (zero_add b))]
      rw [Finset.sum_eq_single (b, 0)]
      · simp only [coeff_pow_zero, ih, Nat.cast_add, Nat.cast_one]
        ring
      · intro p hp hpb
        have hpi : p ∈ Finset.antidiagonal b := (Finset.mem_erase.mp hp).2
        have hp0 : p ≠ (0, b) := (Finset.mem_erase.mp hp).1
        have hsum : p.1 + p.2 = b := Finset.mem_antidiagonal.mp hpi
        have hplt : p.1 < b ∧ p.2 < b := by
          have : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
            constructor
            · intro he
              apply hp0
              apply Prod.ext <;> omega
            · intro he
              apply hpb
              apply Prod.ext <;> omega
          omega
        by_contra hm
        exact hb (hsum ▸ S.add_mem
          (coeff_pow_mem_addSubmonoid hf (m + 1) p.1 hplt.1 (left_ne_zero_of_mul hm))
          (hf p.2 hplt.2 (right_ne_zero_of_mul hm)))
      · intro hnot
        exfalso
        apply hnot
        simp [Finset.mem_antidiagonal, hb0]

private lemma eventuallyNonnegative_oneSidedPositiveCover {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) (h0 : 0 < f.coeff 0) :
    OneSidedPositiveCoeffCover f := by
  classical
  apply (oneSidedPositiveCoeffCover_iff_mem_closure h0).mpr
  by_contra h
  push Not at h
  let S := AddSubmonoid.closure {j : ℕ | 0 < f.coeff j}
  have hex : ∃ n, f.coeff n < 0 ∧ n ∉ S := h
  let b := Nat.find hex
  have hb : f.coeff b < 0 ∧ b ∉ S := Nat.find_spec hex
  have hpre : ∀ i < b, f.coeff i ≠ 0 → i ∈ S := by
    intro i hi hci
    rcases lt_or_gt_of_ne hci with hneg | hpos
    · by_contra hn
      exact Nat.find_min hex hi ⟨hneg, hn⟩
    · exact AddSubmonoid.subset_closure hpos
  obtain ⟨M, hM⟩ := hf
  have he := coeff_pow_at_first_uncovered hb.2 hpre M
  have hnonneg := hM (M + 1) (Nat.le_succ M) b
  rw [he] at hnonneg
  have hpos : 0 < ((M : ℝ) + 1) * f.coeff 0 ^ M :=
    mul_pos (by positivity) (pow_pos h0 M)
  exact (not_lt_of_ge hnonneg) (mul_neg_of_pos_of_neg hpos hb.1)

private lemma eventuallyNonnegative_positiveCover {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) (h0 : f.coeff 0 ≠ 0) : PositiveCoeffCover f := by
  have hpos : 0 < f.coeff 0 :=
    lt_of_le_of_ne (eventuallyNonnegative_coeff_zero_nonneg hf) h0.symm
  have hne : f ≠ 0 := by intro h; apply h0; simp [h]
  have hlead : 0 < f.leadingCoeff :=
    lt_of_le_of_ne (eventuallyNonnegative_leadingCoeff_nonneg hf)
      (leadingCoeff_ne_zero.mpr hne).symm
  exact ⟨hpos, hlead, eventuallyNonnegative_oneSidedPositiveCover hf hpos,
    eventuallyNonnegative_oneSidedPositiveCover (eventuallyNonnegative_reverse hf)
      (by simpa using hlead)⟩

private lemma complex_eq_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have hz : z.im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re z
    rw [h, sub_self] at hs
    exact (sq_eq_zero_iff.mp hs.symm)
  exact Complex.ext h (by simpa using hz)

private lemma norm_add_positive_real_eq {a B : ℝ} {z : ℂ} (ha : 0 < a)
    (hB : ‖z‖ ≤ B) (he : ‖(a : ℂ) + z‖ = a + B) : z.re = B := by
  have hBn : 0 ≤ B := (norm_nonneg z).trans hB
  have hsq : ‖(a : ℂ) + z‖ ^ 2 = a ^ 2 + 2 * a * z.re + ‖z‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, zero_add]
    ring
  have hsqB : ‖z‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hB 2
  have hre : z.re ≤ B := (Complex.re_le_norm z).trans hB
  rw [he] at hsq
  nlinarith

private lemma complex_sum_eq_norm_forces_re {ι : Type*}
    (s : Finset ι) (t : ι → ℂ) {a : ι} (ha : a ∈ s)
    (hat : 0 < (t a).re) (hai : (t a).im = 0)
    (he : ‖∑ i ∈ s, t i‖ = ∑ i ∈ s, ‖t i‖) :
    ∀ i ∈ s, (t i).re = ‖t i‖ := by
  classical
  have hta : t a = ((t a).re : ℂ) := Complex.ext rfl (by simpa using hai)
  have hnorm : ‖t a‖ = (t a).re := by rw [hta, Complex.norm_of_nonneg hat.le]; rfl
  have he' : ‖((t a).re : ℂ) + ∑ i ∈ s.erase a, t i‖ =
      (t a).re + ∑ i ∈ s.erase a, ‖t i‖ := by
    rw [← hta, Finset.add_sum_erase _ _ ha, ← hnorm,
      Finset.add_sum_erase _ (fun i => ‖t i‖) ha]
    exact he
  have hw := norm_add_positive_real_eq hat (norm_sum_le (s.erase a) t) he'
  have hsum : ∑ i ∈ s, (t i).re = ∑ i ∈ s, ‖t i‖ := by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ (fun i => ‖t i‖) ha]
    rw [hnorm]
    congr 1
    simpa only [Complex.re_sum] using hw
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => Complex.re_le_norm (t i))).mp hsum

private lemma eval_norm_le_of_coeff_nonneg {f : ℝ[X]} (hf : ∀ n, 0 ≤ f.coeff n) (z : ℂ) :
    ‖f.eval₂ Complex.ofRealHom z‖ ≤ f.eval ‖z‖ := by
  rw [eval₂_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum]
  calc
    ‖∑ i ∈ f.support, Complex.ofRealHom (f.coeff i) * z ^ i‖ ≤
        ∑ i ∈ f.support, ‖Complex.ofRealHom (f.coeff i) * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ f.support, f.coeff i * ‖z‖ ^ i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.ofRealHom_eq_coe, norm_mul, Complex.norm_of_nonneg (hf i), norm_pow]

private lemma coeff_phase_of_eval_norm_eq {f : ℝ[X]} (hf : ∀ n, 0 ≤ f.coeff n)
    (h0 : 0 < f.coeff 0) {z : ℂ} (hz : z ≠ 0)
    (he : ‖f.eval₂ Complex.ofRealHom z‖ = f.eval ‖z‖) :
    ∀ i, f.coeff i ≠ 0 → (z / (‖z‖ : ℂ)) ^ i = 1 := by
  classical
  have h00 : 0 ∈ f.support := mem_support_iff.mpr h0.ne'
  let t : ℕ → ℂ := fun i => (f.coeff i : ℂ) * z ^ i
  have hta : 0 < (t 0).re := by simpa [t] using h0
  have hti : (t 0).im = 0 := by simp [t]
  have hnorm : ‖∑ i ∈ f.support, t i‖ = ∑ i ∈ f.support, ‖t i‖ := by
    have hsum : ∑ i ∈ f.support, ‖t i‖ = f.eval ‖z‖ := by
      rw [eval_eq_sum, Polynomial.sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [t, norm_mul, Complex.norm_of_nonneg (hf i), norm_pow]
    rw [hsum]
    simpa only [t, eval₂_eq_sum, Polynomial.sum, Complex.ofRealHom_eq_coe] using he
  have hterms := complex_sum_eq_norm_forces_re f.support t h00 hta hti hnorm
  intro i hi
  have ht := complex_eq_of_re_eq_norm (hterms i (mem_support_iff.mpr hi))
  have hcf : (f.coeff i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
  have hpow : z ^ i = (‖z‖ : ℂ) ^ i := by
    apply mul_left_cancel₀ hcf
    simpa only [t, norm_mul, Complex.norm_of_nonneg (hf i), norm_pow,
      Complex.ofReal_mul, Complex.ofReal_pow] using ht
  rw [div_pow, hpow, div_self]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma eventuallyNonnegative_eval_norm_le {f : ℝ[X]} (hf : EventuallyPowCoeffNonneg f) (z : ℂ) :
    ‖f.eval₂ Complex.ofRealHom z‖ ≤ f.eval ‖z‖ := by
  obtain ⟨M, hM⟩ := hf
  have he := eval_norm_le_of_coeff_nonneg (hM (2 * M + 1) (by omega)) z
  rw [eval₂_pow, norm_pow, eval_pow] at he
  exact (Odd.pow_le_pow (show Odd (2 * M + 1) from ⟨M, rfl⟩)).mp he

private lemma coeff_comp_scale (p : ℂ[X]) (u : ℂ) (i : ℕ) :
    (p.comp (C u * X)).coeff i = p.coeff i * u ^ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, add_mul]
  | monomial n a =>
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        C_mul_X_pow_eq_monomial]
      by_cases h : i = n
      · simp [h]
      · simp [coeff_monomial, Ne.symm h]

private lemma eq_of_consecutive_powers_eq {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} {m : ℕ} (hb : b ≠ 0) (h : a ^ m = b ^ m)
    (h' : a ^ (m + 1) = b ^ (m + 1)) : a = b := by
  rw [pow_succ, pow_succ, h] at h'
  exact mul_left_cancel₀ (pow_ne_zero m hb) h'

private lemma eventuallyNonnegative_phase {f : ℝ[X]} (hf : EventuallyPowCoeffNonneg f)
    (h0 : 0 < f.coeff 0) {z : ℂ} (hz : z ≠ 0)
    (he : ‖f.eval₂ Complex.ofRealHom z‖ = f.eval ‖z‖) :
    ∀ i, f.coeff i ≠ 0 → (z / (‖z‖ : ℂ)) ^ i = 1 := by
  classical
  obtain ⟨M, hM⟩ := hf
  let u : ℂ := z / (‖z‖ : ℂ)
  let p : ℂ[X] := f.map Complex.ofRealHom
  have hpow (m : ℕ) (hm : M ≤ m) : (p.comp (C u * X)) ^ m = p ^ m := by
    have hev : ‖(f ^ m).eval₂ Complex.ofRealHom z‖ = (f ^ m).eval ‖z‖ := by
      rw [eval₂_pow, norm_pow, eval_pow, he]
    have hzero : 0 < (f ^ m).coeff 0 := by rw [coeff_pow_zero]; exact pow_pos h0 m
    have hi := coeff_phase_of_eval_norm_eq (hM m hm) hzero hz hev
    rw [← pow_comp]
    ext i
    rw [coeff_comp_scale]
    have hc : (p ^ m).coeff i = ((f ^ m).coeff i : ℂ) := by
      simp only [p, ← Polynomial.map_pow, coeff_map, Complex.ofRealHom_eq_coe]
    rw [hc]
    by_cases hci : (f ^ m).coeff i = 0
    · simp [hci]
    · rw [show u ^ i = 1 from hi i hci, mul_one]
  have hp0 : p ≠ 0 := by
    intro hp
    have : (f.coeff 0 : ℂ) = 0 := by
      simpa only [p, coeff_map, Complex.ofRealHom_eq_coe, coeff_zero] using congrArg (fun q => q.coeff 0) hp
    exact h0.ne' (Complex.ofReal_eq_zero.mp this)
  have hp : p.comp (C u * X) = p :=
    eq_of_consecutive_powers_eq hp0 (hpow M le_rfl) (hpow (M + 1) (Nat.le_succ M))
  intro i hi
  have hc := congrArg (fun q : ℂ[X] => q.coeff i) hp
  rw [coeff_comp_scale] at hc
  have hci : p.coeff i ≠ 0 := by
    simpa only [p, coeff_map, Complex.ofRealHom_eq_coe, ne_eq, Complex.ofReal_eq_zero] using hi
  exact (mul_eq_left₀ hci).mp hc

private lemma eq_expand_contract_of_support_dvd {f : ℝ[X]} {l : ℕ} (hl : 0 < l)
    (hf : ∀ i, f.coeff i ≠ 0 → l ∣ i) : expand ℝ l (contract l f) = f := by
  ext i
  rw [coeff_expand hl]
  split_ifs with hi
  · rw [coeff_contract hl.ne', Nat.div_mul_cancel hi]
  · have hc : f.coeff i = 0 := by by_contra hc; exact hi (hf i hc)
    exact hc.symm

private lemma stronglyPositive_of_eventuallyNonnegative_indecomposable {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) (h0 : 0 < f.coeff 0)
    (hind : ∀ (l : ℕ) (g : ℝ[X]), 2 ≤ l → f ≠ g.comp (X ^ l)) :
    StronglyPositiveOnCircles f := by
  classical
  have hf0 : f ≠ 0 := by intro h; simp [h] at h0
  refine ⟨hf0, ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hle := eventuallyNonnegative_eval_norm_le hf z
  apply lt_of_le_of_ne hle
  intro he
  have hphase := eventuallyNonnegative_phase hf h0 hz0 he
  let u := z / (‖z‖ : ℂ)
  have hu1 : u ≠ 1 := by
    intro hu
    have hzreal : z = (‖z‖ : ℂ) := (div_eq_one_iff_eq
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))).mp hu
    rcases hz with hzi | hzr
    · apply hzi
      rw [hzreal]
      rfl
    · rw [hzreal, Complex.ofReal_re] at hzr
      exact not_lt_of_ge (norm_nonneg z) hzr
  have hd : 0 < f.natDegree := by
    by_contra hd
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hd)
    exact hind 2 (C (f.coeff 0)) le_rfl (by simpa only [C_comp] using hc)
  have hcd : f.coeff f.natDegree ≠ 0 := by
    simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr hf0)
  have huFin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨f.natDegree, hd, hphase _ hcd⟩
  have horder : 2 ≤ orderOf u := by
    have hp := huFin.orderOf_pos
    have hn : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu1
    omega
  apply hind (orderOf u) (contract (orderOf u) f) horder
  exact (eq_expand_contract_of_support_dvd huFin.orderOf_pos
    (fun i hi => orderOf_dvd_of_pow_eq_one (hphase i hi))).symm

private lemma exists_indecomposable_expand (f : ℝ[X]) (h0 : f.coeff 0 ≠ 0)
    (hd : 0 < f.natDegree) :
    ∃ (l : ℕ) (g : ℝ[X]), 0 < l ∧ f = g.comp (X ^ l) ∧
      g.coeff 0 ≠ 0 ∧
      (∀ (q : ℕ) (h : ℝ[X]), 2 ≤ q → g ≠ h.comp (X ^ q)) := by
  classical
  generalize hN : f.natDegree = N at *
  induction N using Nat.strong_induction_on generalizing f with
  | ind N ih =>
      by_cases hind : ∀ (q : ℕ) (h : ℝ[X]), 2 ≤ q → f ≠ h.comp (X ^ q)
      · exact ⟨1, f, zero_lt_one, by simp, h0, hind⟩
      · push Not at hind
        obtain ⟨q, h, hq, hfh⟩ := hind
        have hq0 : 0 < q := by omega
        have hn : h.natDegree * q = N := by
          rw [← hN, hfh, ← expand_eq_comp_X_pow, natDegree_expand]
        have hh0 : h.coeff 0 ≠ 0 := by
          have hc : f.coeff 0 = h.coeff 0 := by
            rw [hfh, ← expand_eq_comp_X_pow, coeff_expand hq0]
            simp
          rwa [hc] at h0
        have hhd : 0 < h.natDegree := by nlinarith
        have hlt : h.natDegree < N := by nlinarith
        obtain ⟨l, g, hl, hlg, hg0, hgi⟩ := ih h.natDegree hlt h hh0 rfl hhd
        refine ⟨q * l, g, Nat.mul_pos hq0 hl, ?_, hg0, hgi⟩
        rw [hfh, hlg, comp_assoc, X_pow_comp, ← pow_mul]

private lemma exists_monomial_factor (f : ℝ[X]) (hf : f ≠ 0) :
    ∃ k : ℕ, ∃ g : ℝ[X], f = X ^ k * g ∧ g.coeff 0 ≠ 0 := by
  have hdvd : X ^ f.natTrailingDegree ∣ f :=
    X_pow_dvd_iff.mpr fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨g, hg⟩ := hdvd
  refine ⟨f.natTrailingDegree, g, hg, ?_⟩
  have hc : f.coeff f.natTrailingDegree = g.coeff 0 := by
    nth_rw 1 [hg]
    simpa only [zero_add] using coeff_X_pow_mul g f.natTrailingDegree 0
  rw [← hc]
  exact coeff_natTrailingDegree_ne_zero.mpr hf

private lemma eventuallyNonnegative_classification_forward {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) (hf0 : f ≠ 0) :
    (∃ (k : ℕ) (a : ℝ), 0 < a ∧ f = C a * X ^ k) ∨
      ∃ (k l : ℕ) (g : ℝ[X]), 0 < l ∧ f = X ^ k * g.comp (X ^ l) ∧
        StronglyPositiveOnCircles g ∧ PositiveCoeffCover g := by
  obtain ⟨k, h, hfh, hh0⟩ := exists_monomial_factor f hf0
  have hhe : EventuallyPowCoeffNonneg h :=
    (eventuallyNonnegative_X_pow_mul_iff k h).mp (hfh ▸ hf)
  have hhpos : 0 < h.coeff 0 :=
    lt_of_le_of_ne (eventuallyNonnegative_coeff_zero_nonneg hhe) hh0.symm
  by_cases hd : h.natDegree = 0
  · left
    refine ⟨k, h.coeff 0, hhpos, ?_⟩
    rw [hfh, eq_C_of_natDegree_eq_zero hd, mul_comm]
    simp only [coeff_C_zero]
  · right
    obtain ⟨l, g, hl, hhg, hg0, hgi⟩ := exists_indecomposable_expand h hh0 (Nat.pos_of_ne_zero hd)
    have hge : EventuallyPowCoeffNonneg g :=
      (eventuallyNonnegative_expand_iff hl g).mp (hhg ▸ hhe)
    have hgpos : 0 < g.coeff 0 :=
      lt_of_le_of_ne (eventuallyNonnegative_coeff_zero_nonneg hge) hg0.symm
    exact ⟨k, l, g, hl, by rw [hfh, hhg],
      stronglyPositive_of_eventuallyNonnegative_indecomposable hge hgpos hgi,
      eventuallyNonnegative_positiveCover hge hg0⟩

private lemma oneSidedPositiveCover_C_mul_iff (f : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    OneSidedPositiveCoeffCover (C a * f) ↔ OneSidedPositiveCoeffCover f := by
  have hd : (C a * f).natDegree = f.natDegree := natDegree_C_mul ha.ne'
  unfold OneSidedPositiveCoeffCover
  rw [hd]
  simp only [coeff_C_mul, mul_neg_iff, ha, not_lt_of_ge ha.le, true_and, false_and,
    or_false, mul_pos_iff_of_pos_left ha]

/-- A linear polynomial with positive constant and linear coefficients
is strongly positive on complex circles. -/
public lemma stronglyPositiveOnCircles_C_add_C_mul_X {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StronglyPositiveOnCircles (C a + C b * X) := by
  have h0 : (C a + C b * X : ℝ[X]).coeff 0 = a := by simp
  refine ⟨fun h => ha.ne' (by simpa [h] using h0.symm), ?_⟩
  intro z hz
  simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Complex.ofRealHom_eq_coe,
    eval_add, eval_C, eval_mul, eval_X]
  have hle : ‖(a : ℂ) + (b : ℂ) * z‖ ≤ a + b * ‖z‖ := by
    calc
      ‖(a : ℂ) + (b : ℂ) * z‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * z‖ := norm_add_le _ _
      _ = a + b * ‖z‖ := by rw [norm_mul, Complex.norm_of_nonneg ha.le, Complex.norm_of_nonneg hb.le]
  apply lt_of_le_of_ne hle
  intro he
  have hn : ‖(b : ℂ) * z‖ ≤ b * ‖z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hb.le]
  have hr := norm_add_positive_real_eq ha hn he
  have hzre : z.re = ‖z‖ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
    exact mul_left_cancel₀ hb.ne' hr
  have hzreal := complex_eq_of_re_eq_norm hzre
  rcases hz with hi | hr
  · exact hi (by rw [hzreal]; rfl)
  · exact not_lt_of_ge (hzre ▸ norm_nonneg z) hr

/-- A linear polynomial with positive constant and linear coefficients
has a positive coefficient cover. -/
public lemma positiveCoeffCover_C_add_C_mul_X {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PositiveCoeffCover (C a + C b * X) := by
  have hn : ∀ i, 0 ≤ (C a + C b * X : ℝ[X]).coeff i := by
    intro i
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    split_ifs <;> positivity
  have he := eventuallyPowCoeffNonneg_of_coeff_nonneg hn
  apply eventuallyNonnegative_positiveCover he
  simpa using ha.ne'

private lemma eventuallyNonnegative_classification_forward_nat {f : ℝ[X]}
    (hf : EventuallyPowCoeffNonneg f) (hf0 : f ≠ 0) :
    ∃ (k l : ℕ) (g : ℝ[X]), f = X ^ k * g.comp (X ^ l) ∧
      StronglyPositiveOnCircles g ∧ PositiveCoeffCover g := by
  rcases eventuallyNonnegative_classification_forward hf hf0 with ⟨k, a, ha, hfa⟩ |
    ⟨k, l, g, _, he, hs, hc⟩
  · refine ⟨k, 0, C (a / 2) + C (a / 2) * X, ?_,
      stronglyPositiveOnCircles_C_add_C_mul_X (half_pos ha) (half_pos ha),
      positiveCoeffCover_C_add_C_mul_X (half_pos ha) (half_pos ha)⟩
    rw [hfa]
    simp only [pow_zero, add_comp, C_comp, mul_comp, X_comp, mul_one, ← C_add,
      add_halves]
    rw [mul_comm]
  · exact ⟨k, l, g, he, hs, hc⟩

private lemma coeff_X_derivative (f : ℝ[X]) (n : ℕ) :
    (X * f.derivative).coeff n = (n : ℝ) * f.coeff n := by
  cases n with
  | zero => simp only [coeff_X_mul_zero, Nat.cast_zero, zero_mul]
  | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]

private lemma euler_pow_identity (f : ℝ[X]) (m : ℕ) :
    f * (X * (f ^ m).derivative) = C (m : ℝ) * (X * f.derivative) * f ^ m := by
  cases m with
  | zero => simp
  | succ m =>
      rw [derivative_pow_succ]
      rw [pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

private lemma coeff_power_recurrence (f : ℝ[X]) (h0 : f.coeff 0 = 1) (m n : ℕ) :
    (n : ℝ) * (f ^ m).coeff n =
      ∑ i ∈ Finset.Icc 1 n,
        (((m : ℝ) + 1) * i - n) * f.coeff i * (f ^ m).coeff (n - i) := by
  have he := congrArg (fun p : ℝ[X] => p.coeff n) (euler_pow_identity f m)
  rw [mul_assoc (C (m : ℝ))] at he
  rw [coeff_mul, coeff_C_mul, coeff_mul] at he
  simp only [coeff_X_derivative] at he
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  have hcast : ∀ i ∈ Finset.range (n + 1), ((n - i : ℕ) : ℝ) = n - i := by
    intro i hi
    exact Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hleft : (∑ i ∈ Finset.range (n + 1),
      f.coeff i * (((n - i : ℕ) : ℝ) * (f ^ m).coeff (n - i))) =
      ∑ i ∈ Finset.range (n + 1),
        f.coeff i * ((n : ℝ) - i) * (f ^ m).coeff (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcast i hi]
    ring
  rw [hleft] at he
  have heq : ∑ i ∈ Finset.range (n + 1),
      (((m : ℝ) + 1) * i - n) * f.coeff i * (f ^ m).coeff (n - i) = 0 := by
    rw [← sub_eq_zero] at he
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at he
    calc
      _ = -(∑ i ∈ Finset.range (n + 1),
        (f.coeff i * ((n : ℝ) - i) * (f ^ m).coeff (n - i) -
          (m : ℝ) * (i * f.coeff i * (f ^ m).coeff (n - i)))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [he, neg_zero]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at heq
  simp only [Nat.cast_zero, mul_zero, zero_sub, h0, mul_one, Nat.sub_zero] at heq
  linarith

private lemma cover_nonzero_list {f : ℝ[X]} (hc : OneSidedPositiveCoeffCover f)
    (h0 : 0 < f.coeff 0) {j : ℕ} (hj : f.coeff j < 0) :
    ∃ (b : ℕ) (l : List ℕ), 0 < b ∧ 0 < f.coeff b ∧ l ≠ [] ∧
      (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) ∧ b + l.sum = j := by
  classical
  obtain ⟨s, hs, hsum⟩ := hc j hj
  let t : List ℕ := (List.ofFn s).filter (fun i => i ≠ 0)
  have hpos : ∀ i ∈ t, 0 < i ∧ 0 < f.coeff i := by
    intro i hi
    have hmem := List.mem_filter.mp hi
    have hi0 : i ≠ 0 := by simpa only [ne_eq, decide_eq_true_eq] using hmem.2
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp hmem.1
    exact ⟨Nat.pos_of_ne_zero hi0, hb ▸ hs b⟩
  have hts : t.sum = j := by
    have he : ∀ l : List ℕ, (l.filter (fun i => i ≠ 0)).sum = l.sum := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
          by_cases hi : i = 0
          · simpa [hi] using ih
          · simpa [hi] using congrArg (i + ·) ih
    exact (he (List.ofFn s)).trans ((List.sum_ofFn).trans hsum)
  cases ht : t with
  | nil =>
      have hj0 : j = 0 := by simpa only [ht, List.sum_nil] using hts.symm
      exact False.elim ((not_lt_of_ge hj.le) (hj0 ▸ h0))
  | cons b l =>
      have hb := hpos b (by rw [ht]; exact List.mem_cons_self)
      have hne : l ≠ [] := by
        intro hl
        have hjb : b = j := by simpa only [ht, hl, List.sum_cons, List.sum_nil, add_zero] using hts
        exact not_lt_of_ge hj.le (hjb ▸ hb.2)
      exact ⟨b, l, hb.1, hb.2, hne, fun i hi => hpos i (by rw [ht]; exact List.mem_cons_of_mem _ hi),
        by simpa only [ht, List.sum_cons] using hts⟩

private noncomputable def positivePredecessorSum (f : ℝ[X]) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, if 0 < f.coeff i then f.coeff i * c (n - i) else 0

private lemma positivePredecessorSum_nonneg (f : ℝ[X]) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ r < n, 0 ≤ c r) : 0 ≤ positivePredecessorSum f c n := by
  apply Finset.sum_nonneg
  intro i hi
  split_ifs with h
  · exact mul_nonneg h.le (hc _ (by have := Finset.mem_Icc.mp hi; omega))
  · exact le_rfl

private lemma positivePredecessor_le_sum (f : ℝ[X]) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ r < n, 0 ≤ c r) {i : ℕ} (hi0 : 0 < i) (hin : i ≤ n)
    (hi : 0 < f.coeff i) : f.coeff i * c (n - i) ≤ positivePredecessorSum f c n := by
  have hmem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi0, hin⟩
  have hle := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun i => if 0 < f.coeff i then f.coeff i * c (n - i) else 0) (a := i)
    (fun j hj => by
      split_ifs with h
      · exact mul_nonneg h.le (hc _ (by have := Finset.mem_Icc.mp hj; omega))
      · exact le_rfl) hmem
  simpa only [positivePredecessorSum, ite_eq_left hi] using hle

private lemma predecessor_list_bound {f : ℝ[X]} {c : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (_hc : ∀ r < N, 0 ≤ c r)
    (hb : ∀ r < N, ∀ i, 0 < i → i ≤ r → 0 < f.coeff i →
      f.coeff i * c (r - i) ≤ B * c r) :
    ∀ (l : List ℕ) (r : ℕ), r < N → l.sum ≤ r →
      (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) →
      (l.map f.coeff).prod * c (r - l.sum) ≤ B ^ l.length * c r := by
  intro l
  induction l with
  | nil => intro r hr hsum hp; simp
  | cons i l ih =>
      intro r hr hsum hp
      have hi := hp i List.mem_cons_self
      have hil : i ≤ r := by simpa only [List.sum_cons] using (Nat.le_add_right i l.sum).trans hsum
      have hlr : l.sum ≤ r - i := by simp only [List.sum_cons] at hsum; omega
      have hr' : r - i < N := (Nat.sub_le _ _).trans_lt hr
      have hl := ih (r - i) hr' hlr (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      have hrec := hb r hr i hi.1 hil hi.2
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      have hsub : r - (i + l.sum) = r - i - l.sum := by omega
      rw [hsub]
      calc
        f.coeff i * (l.map f.coeff).prod * c (r - i - l.sum) ≤
            f.coeff i * (B ^ l.length * c (r - i)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hl hi.2.le
        _ = B ^ l.length * (f.coeff i * c (r - i)) := by ring
        _ ≤ B ^ l.length * (B * c r) := mul_le_mul_of_nonneg_left hrec (pow_nonneg hB _)
        _ = B ^ (l.length + 1) * c r := by rw [pow_succ]; ring

private lemma covering_cost_bound {f : ℝ[X]} (hc : OneSidedPositiveCoeffCover f) (h0 : 0 < f.coeff 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, f.coeff j < 0 →
      ∃ (b : ℕ) (l : List ℕ), 0 < b ∧ 0 < f.coeff b ∧ l ≠ [] ∧
        (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) ∧ b + l.sum = j ∧
        -f.coeff j ≤ K * f.coeff b * (l.map f.coeff).prod := by
  classical
  let J := {j : Fin (f.natDegree + 1) // f.coeff j.val < 0}
  have hh : ∀ j : J, ∃ (b : ℕ) (l : List ℕ), 0 < b ∧ 0 < f.coeff b ∧ l ≠ [] ∧
      (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) ∧ b + l.sum = j.val.val :=
    fun j => cover_nonzero_list hc h0 j.prop
  choose b l hb0 hb hl0 hl hs using hh
  let cost (j : J) : ℝ := -f.coeff j.val.val / (f.coeff (b j) * ((l j).map f.coeff).prod)
  have hp (j : J) : 0 < ((l j).map f.coeff).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact (hl j i hi).2
  have hcost (j : J) : 0 < cost j := div_pos (neg_pos.mpr j.prop) (mul_pos (hb j) (hp j))
  let K : ℝ := 1 + ∑ j : J, cost j
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (hcost j).le)
  refine ⟨K, hK, ?_⟩
  intro j hj
  let jj : J := ⟨⟨j, Nat.lt_succ_iff.mpr (le_natDegree_of_ne_zero hj.ne)⟩, hj⟩
  have hle : cost jj ≤ K := by
    have hsum := Finset.single_le_sum (fun j _ => (hcost j).le) (Finset.mem_univ jj)
    dsimp only [K]
    linarith
  refine ⟨b jj, l jj, hb0 jj, hb jj, hl0 jj, hl jj, hs jj, ?_⟩
  exact (div_le_iff₀ (mul_pos (hb jj) (hp jj))).mp hle |>.trans_eq (by ring)

private lemma negative_predecessor_bound {f : ℝ[X]} {K B : ℝ} (hK : 0 < K)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hcost : ∀ j : ℕ, f.coeff j < 0 →
      ∃ (b : ℕ) (l : List ℕ), 0 < b ∧ 0 < f.coeff b ∧ l ≠ [] ∧
        (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) ∧ b + l.sum = j ∧
        -f.coeff j ≤ K * f.coeff b * (l.map f.coeff).prod)
    {c : ℕ → ℝ} {n j : ℕ} (hc : ∀ r < n, 0 ≤ c r)
    (hb : ∀ r < n, ∀ i, 0 < i → i ≤ r → 0 < f.coeff i →
      f.coeff i * c (r - i) ≤ B * c r)
    (hj : f.coeff j < 0) (hjn : j ≤ n) :
    (-f.coeff j) * c (n - j) ≤ K * B * positivePredecessorSum f c n := by
  obtain ⟨b, l, hb0, hbpos, hl0, hlpos, hsum, hcostj⟩ := hcost j hj
  have hbn : b ≤ n := (Nat.le_add_right _ _).trans (hsum ▸ hjn)
  have hln : l.sum ≤ n - b := by omega
  have hr : n - b < n := Nat.sub_lt (by omega) hb0
  have hjs : n - j = n - b - l.sum := by omega
  have hjl : n - j < n := by omega
  have hlb := predecessor_list_bound hB0 hc hb l (n - b) hr hln hlpos
  have hlen : 1 ≤ l.length := List.length_pos_iff.mpr hl0
  have hpow : B ^ l.length ≤ B := by
    simpa only [pow_one] using pow_le_pow_of_le_one hB0 hB1 hlen
  have hcnb : 0 ≤ c (n - b) := hc _ hr
  have hcb := positivePredecessor_le_sum f c n hc hb0 hbn hbpos
  calc
    (-f.coeff j) * c (n - j) ≤
        (K * f.coeff b * (l.map f.coeff).prod) * c (n - j) :=
      mul_le_mul_of_nonneg_right hcostj (hc _ hjl)
    _ = (K * f.coeff b) * ((l.map f.coeff).prod * c (n - b - l.sum)) := by rw [hjs]; ring
    _ ≤ (K * f.coeff b) * (B ^ l.length * c (n - b)) :=
      mul_le_mul_of_nonneg_left hlb (mul_nonneg hK.le hbpos.le)
    _ ≤ (K * f.coeff b) * (B * c (n - b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hcnb) (mul_nonneg hK.le hbpos.le)
    _ = K * B * (f.coeff b * c (n - b)) := by ring
    _ ≤ K * B * positivePredecessorSum f c n :=
      mul_le_mul_of_nonneg_left hcb (mul_nonneg hK.le hB0)

private lemma negative_coefficient_card_bound (f : ℝ[X]) (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun i => f.coeff i < 0)).card ≤ f.natDegree + 1 := by
  have hsub : (Finset.Icc 1 n).filter (fun i => f.coeff i < 0) ⊆
      Finset.range (f.natDegree + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_natDegree_of_ne_zero (Finset.mem_filter.mp hi).2.ne))
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

private lemma recurrence_lower_bound {f : ℝ[X]} (_h0 : f.coeff 0 = 1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * n ≤ m) {c : ℕ → ℝ}
    (hc : ∀ r < n, 0 ≤ c r) {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hnegb : ∀ j, f.coeff j < 0 → j ≤ n →
      (-f.coeff j) * c (n - j) ≤ K * B * positivePredecessorSum f c n) :
    ((m : ℝ) / 2 - 2 * m * (f.natDegree + 1) ^ 2 * K * B) * positivePredecessorSum f c n ≤
      ∑ i ∈ Finset.Icc 1 n,
        (((m : ℝ) + 1) * i - n) * f.coeff i * c (n - i) := by
  classical
  let T (i : ℕ) : ℝ := (((m : ℝ) + 1) * i - n) * f.coeff i * c (n - i)
  let P := positivePredecessorSum f c n
  have hP : 0 ≤ P := positivePredecessorSum_nonneg f c n hc
  let sn := (Finset.Icc 1 n).filter (fun i => f.coeff i < 0)
  let sp := (Finset.Icc 1 n).filter (fun i => ¬ f.coeff i < 0)
  have hweight (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : (m : ℝ) / 2 ≤ ((m : ℝ) + 1) * i - n := by
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hni : (2 : ℝ) * n ≤ m := by exact_mod_cast hn
    have hmi : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hpos : (m : ℝ) / 2 * P ≤ ∑ i ∈ sp, T i := by
    have hPeq : P = ∑ i ∈ sp, if 0 < f.coeff i then f.coeff i * c (n - i) else 0 := by
      dsimp only [P, positivePredecessorSum, sp]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : f.coeff i < 0
      · simp [hi, not_lt_of_ge hi.le]
      · simp [hi]
    rw [hPeq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have him := (Finset.mem_filter.mp hi).1
    have hi0 : 0 ≤ f.coeff i := not_lt.mp (Finset.mem_filter.mp hi).2
    have hci : 0 ≤ c (n - i) := hc _ (by have := Finset.mem_Icc.mp him; omega)
    split_ifs with hip
    · exact (mul_le_mul_of_nonneg_right (hweight i him) (mul_nonneg hi0 hci)).trans_eq (by dsimp [T]; ring)
    · have hce : f.coeff i = 0 := le_antisymm (not_lt.mp hip) hi0
      simp [T, hce]
  have hneg : -(2 * m * (f.natDegree + 1) ^ 2 * K * B * P) ≤ ∑ i ∈ sn, T i := by
    have heach : ∀ i ∈ sn, -(2 * m * (f.natDegree + 1) * K * B * P) ≤ T i := by
      intro i hi
      have him := (Finset.mem_filter.mp hi).1
      have hin := (Finset.mem_filter.mp hi).2
      have hid : i ≤ f.natDegree := le_natDegree_of_ne_zero hin.ne
      have hci : 0 ≤ c (n - i) := hc _ (by have := Finset.mem_Icc.mp him; omega)
      have hwi : 0 ≤ ((m : ℝ) + 1) * i - n := (by positivity : (0 : ℝ) ≤ m / 2).trans (hweight i him)
      have hwub : ((m : ℝ) + 1) * i - n ≤ 2 * m * (f.natDegree + 1) := by
        have hidr : (i : ℝ) ≤ f.natDegree := by exact_mod_cast hid
        have hmi : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hin0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hidr (by positivity : 0 ≤ (m : ℝ) + 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) f.natDegree]
      have hnval := hnegb i hin (Finset.mem_Icc.mp him).2
      have h1 := mul_le_mul_of_nonneg_left hnval hwi
      have h2 := mul_le_mul_of_nonneg_right hwub (mul_nonneg (mul_nonneg hK.le hB) hP)
      dsimp [T]
      nlinarith
    have hsum := Finset.sum_le_sum heach
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (sn.card : ℝ) ≤ f.natDegree + 1 := by exact_mod_cast negative_coefficient_card_bound f n
    have hnon : 0 ≤ 2 * m * (f.natDegree + 1) * K * B * P := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcard hnon
    nlinarith
  have hsplit : (∑ i ∈ sn, T i) + ∑ i ∈ sp, T i = ∑ i ∈ Finset.Icc 1 n, T i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑ i ∈ Finset.Icc 1 n, T i
  nlinarith

private lemma boundary_nonnegative_with_cost {f : ℝ[X]} (h0 : f.coeff 0 = 1)
    {K : ℝ} (hK : 0 < K)
    (hcost : ∀ j : ℕ, f.coeff j < 0 →
      ∃ (b : ℕ) (l : List ℕ), 0 < b ∧ 0 < f.coeff b ∧ l ≠ [] ∧
        (∀ i ∈ l, 0 < i ∧ 0 < f.coeff i) ∧ b + l.sum = j ∧
        -f.coeff j ≤ K * f.coeff b * (l.map f.coeff).prod)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 4 * N ≤ m)
    (hsmall : 32 * (f.natDegree + 1 : ℝ) ^ 2 * K * N ≤ m) :
    ∀ n ≤ N, 0 ≤ (f ^ m).coeff n ∧
      ∀ i, 0 < i → i ≤ n → 0 < f.coeff i →
        f.coeff i * (f ^ m).coeff (n - i) ≤ (4 * N / m : ℝ) * (f ^ m).coeff n := by
  let B : ℝ := 4 * N / m
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : B ≤ 1 := by
    rw [div_le_one hmpos]
    exact_mod_cast hN
  have heps : 2 * (f.natDegree + 1 : ℝ) ^ 2 * K * B ≤ 1 / 4 := by
    dsimp [B]
    rw [← mul_div_assoc, div_le_iff₀ hmpos]
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst n
        refine ⟨by rw [coeff_pow_zero, h0, one_pow]; exact zero_le_one, ?_⟩
        intro i hi hin
        omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have hcn : ∀ r < n, 0 ≤ (f ^ m).coeff r := fun r hr => (ih r hr (by omega)).1
      have hrec : ∀ r < n, ∀ i, 0 < i → i ≤ r → 0 < f.coeff i →
          f.coeff i * (f ^ m).coeff (r - i) ≤ B * (f ^ m).coeff r :=
        fun r hr => (ih r hr (by omega)).2
      have hnegb : ∀ j : ℕ, f.coeff j < 0 → j ≤ n →
          (-f.coeff j) * (f ^ m).coeff (n - j) ≤ K * B *
            positivePredecessorSum f (fun r => (f ^ m).coeff r) n :=
        fun j hj hjn => negative_predecessor_bound hK hB0 hB1 hcost hcn hrec hj hjn
      have hlower := recurrence_lower_bound h0 hm (by omega : 2 * n ≤ m) hcn hK hB0 hnegb
      rw [← coeff_power_recurrence f h0 m n] at hlower
      let P := positivePredecessorSum f (fun r => (f ^ m).coeff r) n
      have hP : 0 ≤ P := positivePredecessorSum_nonneg f _ n hcn
      have hepsm := mul_le_mul_of_nonneg_left heps hmpos.le
      have hlow : (m : ℝ) / 4 * P ≤ n * (f ^ m).coeff n := by
        have hmul := mul_le_mul_of_nonneg_right hepsm hP
        change ((m : ℝ) / 2 - 2 * m * (f.natDegree + 1) ^ 2 * K * B) * P ≤
          n * (f ^ m).coeff n at hlower
        nlinarith
      have hcoeff : 0 ≤ (f ^ m).coeff n :=
        nonneg_of_mul_nonneg_right
          ((mul_nonneg (show (0 : ℝ) ≤ m / 4 by positivity) hP).trans hlow) hnpos
      refine ⟨hcoeff, ?_⟩
      intro i hi hin hfi
      have hPi := positivePredecessor_le_sum f (fun r => (f ^ m).coeff r) n hcn hi hin hfi
      have hPn : P ≤ (4 * n / m : ℝ) * (f ^ m).coeff n := by
        apply (mul_le_mul_iff_right₀ (show 0 < (m : ℝ) / 4 by positivity)).mp
        field_simp
        nlinarith
      have hnm : (n : ℝ) ≤ N := by exact_mod_cast hn
      have hratio : (4 * n / m : ℝ) ≤ 4 * N / m := by gcongr
      exact hPi.trans (hPn.trans (mul_le_mul_of_nonneg_right hratio hcoeff))

private lemma boundary_nonnegative_normalized {f : ℝ[X]} (h0 : f.coeff 0 = 1)
    (hc : OneSidedPositiveCoeffCover f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ,
      (n : ℝ) ≤ δ * m → 0 ≤ (f ^ m).coeff n := by
  obtain ⟨K, hK, hcost⟩ := covering_cost_bound hc (by rw [h0]; exact zero_lt_one)
  let δ : ℝ := 1 / (4 + 32 * (f.natDegree + 1 : ℝ) ^ 2 * K)
  have hdpos : 0 < 4 + 32 * (f.natDegree + 1 : ℝ) ^ 2 * K := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hdpos
  have hd1 : 4 * δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one hdpos]
    exact le_add_of_nonneg_right (by positivity)
  have hd2 : (32 * (f.natDegree + 1 : ℝ) ^ 2 * K) * δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one hdpos]
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro m hm n hn
  have hNm : 4 * n ≤ m := by
    have h1 := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg m)
    have he : (4 : ℝ) * n ≤ m := by nlinarith
    exact_mod_cast he
  have hsmall : 32 * (f.natDegree + 1 : ℝ) ^ 2 * K * n ≤ m := by
    have h1 := mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ 32 * (f.natDegree + 1 : ℝ) ^ 2 * K)
    have h2 := mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg m)
    nlinarith
  exact (boundary_nonnegative_with_cost h0 hK hcost hm hNm hsmall n le_rfl).1

private lemma boundary_nonnegative {f : ℝ[X]} (h0 : 0 < f.coeff 0)
    (hc : OneSidedPositiveCoeffCover f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ,
      (n : ℝ) ≤ δ * m → 0 ≤ (f ^ m).coeff n := by
  let g := C (f.coeff 0)⁻¹ * f
  have hg0 : g.coeff 0 = 1 := by
    dsimp only [g]
    rw [coeff_C_mul, inv_mul_cancel₀ h0.ne']
  have hgc : OneSidedPositiveCoeffCover g :=
    (oneSidedPositiveCover_C_mul_iff f (inv_pos.mpr h0)).mpr hc
  obtain ⟨δ, hδ, he⟩ := boundary_nonnegative_normalized hg0 hgc
  refine ⟨δ, hδ, ?_⟩
  intro m hm n hn
  have h := he m hm n hn
  dsimp only [g] at h
  rw [mul_pow, ← C_pow, coeff_C_mul] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos (inv_pos.mpr h0) m)

private lemma homogeneous_radial_maximum_order {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ z : ℂ, ((c : ℂ) * z ^ q).re ≤ c * z.re ^ q) :
    q = 2 ∧ 0 < c := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
  have hexp : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) ^ q =
      Complex.exp (((q : ℝ) * t : ℝ) * Complex.I) := by
    intro t
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcpos : 0 < c := by
    by_contra hcn
    have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcn) hc
    let θ : ℝ := Real.pi / q
    have hθ0 : 0 ≤ θ := (div_pos Real.pi_pos hqR).le
    have hθle : θ ≤ Real.pi / 2 := by
      dsimp [θ]
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      exact_mod_cast hq
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθle⟩
    have hzq : Complex.exp ((θ : ℂ) * Complex.I) ^ q = -1 := by
      rw [hexp]
      have he : (q : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
      rw [he, Complex.exp_pi_mul_I]
    have hi := h (Complex.exp ((θ : ℂ) * Complex.I))
    rw [hzq] at hi
    simp only [mul_neg_one, Complex.neg_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re] at hi
    have hpow : 0 ≤ Real.cos θ ^ q := pow_nonneg hcos q
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hcneg.le hpow]
  refine ⟨?_, hcpos⟩
  by_contra hq2
  have hq3 : 2 < q := by omega
  let θ : ℝ := 2 * Real.pi / q
  have hθ0 : 0 < θ := div_pos (mul_pos (by norm_num) Real.pi_pos) hqR
  have hθpi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hqR]
    have hq3R : (2 : ℝ) < q := by exact_mod_cast hq3
    nlinarith [Real.pi_pos]
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzq : z ^ q = 1 := by
    dsimp [z]
    rw [hexp]
    have he : (q : ℝ) * θ = 2 * Real.pi := by dsimp [θ]; field_simp
    rw [he]
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have hzi : z.im ≠ 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    simpa only [z, Complex.exp_ofReal_mul_I_im] using hs.ne'
  have hzre : |z.re| < 1 := by simpa only [hzn] using (Complex.abs_re_lt_norm.mpr hzi)
  have hpow : z.re ^ q < 1 := by
    have habs := pow_lt_one₀ (abs_nonneg z.re) hzre hq0
    exact (le_abs_self (z.re ^ q)).trans_lt (by simpa only [abs_pow] using habs)
  have hi := h z
  rw [hzq, mul_one, Complex.ofReal_re] at hi
  exact (not_lt_of_ge hi) (by nlinarith)

private lemma analytic_radial_second_order (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0)
    (h0 : F 0 = 0) (h1 : deriv F 0 = 0)
    (hr : ∀ x : ℝ, (F x).im = 0)
    (hm : ∀ᶠ z in nhds (0 : ℂ), (F z).re ≤ (F (z.re : ℂ)).re)
    (hn : ¬ ∀ᶠ z in nhds (0 : ℂ), F z = 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ 0 < (G 0).re ∧ (G 0).im = 0 ∧
      ∀ᶠ z in nhds (0 : ℂ), F z = z ^ 2 * G z := by
  obtain ⟨q, G, hG, hG0, he⟩ := hF.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  simp only [sub_zero, smul_eq_mul] at he
  have horder : analyticOrderAt F 0 = q := hF.analyticOrderAt_eq_natCast.mpr
    ⟨G, hG, hG0, by simpa only [sub_zero, smul_eq_mul] using he⟩
  have hq : 2 ≤ q := by
    have hge : (2 : ℕ) ≤ analyticOrderAt F 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).mpr (by
        intro k hk
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · simpa only [iteratedDeriv_zero] using h0
        · simpa only [iteratedDeriv_one] using h1)
    rw [horder] at hge
    exact_mod_cast hge
  have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGim : (G 0).im = 0 := by
    have hi : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (G (t : ℂ)).im = 0 := by
      filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t ht' (htpos : 0 < t)
      have hh := hr t
      rw [ht'] at hh
      simp only [Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_pos htpos _).ne'
    have hlim := Complex.continuous_im.continuousAt.tendsto.comp (hG.continuousAt.tendsto.comp ht)
    have hzlim : Tendsto (fun t : ℝ => (G (t : ℂ)).im) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Tendsto.congr' (Filter.EventuallyEq.symm hi) tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzlim
  have hGc : G 0 = ((G 0).re : ℂ) := Complex.ext rfl (by simpa using hGim)
  have hc0 : (G 0).re ≠ 0 := by intro hc; apply hG0; rw [hGc, hc, Complex.ofReal_zero]
  have hpoly : ∀ z : ℂ, ((((G 0).re : ℂ) * z ^ q)).re ≤ (G 0).re * z.re ^ q := by
    intro z
    have htz : Filter.Tendsto (fun t : ℝ => (t : ℂ) * z) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [zero_mul] using ht.mul_const z
    have htr : Filter.Tendsto (fun t : ℝ => ((t * z.re : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Complex.ofReal_mul, zero_mul] using ht.mul_const (z.re : ℂ)
    have hleft := Complex.continuous_re.continuousAt.tendsto.comp
      ((hG.continuousAt.tendsto.comp htz).const_mul (z ^ q))
    have hright := Complex.continuous_re.continuousAt.tendsto.comp
      ((hG.continuousAt.tendsto.comp htr).const_mul ((z.re : ℂ) ^ q))
    have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (z ^ q * G ((t : ℂ) * z)).re ≤ ((z.re : ℂ) ^ q * G (↑(t * z.re))).re := by
      filter_upwards [htz.eventually he, htr.eventually he, htz.eventually hm,
        self_mem_nhdsWithin] with t hz hr hmt (htpos : 0 < t)
      have htre : ((t : ℂ) * z).re = t * z.re := by simp
      rw [htre, hz, hr, mul_pow, Complex.ofReal_mul, mul_pow] at hmt
      have htp : 0 < t ^ q := pow_pos htpos q
      have hmt' : t ^ q * (z ^ q * G ((t : ℂ) * z)).re ≤
          t ^ q * ((z.re : ℂ) ^ q * G (↑(t * z.re))).re := by
        simpa only [Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_pow, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hmt
      exact (mul_le_mul_iff_right₀ htp).mp hmt'
    have hh := le_of_tendsto_of_tendsto hleft hright hle
    have hh' : (z ^ q * G 0).re ≤ ((z.re : ℂ) ^ q * G 0).re := hh
    rw [hGc] at hh'
    simpa only [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, mul_comm] using hh'
  obtain ⟨hq2, hcpos⟩ := homogeneous_radial_maximum_order hq hc0 hpoly
  refine ⟨G, hG, hcpos, hGim, ?_⟩
  simpa only [hq2] using he

private noncomputable def logMean (f : ℝ[X]) (r : ℝ) : ℝ :=
  r * f.derivative.eval r / f.eval r

private noncomputable def logVariance (f : ℝ[X]) (r : ℝ) : ℝ :=
  r * f.derivative.eval r / f.eval r +
    r ^ 2 * f.derivative.derivative.eval r / f.eval r -
      (r * f.derivative.eval r / f.eval r) ^ 2

private noncomputable def radialLog (f : ℝ[X]) (r : ℝ) (w : ℂ) : ℂ :=
  Complex.log (f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)) -
    (Real.log (f.eval r) : ℂ) - (logMean f r : ℂ) * w

private lemma real_eval₂ (f : ℝ[X]) (r : ℝ) :
    f.eval₂ Complex.ofRealHom (r : ℂ) = (f.eval r : ℝ) := by
  exact eval₂_at_apply Complex.ofRealHom r

private lemma real_complex_algebraMap : algebraMap ℝ ℂ = Complex.ofRealHom := rfl

private lemma radialLog_zero {f : ℝ[X]} {r : ℝ} (hpos : 0 < f.eval r) :
    radialLog f r 0 = 0 := by
  simp only [radialLog, Complex.exp_zero, mul_one, mul_zero, real_eval₂,
    ← Complex.ofReal_log hpos.le, sub_self]

private lemma radialLog_real {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {r : ℝ} (hr : 0 < r)
    (x : ℝ) : (radialLog f r x).im = 0 := by
  have hrx : 0 < r * Real.exp x := mul_pos hr (Real.exp_pos x)
  have hpos := stronglyPositive_eval_pos hf hrx
  simp only [radialLog, ← Complex.ofReal_exp, ← Complex.ofReal_mul, real_eval₂,
    ← Complex.ofReal_log hpos.le, Complex.sub_im, Complex.ofReal_im, sub_self]

private lemma radialLog_analytic {f : ℝ[X]} {r : ℝ} (hpos : 0 < f.eval r) :
    AnalyticAt ℂ (radialLog f r) 0 := by
  have hp : AnalyticAt ℂ (fun w : ℂ => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)) 0 := by
    change AnalyticAt ℂ (fun w : ℂ => aeval ((r : ℂ) * Complex.exp w) f) 0
    exact (analyticAt_const.mul analyticAt_cexp).aeval_polynomial f
  have hslit : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (0 : ℂ)) ∈ Complex.slitPlane := by
    simp only [Complex.exp_zero, mul_one, real_eval₂]
    exact Complex.ofReal_mem_slitPlane.mpr hpos
  exact (hp.clog hslit).sub analyticAt_const |>.sub (analyticAt_const.mul analyticAt_id)

private lemma radialLog_hasDerivAt_zero {f : ℝ[X]} {r : ℝ} (hpos : 0 < f.eval r) :
    HasDerivAt (radialLog f r) 0 0 := by
  have hp := (f.hasDerivAt_aeval ((r : ℂ) * Complex.exp (0 : ℂ))).comp 0
    ((Complex.hasDerivAt_exp 0).const_mul (r : ℂ))
  have hslit : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (0 : ℂ)) ∈ Complex.slitPlane := by
    simp only [Complex.exp_zero, mul_one, real_eval₂]
    exact Complex.ofReal_mem_slitPlane.mpr hpos
  have hp' : HasDerivAt (fun w : ℂ => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w))
      (((f.derivative.eval r : ℝ) : ℂ) * r) 0 := by
    change HasDerivAt (fun w : ℂ => aeval ((r : ℂ) * Complex.exp w) f)
      (((f.derivative.eval r : ℝ) : ℂ) * r) 0
    have heval : aeval (r : ℂ) f.derivative = ((f.derivative.eval r : ℝ) : ℂ) :=
      real_eval₂ f.derivative r
    simpa only [Complex.exp_zero, mul_one, heval, Function.comp_def] using hp
  have hlog := hp'.clog (by simpa only [Complex.exp_zero, mul_one] using hslit)
  have hlin := (hasDerivAt_id (0 : ℂ)).const_mul (logMean f r : ℂ)
  have hh := (hlog.sub_const (Real.log (f.eval r) : ℂ)).sub hlin
  have hh' : HasDerivAt (radialLog f r)
      ((((f.derivative.eval r : ℝ) : ℂ) * r) /
        f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (0 : ℂ)) - (logMean f r : ℂ) * 1) 0 := hh
  convert hh' using 1
  simp only [Complex.exp_zero, mul_one, real_eval₂, logMean, Complex.ofReal_div,
    Complex.ofReal_mul]
  ring

private lemma radialLog_radial_max {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in nhds (0 : ℂ), (radialLog f r w).re ≤ (radialLog f r (w.re : ℂ)).re := by
  have hpos := stronglyPositive_eval_pos hf hr
  have hp : ContinuousAt (fun w : ℂ => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)) 0 := by
    change ContinuousAt (fun w : ℂ => aeval ((r : ℂ) * Complex.exp w) f) 0
    fun_prop
  have hp0 : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (0 : ℂ)) ≠ 0 := by
    simp only [Complex.exp_zero, mul_one, real_eval₂, ne_eq, Complex.ofReal_eq_zero]
    exact hpos.ne'
  filter_upwards [hp.eventually_ne hp0] with w hw
  have hnorm : ‖(r : ℂ) * Complex.exp w‖ = r * Real.exp w.re := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp]
  have hreal : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (w.re : ℂ)) =
      (f.eval (r * Real.exp w.re) : ℝ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, real_eval₂]
  have hpr : 0 < f.eval (r * Real.exp w.re) := stronglyPositive_eval_pos hf (mul_pos hr (Real.exp_pos _))
  have hle : ‖f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)‖ ≤
      f.eval (r * Real.exp w.re) := by
    by_cases hoff : ((r : ℂ) * Complex.exp w).im ≠ 0 ∨ ((r : ℂ) * Complex.exp w).re < 0
    · simpa only [hnorm] using (hf.2 _ hoff).le
    · push Not at hoff
      have hz : (r : ℂ) * Complex.exp w = (‖(r : ℂ) * Complex.exp w‖ : ℂ) := by
        apply Complex.ext
        · have hre : (r : ℂ) * Complex.exp w = (((r : ℂ) * Complex.exp w).re : ℂ) :=
            Complex.ext rfl (by simpa using hoff.1)
          rw [hre, Complex.norm_of_nonneg hoff.2]
        · simpa only [Complex.ofReal_im] using hoff.1
      rw [hz, hnorm, real_eval₂, Complex.norm_of_nonneg hpr.le]
  have hlog := Real.log_le_log (norm_pos_iff.mpr hw) hle
  simp only [radialLog, Complex.sub_re, Complex.log_re, hreal,
    Complex.norm_of_nonneg hpr.le, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  linarith

private lemma radialLog_nonzero_germ {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {r : ℝ} (hr : 0 < r) :
    ¬ ∀ᶠ w in nhds (0 : ℂ), radialLog f r w = 0 := by
  intro h
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Complex.ofReal_zero, zero_mul] using
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const Complex.I
  have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      radialLog f r ((t : ℂ) * Complex.I) = 0 := ht.eventually h
  have hp := stronglyPositive_eval_pos hf hr
  have hcont : ContinuousAt (fun w : ℂ => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)) 0 := by
    change ContinuousAt (fun w : ℂ => aeval ((r : ℂ) * Complex.exp w) f) 0
    fun_prop
  have hne : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (0 : ℂ)) ≠ 0 := by
    simpa only [Complex.exp_zero, mul_one, real_eval₂, ne_eq, Complex.ofReal_eq_zero] using hp.ne'
  have htpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have htpi : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < Real.pi :=
    (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, htz, hprne, htpos, htpi⟩ :=
    (he.and ((ht.eventually (hcont.eventually_ne hne)).and (htpos.and htpi))).exists
  have hi : ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).im ≠ 0 := by
    have hs := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi htpos htpi)
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] using hs.ne'
  have hstrict := hf.2 _ (Or.inl hi)
  have hnorm : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp := congrArg Complex.exp htz
  have hev : Complex.exp (radialLog f r ((t : ℂ) * Complex.I)) =
      f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        Complex.exp ((Real.log (f.eval r) : ℂ) + (logMean f r : ℂ) * ((t : ℂ) * Complex.I)) := by
    rw [radialLog, sub_sub, Complex.exp_sub, Complex.exp_log hprne]
  rw [hev, Complex.exp_zero] at hexp
  have hn := congrArg norm hexp
  simp only [norm_div, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero, Real.exp_log hp, norm_one] at hn
  have hval : ‖f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ = f.eval r :=
    (div_eq_one_iff_eq hp.ne').mp hn
  rw [hnorm, hval] at hstrict
  exact lt_irrefl _ hstrict

private lemma radialLog_second_deriv {f : ℝ[X]} {r : ℝ} (hpos : 0 < f.eval r) :
    deriv (deriv (radialLog f r)) 0 = (logVariance f r : ℂ) := by
  let p : ℂ → ℂ := fun w => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  let p₁ : ℂ → ℂ := fun w => (r : ℂ) * Complex.exp w *
    f.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  let p₂ : ℂ → ℂ := fun w => (r : ℂ) * Complex.exp w *
      f.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w) +
    ((r : ℂ) * Complex.exp w) ^ 2 *
      f.derivative.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  have hp (w : ℂ) : HasDerivAt p (p₁ w) w := by
    have h := (f.hasDerivAt_aeval ((r : ℂ) * Complex.exp w)).comp w
      ((Complex.hasDerivAt_exp w).const_mul (r : ℂ))
    convert h using 1
    · rfl
    · dsimp only [p₁, aeval_def]
      rw [real_complex_algebraMap]
      ring
  have hp₁ (w : ℂ) : HasDerivAt p₁ (p₂ w) w := by
    have h := ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)).mul
      ((f.derivative.hasDerivAt_aeval ((r : ℂ) * Complex.exp w)).comp w
        ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)))
    convert h using 1
    · rfl
    · dsimp only [p₂, aeval_def, Function.comp_def]
      rw [real_complex_algebraMap]
      ring
  have hp0 : p 0 = ((f.eval r : ℝ) : ℂ) := by simp only [p, Complex.exp_zero, mul_one, real_eval₂]
  have hpne : p 0 ≠ 0 := by rw [hp0]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hslit : p 0 ∈ Complex.slitPlane := by rw [hp0]; exact Complex.ofReal_mem_slitPlane.mpr hpos
  have hslitEv : ∀ᶠ w in nhds (0 : ℂ), p w ∈ Complex.slitPlane :=
    (hp 0).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)
  have he : deriv (radialLog f r) =ᶠ[nhds (0 : ℂ)]
      (fun w => p₁ w / p w - (logMean f r : ℂ)) := by
    filter_upwards [hslitEv] with w hw
    have h := (((hp w).clog hw).sub_const (Real.log (f.eval r) : ℂ)).sub
      ((hasDerivAt_id w).const_mul (logMean f r : ℂ))
    have h' : HasDerivAt (radialLog f r) (p₁ w / p w - (logMean f r : ℂ) * 1) w := h
    simpa only [mul_one] using h'.deriv
  rw [he.deriv_eq]
  have hd : HasDerivAt (fun w => p₁ w / p w - (logMean f r : ℂ))
      ((p₂ 0 * p 0 - p₁ 0 * p₁ 0) / p 0 ^ 2) 0 :=
    ((hp₁ 0).div (hp 0) hpne).sub_const (logMean f r : ℂ)
  rw [hd.deriv]
  simp only [p₁, p₂, hp0, Complex.exp_zero, mul_one, real_eval₂, logVariance,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp

private lemma analytic_square_factor_deriv_two {F G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (he : F =ᶠ[nhds (0 : ℂ)] fun z => z ^ 2 * G z) :
    deriv (deriv F) 0 = 2 * G 0 := by
  have hGd : ∀ᶠ z in nhds (0 : ℂ), DifferentiableAt ℂ G z :=
    hG.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  have hder : deriv F =ᶠ[nhds (0 : ℂ)] fun z => 2 * z * G z + z ^ 2 * deriv G z := by
    filter_upwards [he.deriv, hGd] with z hz hgz
    rw [hz]
    have h := ((hasDerivAt_id z).pow 2).mul hgz.hasDerivAt
    have h' : HasDerivAt (fun z => z ^ 2 * G z)
        (2 * z ^ (2 - 1) * 1 * G z + z ^ 2 * deriv G z) z := h
    simpa using h'.deriv
  rw [hder.deriv_eq]
  have hA := (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul hG.differentiableAt.hasDerivAt).add
    (((hasDerivAt_id (0 : ℂ)).pow 2).mul hG.deriv.differentiableAt.hasDerivAt)
  have hA' : HasDerivAt (fun z => 2 * z * G z + z ^ 2 * deriv G z) (2 * G 0) 0 := by
    convert hA using 1
    · rfl
    · simp
  exact hA'.deriv

private lemma stronglyPositive_logVariance_pos {f : ℝ[X]} (hf : StronglyPositiveOnCircles f)
    {r : ℝ} (hr : 0 < r) : 0 < logVariance f r := by
  have hp := stronglyPositive_eval_pos hf hr
  obtain ⟨G, hG, hGpos, _, he⟩ := analytic_radial_second_order (radialLog f r)
    (radialLog_analytic hp) (radialLog_zero hp) (radialLog_hasDerivAt_zero hp).deriv
    (radialLog_real hf hr) (radialLog_radial_max hf hr) (radialLog_nonzero_germ hf hr)
  have h2 := analytic_square_factor_deriv_two hG he
  rw [radialLog_second_deriv hp] at h2
  have h2r := congrArg Complex.re h2
  have h2r' : logVariance f r = 2 * (G 0).re := by simpa using h2r
  linarith

private lemma logMean_hasDerivAt {f : ℝ[X]} {r : ℝ} (hr : r ≠ 0) (hf : f.eval r ≠ 0) :
    HasDerivAt (logMean f) (logVariance f r / r) r := by
  have h := ((hasDerivAt_id r).mul (f.derivative.hasDerivAt r)).div (f.hasDerivAt r) hf
  convert h using 1
  · rfl
  · unfold logVariance
    simp only [Pi.mul_apply, id_eq, one_mul]
    field_simp [hr]

private lemma logVariance_continuousOn {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) :
    ContinuousOn (logVariance f) (Set.Ioi 0) := by
  intro r hr
  have hp : f.eval r ≠ 0 := (stronglyPositive_eval_pos hf hr).ne'
  have hc : ContinuousAt (logVariance f) r := by unfold logVariance; fun_prop
  exact hc.continuousWithinAt

private lemma logMean_continuousOn {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) :
    ContinuousOn (logMean f) (Set.Ioi 0) := by
  intro r hr
  exact (logMean_hasDerivAt hr.ne' (stronglyPositive_eval_pos hf hr).ne').continuousAt.continuousWithinAt

private lemma logMean_tendsto_zero {f : ℝ[X]} (h0 : f.coeff 0 ≠ 0) :
    Tendsto (logMean f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (logMean f) 0 := by
    unfold logMean
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa only [← coeff_zero_eq_eval_zero] using h0
  have hval : logMean f 0 = 0 := by simp [logMean]
  simpa only [hval] using hc.continuousWithinAt.tendsto

private lemma logMean_tendsto_natDegree {f : ℝ[X]} (hf : f ≠ 0) (hd : 0 < f.natDegree) :
    Tendsto (logMean f) atTop (nhds (f.natDegree : ℝ)) := by
  have hder : f.derivative ≠ 0 := derivative_ne_zero.mpr hd.ne'
  have heq : (X * f.derivative).degree = f.degree := by
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hder), degree_eq_natDegree hf,
      natDegree_mul X_ne_zero hder, natDegree_X, natDegree_derivative]
    congr 1
    omega
  have h := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq
  have hlead : (X * f.derivative).leadingCoeff / f.leadingCoeff = (f.natDegree : ℝ) := by
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_derivative]
    field_simp [leadingCoeff_ne_zero.mpr hf]
  change Tendsto (fun r => r * f.derivative.eval r / f.eval r) atTop (nhds _)
  simpa only [eval_mul, eval_X, hlead] using h

private lemma saddle_radius_compact {f : ℝ[X]} (hf : StronglyPositiveOnCircles f)
    (h0 : 0 < f.coeff 0) {δ : ℝ} (hδ : 0 < δ) (hδd : 2 * δ < f.natDegree) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ α : ℝ,
      δ ≤ α → α ≤ f.natDegree - δ →
        ∃ r ∈ Set.Icc a b, logMean f r = α := by
  have hd : 0 < f.natDegree := by exact_mod_cast (by linarith : (0 : ℝ) < f.natDegree)
  have ht0 := logMean_tendsto_zero h0.ne'
  have htt := logMean_tendsto_natDegree hf.1 hd
  obtain ⟨a, ha, ham⟩ := ((show ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a from self_mem_nhdsWithin).and
    (ht0.eventually (eventually_lt_nhds hδ))).exists
  obtain ⟨b, hb, hbm⟩ := ((eventually_ge_atTop a).and
    (htt.eventually (eventually_gt_nhds (by linarith : (f.natDegree : ℝ) - δ < f.natDegree)))).exists
  refine ⟨a, b, ha, hb, ?_⟩
  intro α hα hα'
  have hc := (logMean_continuousOn hf).mono (show Set.Icc a b ⊆ Set.Ioi 0 from fun r hr => ha.trans_le hr.1)
  exact intermediate_value_Icc hb hc ⟨ham.le.trans hα, hα'.trans hbm.le⟩

private lemma integral_exp_int_circle (q : ℤ) :
    (∫ t : ℝ in -Real.pi..Real.pi, Complex.exp ((q : ℂ) * Complex.I * t)) =
      if q = 0 then (2 * Real.pi : ℝ) else 0 := by
  by_cases hq : q = 0
  · simp [hq]
    ring
  · rw [ite_eq_right hq, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hq) Complex.I_ne_zero)]
    have hp : Complex.exp ((q : ℂ) * Complex.I * Real.pi) =
        Complex.exp ((q : ℂ) * Complex.I * (-Real.pi)) := by
      apply (Complex.exp_eq_exp_iff_exists_int).mpr
      refine ⟨q, ?_⟩
      ring
    simp only [Complex.ofReal_neg, hp, sub_self, zero_div, Complex.ofReal_zero]

private lemma polynomial_coeff_circle (p : ℝ[X]) (n : ℕ) (r : ℝ) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      p.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I)) *
        Complex.exp (-(n : ℂ) * Complex.I * t)) =
      (2 * Real.pi : ℂ) * p.coeff n * (r : ℂ) ^ n := by
  classical
  have he (t : ℝ) : p.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I)) *
      Complex.exp (-(n : ℂ) * Complex.I * t) =
      ∑ j ∈ p.support, ((p.coeff j : ℂ) * (r : ℂ) ^ j) *
        Complex.exp (((j : ℤ) - n : ℤ) * Complex.I * t) := by
    rw [eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.ofRealHom_eq_coe, mul_pow]
    rw [← Complex.exp_nat_mul]
    have hx : (j : ℂ) * (t * Complex.I) + -(n : ℂ) * Complex.I * t =
        (((j : ℤ) - n : ℤ) : ℂ) * Complex.I * t := by push_cast; ring
    calc
      _ = ((p.coeff j : ℂ) * (r : ℂ) ^ j) *
          (Complex.exp ((j : ℂ) * (t * Complex.I)) * Complex.exp (-(n : ℂ) * Complex.I * t)) := by ring
      _ = _ := by rw [← Complex.exp_add, hx]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_circle]
    rw [Finset.sum_eq_single n]
    · simp only [sub_self, ite_true, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    · intro j _ hj
      have hjn : (j : ℤ) - n ≠ 0 := by intro h; apply hj; exact_mod_cast (sub_eq_zero.mp h)
      rw [ite_eq_right hjn, Complex.ofReal_zero, mul_zero]
    · intro hn
      simp only [notMem_support_iff.mp hn, Complex.ofReal_zero, zero_mul]
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private noncomputable def radialSecond (f : ℝ[X]) (r : ℝ) (w : ℂ) : ℂ :=
  let z := (r : ℂ) * Complex.exp w
  let p := f.eval₂ Complex.ofRealHom z
  z * f.derivative.eval₂ Complex.ofRealHom z / p +
    z ^ 2 * f.derivative.derivative.eval₂ Complex.ofRealHom z / p -
      (z * f.derivative.eval₂ Complex.ofRealHom z / p) ^ 2

private lemma radialSecond_zero (f : ℝ[X]) (r : ℝ) :
    radialSecond f r 0 = (logVariance f r : ℂ) := by
  simp only [radialSecond, Complex.exp_zero, mul_one, real_eval₂, logVariance,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow]

private lemma radialSecond_continuousAt {f : ℝ[X]} {r : ℝ} {w : ℂ}
    (hp : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w) ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => radialSecond f p.1 p.2) (r, w) := by
  unfold radialSecond
  have hpoly (g : ℝ[X]) : Continuous (fun p : ℝ × ℂ => g.eval₂ Complex.ofRealHom
      ((p.1 : ℂ) * Complex.exp p.2)) := by
    change Continuous (fun p : ℝ × ℂ => aeval ((p.1 : ℂ) * Complex.exp p.2) g)
    fun_prop
  exact (((((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp continuous_snd)).continuousAt.mul (hpoly f.derivative).continuousAt).div
      (hpoly f).continuousAt hp).add
    (((((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp continuous_snd)).continuousAt.pow 2).mul
        (hpoly f.derivative.derivative).continuousAt).div (hpoly f).continuousAt hp)).sub
    (((((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp continuous_snd)).continuousAt.mul
        (hpoly f.derivative).continuousAt).div (hpoly f).continuousAt hp).pow 2)

private lemma radialLog_second_eq {f : ℝ[X]} {r : ℝ} {w : ℂ}
    (hw : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w) ∈ Complex.slitPlane) :
    deriv (deriv (radialLog f r)) w = radialSecond f r w := by
  let p : ℂ → ℂ := fun w => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  let p₁ : ℂ → ℂ := fun w => (r : ℂ) * Complex.exp w *
    f.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  let p₂ : ℂ → ℂ := fun w => (r : ℂ) * Complex.exp w *
      f.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w) +
    ((r : ℂ) * Complex.exp w) ^ 2 *
      f.derivative.derivative.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)
  have hp (w : ℂ) : HasDerivAt p (p₁ w) w := by
    have h := (f.hasDerivAt_aeval ((r : ℂ) * Complex.exp w)).comp w
      ((Complex.hasDerivAt_exp w).const_mul (r : ℂ))
    convert h using 1
    · rfl
    · dsimp only [p₁, aeval_def]
      rw [real_complex_algebraMap]
      ring
  have hp₁ (w : ℂ) : HasDerivAt p₁ (p₂ w) w := by
    have h := ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)).mul
      ((f.derivative.hasDerivAt_aeval ((r : ℂ) * Complex.exp w)).comp w
        ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)))
    convert h using 1
    · rfl
    · dsimp only [p₂, aeval_def, Function.comp_def]
      rw [real_complex_algebraMap]
      ring
  have hpne : p w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hslitEv : ∀ᶠ z in nhds w, p z ∈ Complex.slitPlane :=
    (hp w).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hw)
  have he : deriv (radialLog f r) =ᶠ[nhds w]
      (fun z => p₁ z / p z - (logMean f r : ℂ)) := by
    filter_upwards [hslitEv] with z hz
    have h := (((hp z).clog hz).sub_const (Real.log (f.eval r) : ℂ)).sub
      ((hasDerivAt_id z).const_mul (logMean f r : ℂ))
    have h' : HasDerivAt (radialLog f r) (p₁ z / p z - (logMean f r : ℂ) * 1) z := h
    simpa only [mul_one] using h'.deriv
  rw [he.deriv_eq]
  have hd : HasDerivAt (fun z => p₁ z / p z - (logMean f r : ℂ))
      ((p₂ w * p w - p₁ w * p₁ w) / p w ^ 2) w :=
    ((hp₁ w).div (hp w) hpne).sub_const (logMean f r : ℂ)
  rw [hd.deriv]
  dsimp only [radialSecond, p, p₁, p₂]
  field_simp

private lemma holomorphic_quadratic_remainder {F : ℂ → ℂ} {R ε : ℝ} {b : ℂ}
    (hR : 0 < R) (hε : 0 ≤ ε)
    (hF : ∀ z ∈ Metric.ball (0 : ℂ) R, AnalyticAt ℂ F z)
    (h0 : F 0 = 0) (h1 : deriv F 0 = 0)
    (h2 : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖deriv (deriv F) z - b‖ ≤ ε) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, ‖F z - b / 2 * z ^ 2‖ ≤ ε * ‖z‖ ^ 2 := by
  intro z hz
  let H : ℂ → ℂ := fun z => F z - b / 2 * z ^ 2
  let H₁ : ℂ → ℂ := fun z => deriv F z - b * z
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hH (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) : HasDerivAt H (H₁ w) w := by
    have h := (hF w hw).differentiableAt.hasDerivAt.sub
      (((hasDerivAt_id w).pow 2).const_mul (b / 2))
    convert h using 1
    · rfl
    · dsimp only [H₁, id_eq]
      norm_num
      ring
  have hH₁ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
      HasDerivAt H₁ (deriv (deriv F) w - b) w := by
    have h := (hF w hw).deriv.differentiableAt.hasDerivAt.sub ((hasDerivAt_id w).const_mul b)
    change HasDerivAt H₁ (deriv (deriv F) w - b * 1) w at h
    simpa only [mul_one] using h
  have hH₁0 : H₁ 0 = 0 := by simp only [H₁, h1, mul_zero, sub_self]
  have hH0 : H 0 = 0 := by simp [H, h0]
  have hbound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖H₁ w‖ ≤ ε * ‖w‖ := by
    intro w hw
    have h := (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hH₁ z hz).hasDerivWithinAt) h2 hzero hw
    simpa only [hH₁0, sub_zero] using h
  have hseg : segment ℝ (0 : ℂ) z ⊆ Metric.ball (0 : ℂ) R := (convex_ball _ _).segment_subset hzero hz
  have hsegzero : (0 : ℂ) ∈ segment ℝ (0 : ℂ) z := left_mem_segment _ _ _
  have hsegz : z ∈ segment ℝ (0 : ℂ) z := right_mem_segment _ _ _
  have hboundseg : ∀ w ∈ segment ℝ (0 : ℂ) z, ‖H₁ w‖ ≤ ε * ‖z‖ := by
    intro w hw
    have hwn : ‖w‖ ≤ ‖z‖ := by
      have hsub := (convex_closedBall (0 : ℂ) ‖z‖).segment_subset
        (by simp : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖z‖)
        (by simp : z ∈ Metric.closedBall (0 : ℂ) ‖z‖)
      simpa using hsub hw
    exact (hbound w (hseg hw)).trans (mul_le_mul_of_nonneg_left hwn hε)
  have h := (convex_segment (0 : ℂ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hH w (hseg hw)).hasDerivWithinAt) hboundseg hsegzero hsegz
  rw [hH0, sub_zero, sub_zero] at h
  simpa only [H, pow_two, mul_assoc] using h

private lemma radialLog_uniform_quadratic {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (_hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Icc a b, ∀ w : ℂ, ‖w‖ < R →
      ‖radialLog f r w - (logVariance f r : ℂ) / 2 * w ^ 2‖ ≤ ε * ‖w‖ ^ 2 ∧
      f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w) ≠ 0 := by
  let P : ℝ × ℂ → ℂ := fun p => f.eval₂ Complex.ofRealHom ((p.1 : ℂ) * Complex.exp p.2)
  have hPc : Continuous P := by
    change Continuous (fun p : ℝ × ℂ => aeval ((p.1 : ℂ) * Complex.exp p.2) f)
    fun_prop
  let U : Set (ℝ × ℂ) := {p | 0 < p.1 ∧ P p ∈ Complex.slitPlane ∧
    ‖radialSecond f p.1 p.2 - (logVariance f p.1 : ℂ)‖ < ε}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hp0 := hp.1
    have hpn := Complex.slitPlane_ne_zero hp.2.1
    have hrad := radialSecond_continuousAt hpn
    have hvar : ContinuousAt (fun p : ℝ × ℂ => (logVariance f p.1 : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp
        (((logVariance_continuousOn hf).continuousAt (isOpen_Ioi.mem_nhds hp0)).comp continuousAt_fst)
    have hdiff := (hrad.sub hvar).norm
    filter_upwards [(continuous_fst.continuousAt.tendsto.eventually (eventually_gt_nhds hp0)),
      (hPc.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hp.2.1)), hdiff.eventually (eventually_lt_nhds hp.2.2)]
      with q hq hqs hqe
    exact ⟨hq, hqs, hqe⟩
  have hsub : Set.Icc a b ×ˢ ({0} : Set ℂ) ⊆ U := by
    intro p hp
    have hr : 0 < p.1 := ha.trans_le hp.1.1
    have hw : p.2 = 0 := hp.2
    refine ⟨hr, ?_, ?_⟩
    · simp only [P, hw, Complex.exp_zero, mul_one, real_eval₂]
      exact Complex.ofReal_mem_slitPlane.mpr (stronglyPositive_eval_pos hf hr)
    · simpa only [hw, radialSecond_zero, sub_self, norm_zero] using hε
  obtain ⟨V, W, hV, hW, hIV, h0W, hVW⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hU hsub
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (h0W (Set.mem_singleton 0)))
  refine ⟨R, hR, ?_⟩
  intro r hr w hw
  have hpoint : ∀ z ∈ Metric.ball (0 : ℂ) R,
      f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp z) ∈ Complex.slitPlane ∧
      ‖radialSecond f r z - (logVariance f r : ℂ)‖ < ε := by
    intro z hz
    exact (hVW (show (r, z) ∈ V ×ˢ W from ⟨hIV hr, hRW hz⟩)).2
  have hFa : ∀ z ∈ Metric.ball (0 : ℂ) R, AnalyticAt ℂ (radialLog f r) z := by
    intro z hz
    have hp : AnalyticAt ℂ (fun w => f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp w)) z := by
      change AnalyticAt ℂ (fun w => aeval ((r : ℂ) * Complex.exp w) f) z
      exact (analyticAt_const.mul analyticAt_cexp).aeval_polynomial f
    exact (hp.clog (hpoint z hz).1).sub analyticAt_const |>.sub (analyticAt_const.mul analyticAt_id)
  have hp := stronglyPositive_eval_pos hf (ha.trans_le hr.1)
  refine ⟨holomorphic_quadratic_remainder hR hε.le hFa (radialLog_zero hp)
    (radialLog_hasDerivAt_zero hp).deriv (fun z hz => ?_) w (by simpa using hw),
    Complex.slitPlane_ne_zero (hpoint w (by simpa using hw)).1⟩
  rw [radialLog_second_eq (hpoint z hz).1]
  exact (hpoint z hz).2.le

private noncomputable def saddleIntegrand (f : ℝ[X]) (m : ℕ) (r t : ℝ) : ℂ :=
  (f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I)) / (f.eval r : ℝ)) ^ m *
    Complex.exp (-((m : ℝ) * logMean f r : ℝ) * Complex.I * t)

private lemma saddleIntegrand_continuous (f : ℝ[X]) (m : ℕ) (r : ℝ) :
    Continuous (saddleIntegrand f m r) := by
  unfold saddleIntegrand
  have hp : Continuous (fun t : ℝ => f.eval₂ Complex.ofRealHom
      ((r : ℂ) * Complex.exp (t * Complex.I))) := by
    change Continuous (fun t : ℝ => aeval ((r : ℂ) * Complex.exp (t * Complex.I)) f)
    fun_prop
  fun_prop

private lemma saddleIntegrand_norm {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (t : ℝ) :
    ‖saddleIntegrand f m r t‖ =
      (‖f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I))‖ / f.eval r) ^ m := by
  have hphase : -((m : ℝ) * logMean f r : ℝ) * Complex.I * t =
      (-((m : ℝ) * logMean f r) * t : ℝ) * Complex.I := by push_cast; ring
  simp only [saddleIntegrand, norm_mul, norm_pow, norm_div,
    Complex.norm_of_nonneg (stronglyPositive_eval_pos hf hr).le,
    hphase, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma saddleIntegrand_exp {f : ℝ[X]} {r t : ℝ} (hp : 0 < f.eval r)
    (hpt : f.eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I)) ≠ 0)
    (m : ℕ) :
    saddleIntegrand f m r t = Complex.exp ((m : ℂ) * radialLog f r (t * Complex.I)) := by
  have hfr : Complex.exp (Real.log (f.eval r) : ℂ) = (f.eval r : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]
  simp only [saddleIntegrand, radialLog, mul_sub, Complex.exp_sub, Complex.exp_nat_mul,
    Complex.exp_log hpt, hfr, div_pow]
  rw [← Complex.exp_nat_mul, div_eq_mul_inv _ (Complex.exp _), ← Complex.exp_neg]
  congr 1
  congr 1
  push_cast
  ring

private lemma saddleIntegrand_coeff {f : ℝ[X]} {r : ℝ} (_hp : 0 < f.eval r)
    (m n : ℕ) (hmn : (m : ℝ) * logMean f r = n) :
    (∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f m r t) =
      (2 * Real.pi : ℂ) * (f ^ m).coeff n * (r : ℂ) ^ n / (f.eval r : ℝ) ^ m := by
  have he (t : ℝ) : saddleIntegrand f m r t =
      ((f ^ m).eval₂ Complex.ofRealHom ((r : ℂ) * Complex.exp (t * Complex.I)) *
        Complex.exp (-(n : ℂ) * Complex.I * t)) / (f.eval r : ℝ) ^ m := by
    simp only [saddleIntegrand, eval₂_pow, hmn, Complex.ofReal_natCast, div_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, polynomial_coeff_circle]

private lemma exp_circle_off_positive {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ((r : ℂ) * Complex.exp (t * Complex.I)).im ≠ 0 ∨
      ((r : ℂ) * Complex.exp (t * Complex.I)).re < 0 := by
  by_contra h
  push Not at h
  have hsin : Real.sin t = 0 := by
    have hi := h.1
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im] at hi
    exact (mul_eq_zero.mp hi).resolve_left hr.ne'
  have hcos : 0 ≤ Real.cos t := by
    have hr' := h.2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re] at hr'
    exact nonneg_of_mul_nonneg_right hr' hr
  have hcos1 : Real.cos t = 1 := by
    have he := Real.sin_sq_add_cos_sq t
    rw [hsin, zero_pow (by omega : 2 ≠ 0), zero_add] at he
    nlinarith
  have htb : -(2 * Real.pi) < t ∧ t < 2 * Real.pi := by constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
  exact ht0 ((Real.cos_eq_one_iff_of_lt_of_lt htb.1 htb.2).mp hcos1)

private lemma saddle_arc_uniform {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b η : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hηπ : η ≤ Real.pi) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ r ∈ Set.Icc a b, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      η ≤ |t| → ∀ m : ℕ, ‖saddleIntegrand f m r t‖ ≤ q ^ m := by
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ ((Set.Icc (-Real.pi) Real.pi) ∩ {t | η ≤ |t|})
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
  have hSn : S.Nonempty := ⟨(a, Real.pi), ⟨⟨le_rfl, hab⟩, ⟨⟨by linarith [Real.pi_pos], le_rfl⟩,
    by simpa only [Set.mem_ofPred_eq, abs_of_pos Real.pi_pos] using hηπ⟩⟩⟩
  let F : ℝ × ℝ → ℝ := fun p =>
    ‖f.eval₂ Complex.ofRealHom ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))‖ / f.eval p.1
  have hFc : ContinuousOn F S := by
    apply ContinuousOn.div
    · change ContinuousOn (fun p : ℝ × ℝ => ‖aeval ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) f‖) S
      fun_prop
    · fun_prop
    · intro p hp
      exact (stronglyPositive_eval_pos hf (ha.trans_le hp.1.1)).ne'
  obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hSn hFc
  have hp0 : 0 < p.1 := ha.trans_le hp.1.1
  have ht0 : p.2 ≠ 0 := by
    intro h
    have he : η ≤ |p.2| := hp.2.2
    rw [h, abs_zero] at he
    exact not_le_of_gt hη he
  have hFp : F p < 1 := by
    rw [div_lt_one (stronglyPositive_eval_pos hf hp0)]
    have hi := hf.2 _ (exp_circle_off_positive hp0 hp.2.1 ht0)
    simpa only [norm_mul, Complex.norm_of_nonneg hp0.le, Complex.norm_exp_ofReal_mul_I, mul_one] using hi
  refine ⟨F p, div_nonneg (norm_nonneg _) (stronglyPositive_eval_pos hf hp0).le, hFp, ?_⟩
  intro r hr t ht hηt m
  have hr0 : 0 < r := ha.trans_le hr.1
  rw [saddleIntegrand_norm hf hr0]
  apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (stronglyPositive_eval_pos hf hr0).le)
  exact hmax (show (r, t) ∈ S from ⟨hr, ht, hηt⟩)

private lemma saddle_local_gaussian_bound {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ Real.pi ∧ 0 < c ∧
      ∀ r ∈ Set.Icc a b, ∀ t : ℝ, |t| ≤ η → ∀ m : ℕ,
        ‖saddleIntegrand f m r t‖ ≤ Real.exp (-c * m * t ^ 2) := by
  have hvc : ContinuousOn (logVariance f) (Set.Icc a b) :=
    (logVariance_continuousOn hf).mono (fun r hr => ha.trans_le hr.1)
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hvc
  let v := logVariance f r₀
  have hv : 0 < v := stronglyPositive_logVariance_pos hf (ha.trans_le hr₀.1)
  obtain ⟨R, hR, hquad⟩ := radialLog_uniform_quadratic hf ha hab (show 0 < v / 4 by positivity)
  let η := min (R / 2) Real.pi
  have hη : 0 < η := lt_min (by positivity) Real.pi_pos
  refine ⟨η, v / 4, hη, min_le_right _ _, by positivity, ?_⟩
  intro r hr t ht m
  have htR : ‖(t : ℂ) * Complex.I‖ < R := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact ht.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hq := hquad r hr ((t : ℂ) * Complex.I) htR
  have hn : ‖(t : ℂ) * Complex.I‖ ^ 2 = t ^ 2 := by simp [sq_abs]
  have hs : ((t : ℂ) * Complex.I) ^ 2 = -(t ^ 2 : ℝ) := by
    rw [mul_pow, Complex.I_sq, mul_neg_one, Complex.ofReal_pow]
  have hqr : (radialLog f r ((t : ℂ) * Complex.I)).re + logVariance f r / 2 * t ^ 2 ≤ v / 4 * t ^ 2 := by
    have hre := (Complex.re_le_norm (radialLog f r ((t : ℂ) * Complex.I) -
      (logVariance f r : ℂ) / 2 * ((t : ℂ) * Complex.I) ^ 2)).trans hq.1
    rw [hn, hs] at hre
    simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_div, mul_zero,
      sub_zero, mul_neg, sub_neg_eq_add] using hre
  have hvr : v ≤ logVariance f r := hmin hr
  have hreal : (radialLog f r ((t : ℂ) * Complex.I)).re ≤ -(v / 4) * t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hvr (sq_nonneg t)]
  rw [saddleIntegrand_exp (stronglyPositive_eval_pos hf (ha.trans_le hr.1)) hq.2,
    Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hh := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

private lemma sqrt_cast_tendsto (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) :
    Tendsto (fun k => Real.sqrt (M k : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)

private lemma sqrt_cast_div_tendsto_zero (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) (x : ℝ) :
    Tendsto (fun k => x / Real.sqrt (M k : ℝ)) atTop (nhds 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    tendsto_const_nhds.mul (sqrt_cast_tendsto M hM).inv_tendsto_atTop

private lemma scaled_radialLog_tendsto {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Icc a b) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc a b) (hrt : Tendsto r atTop (nhds r₀)) (x : ℝ) :
    Tendsto (fun k => (M k : ℂ) * radialLog f (r k)
      ((x / Real.sqrt (M k : ℝ) : ℝ) * Complex.I)) atTop
      (nhds (-(logVariance f r₀ : ℂ) / 2 * (x : ℂ) ^ 2)) := by
  let w (k : ℕ) : ℂ := (x / Real.sqrt (M k : ℝ) : ℝ) * Complex.I
  have hw : Tendsto w atTop (nhds 0) := by
    simpa only [w, Function.comp_def, Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp (sqrt_cast_div_tendsto_zero M hM x)).mul_const Complex.I
  have hMev : ∀ᶠ k in atTop, 0 < M k := hM.eventually (eventually_gt_atTop 0)
  have hprod : ∀ᶠ k in atTop, (M k : ℂ) * w k ^ 2 = -(x : ℂ) ^ 2 := by
    filter_upwards [hMev] with k hk
    have hsq : Real.sqrt (M k : ℝ) ^ 2 = (M k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs : Real.sqrt (M k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
    have hmc : (M k : ℂ) = (Real.sqrt (M k : ℝ) : ℂ) ^ 2 := by exact_mod_cast hsq.symm
    dsimp only [w]
    rw [hmc, mul_pow, Complex.I_sq, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hs]
  have herr : Tendsto (fun k => (M k : ℂ) *
      (radialLog f (r k) (w k) - (logVariance f (r k) : ℂ) / 2 * w k ^ 2)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    let e := ε / (2 * (x ^ 2 + 1))
    have he : 0 < e := div_pos hε (by positivity)
    obtain ⟨R, hR, hquad⟩ := radialLog_uniform_quadratic hf ha hab he
    have hwev : ∀ᶠ k in atTop, ‖w k‖ < R :=
      hw.norm.eventually (by simpa only [norm_zero] using (eventually_lt_nhds hR))
    filter_upwards [hwev, hMev, hprod] with k hkw hk hkp
    have hq := (hquad (r k) (hr k) (w k) hkw).1
    have heq : (M k : ℝ) * ‖w k‖ ^ 2 = x ^ 2 := by
      have he := congrArg norm hkp
      simpa only [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] using he
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast]
    have hmul := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (M k) : (0 : ℝ) ≤ M k)
    have hsmall : e * x ^ 2 < ε := by
      dsimp only [e]
      have hp : 0 < 2 * (x ^ 2 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
      nlinarith [sq_nonneg x]
    nlinarith
  have hvt : Tendsto (fun k => (logVariance f (r k) : ℂ)) atTop (nhds (logVariance f r₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((logVariance_continuousOn hf).continuousAt (isOpen_Ioi.mem_nhds (ha.trans_le hr₀.1))).tendsto.comp hrt)
  have hmain : Tendsto (fun k => (M k : ℂ) * ((logVariance f (r k) : ℂ) / 2 * w k ^ 2))
      atTop (nhds (-(logVariance f r₀ : ℂ) / 2 * (x : ℂ) ^ 2)) := by
    have he : (fun k => (logVariance f (r k) : ℂ) / 2 * (-(x : ℂ) ^ 2)) =ᶠ[atTop]
        (fun k => (M k : ℂ) * ((logVariance f (r k) : ℂ) / 2 * w k ^ 2)) := by
      filter_upwards [hprod] with k hk
      rw [← hk]
      ring
    apply Tendsto.congr' he
    simpa only [mul_neg, neg_div, neg_mul] using (hvt.div_const 2).mul_const (-(x : ℂ) ^ 2)
  have hsum := herr.add hmain
  convert hsum using 1
  · ext k
    dsimp [w]
    ring
  · simp only [zero_add]

private lemma saddle_scaled_integrand_tendsto {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Icc a b) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc a b) (hrt : Tendsto r atTop (nhds r₀)) (x : ℝ) :
    Tendsto (fun k => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ))) atTop
      (nhds (Complex.exp (-(logVariance f r₀ : ℂ) / 2 * (x : ℂ) ^ 2))) := by
  have hlim := Complex.continuous_exp.continuousAt.tendsto.comp
    (scaled_radialLog_tendsto hf ha hab hM hr hr₀ hrt x)
  obtain ⟨R, hR, hquad⟩ := radialLog_uniform_quadratic hf ha hab (show (0 : ℝ) < 1 by norm_num)
  have hw : Tendsto (fun k => (x / Real.sqrt (M k : ℝ) : ℝ) * Complex.I) atTop (nhds (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp (sqrt_cast_div_tendsto_zero M hM x)).mul_const Complex.I
  have heq : (fun k => Complex.exp ((M k : ℂ) * radialLog f (r k)
      ((x / Real.sqrt (M k : ℝ) : ℝ) * Complex.I))) =ᶠ[atTop]
      (fun k => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ))) := by
    filter_upwards [hw.norm.eventually (by simpa only [norm_zero] using (eventually_lt_nhds hR))] with k hk
    exact (saddleIntegrand_exp (stronglyPositive_eval_pos hf (ha.trans_le (hr k).1))
      (hquad _ (hr k) _ hk).2 _).symm
  exact Tendsto.congr' heq hlim

private lemma scaled_gaussian_core_tendsto {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b η c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hc : 0 < c)
    (hbound : ∀ r ∈ Set.Icc a b, ∀ t : ℝ, |t| ≤ η → ∀ m : ℕ,
      ‖saddleIntegrand f m r t‖ ≤ Real.exp (-c * m * t ^ 2))
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Icc a b) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc a b) (hrt : Tendsto r atTop (nhds r₀)) :
    Tendsto (fun k =>
      ∫ x : ℝ, (Set.Ioo (-η * Real.sqrt (M k : ℝ)) (η * Real.sqrt (M k : ℝ))).indicator
        (fun x => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ))) x) atTop
      (nhds (Real.sqrt (Real.pi / (logVariance f r₀ / 2)) : ℂ)) := by
  let F (k : ℕ) : ℝ → ℂ :=
    (Set.Ioo (-η * Real.sqrt (M k : ℝ)) (η * Real.sqrt (M k : ℝ))).indicator
      (fun x => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ)))
  let g (x : ℝ) : ℂ := Complex.exp (-(logVariance f r₀ : ℂ) / 2 * (x : ℂ) ^ 2)
  have hMev : ∀ᶠ k in atTop, 0 < M k := hM.eventually (eventually_gt_atTop 0)
  have hFmeas : ∀ k, MeasureTheory.AEStronglyMeasurable (F k) MeasureTheory.volume := by
    intro k
    apply MeasureTheory.AEStronglyMeasurable.indicator _ measurableSet_Ioo
    have hc : Continuous (fun x => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ))) :=
      (saddleIntegrand_continuous _ _ _).comp (continuous_id.div_const _)
    exact hc.aestronglyMeasurable
  have hFbound : ∀ᶠ k in atTop, ∀ᵐ x : ℝ, ‖F k x‖ ≤ Real.exp (-c * x ^ 2) := by
    filter_upwards [hMev] with k hk
    apply MeasureTheory.ae_of_all
    intro x
    by_cases hx : x ∈ Set.Ioo (-η * Real.sqrt (M k : ℝ)) (η * Real.sqrt (M k : ℝ))
    · have hs : 0 < Real.sqrt (M k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
      have ht : |x / Real.sqrt (M k : ℝ)| ≤ η := by
        rw [abs_le]
        exact ⟨(le_div_iff₀ hs).mpr (by linarith [hx.1]), (div_le_iff₀ hs).mpr hx.2.le⟩
      have h := hbound (r k) (hr k) _ ht (M k)
      have he : -c * (M k : ℝ) * (x / Real.sqrt (M k : ℝ)) ^ 2 = -c * x ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
      simpa only [F, Set.indicator_of_mem hx, he] using h
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact (Real.exp_pos _).le
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun k => F k x) atTop (nhds (g x)) := by
    apply MeasureTheory.ae_of_all
    intro x
    have hηtop : Tendsto (fun k => η * Real.sqrt (M k : ℝ)) atTop atTop :=
      (sqrt_cast_tendsto M hM).const_mul_atTop hη
    have hmem : ∀ᶠ k in atTop, x ∈ Set.Ioo (-η * Real.sqrt (M k : ℝ)) (η * Real.sqrt (M k : ℝ)) := by
      filter_upwards [hηtop.eventually (eventually_gt_atTop |x|)] with k hk
      have habs := abs_le.mp (le_refl |x|)
      constructor <;> linarith
    have heq : (fun k => saddleIntegrand f (M k) (r k) (x / Real.sqrt (M k : ℝ))) =ᶠ[atTop]
        (fun k => F k x) := by
      filter_upwards [hmem] with k hk
      simp only [F, Set.indicator_of_mem hk]
    exact Tendsto.congr' heq (saddle_scaled_integrand_tendsto hf ha hab hM hr hr₀ hrt x)
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => Real.exp (-c * x ^ 2)) (Filter.Eventually.of_forall hFmeas) hFbound
      (integrable_exp_neg_mul_sq hc) hlim
  have hg : (∫ x : ℝ, g x) = (Real.sqrt (Real.pi / (logVariance f r₀ / 2)) : ℂ) := by
    have heq (x : ℝ) : g x = (Real.exp (-(logVariance f r₀ / 2) * x ^ 2) : ℂ) := by
      dsimp [g]
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp_rw [heq]
    rw [integral_complex_ofReal, integral_gaussian]
  simpa only [hg] using h

private lemma core_scaling_identity (F : ℝ → ℂ) {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    (∫ x : ℝ, (Set.Ioo (-η * s) (η * s)).indicator (fun x => F (x / s)) x) =
      (s : ℂ) * ∫ t : ℝ in -η..η, F t := by
  have he : (fun x : ℝ => (Set.Ioo (-η * s) (η * s)).indicator (fun x => F (x / s)) x) =
      (fun x => (Set.Ioo (-η) η).indicator F (x / s)) := by
    funext x
    have hmem : x ∈ Set.Ioo (-η * s) (η * s) ↔ x / s ∈ Set.Ioo (-η) η := by
      simp only [Set.mem_Ioo, div_lt_iff₀ hs, lt_div_iff₀ hs]
    by_cases hx : x ∈ Set.Ioo (-η * s) (η * s)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
  rw [he, MeasureTheory.Measure.integral_comp_div, abs_of_pos hs,
    MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -η ≤ η)]
  exact Complex.real_smul

private lemma sqrt_geometric_tendsto_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun k => Real.sqrt (M k : ℝ) * q ^ M k) atTop (nhds 0) := by
  have h : Tendsto (fun k => (M k : ℝ) * q ^ M k) atTop (nhds 0) :=
    (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).comp hM
  apply squeeze_zero' (Filter.Eventually.of_forall (fun k => by positivity)) _ h
  filter_upwards [hM.eventually (eventually_ge_atTop 1)] with k hk
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
  have hn : (1 : ℝ) ≤ M k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (Nat.cast_nonneg (M k) : (0 : ℝ) ≤ M k)
  nlinarith [Real.sqrt_nonneg (M k : ℝ)]

private lemma saddle_integral_minus_core_bound {f : ℝ[X]} (_hf : StronglyPositiveOnCircles f)
    {a b η q : ℝ} (_ha : 0 < a) (hη : 0 < η) (hηπ : η ≤ Real.pi)
    (hbound : ∀ r ∈ Set.Icc a b, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      η ≤ |t| → ∀ m : ℕ, ‖saddleIntegrand f m r t‖ ≤ q ^ m)
    (m : ℕ) {r : ℝ} (hr : r ∈ Set.Icc a b) :
    ‖(∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f m r t) -
        ∫ t : ℝ in -η..η, saddleIntegrand f m r t‖ ≤
      2 * Real.pi * q ^ m := by
  have hc := saddleIntegrand_continuous f m r
  have hs : (∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f m r t) =
      (∫ t : ℝ in -Real.pi..-η, saddleIntegrand f m r t) +
        (∫ t : ℝ in -η..η, saddleIntegrand f m r t) +
          ∫ t : ℝ in η..Real.pi, saddleIntegrand f m r t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hneg : ‖∫ t : ℝ in -Real.pi..-η, saddleIntegrand f m r t‖ ≤ q ^ m * (Real.pi - η) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -η)
      (f := saddleIntegrand f m r) (C := q ^ m) (fun t ht => ?_)
    · simpa only [neg_sub_neg, abs_of_nonneg (sub_nonneg.mpr hηπ)] using h
    · rw [Set.uIoc_of_le (by linarith)] at ht
      apply hbound r hr t ⟨ht.1.le, by linarith [ht.2]⟩ _ m
      rw [abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.2]
  have hpos : ‖∫ t : ℝ in η..Real.pi, saddleIntegrand f m r t‖ ≤ q ^ m * (Real.pi - η) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := Real.pi)
      (f := saddleIntegrand f m r) (C := q ^ m) (fun t ht => ?_)
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hηπ)] using h
    · rw [Set.uIoc_of_le hηπ] at ht
      apply hbound r hr t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩ _ m
      rw [abs_of_pos (hη.trans ht.1)]
      exact ht.1.le
  have hq : 0 ≤ q ^ m := by
    have h := hbound r hr Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by simpa only [abs_of_pos Real.pi_pos] using hηπ) m
    exact (norm_nonneg _).trans h
  rw [hs]
  have hid : (∫ t : ℝ in -Real.pi..-η, saddleIntegrand f m r t) +
      (∫ t : ℝ in -η..η, saddleIntegrand f m r t) +
      (∫ t : ℝ in η..Real.pi, saddleIntegrand f m r t) -
      (∫ t : ℝ in -η..η, saddleIntegrand f m r t) =
      (∫ t : ℝ in -Real.pi..-η, saddleIntegrand f m r t) +
      (∫ t : ℝ in η..Real.pi, saddleIntegrand f m r t) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans (by nlinarith)

private lemma saddle_integral_scaled_tendsto {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ k, r k ∈ Set.Icc a b) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Icc a b) (hrt : Tendsto r atTop (nhds r₀)) :
    Tendsto (fun k => (Real.sqrt (M k : ℝ) : ℂ) *
      ∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f (M k) (r k) t) atTop
      (nhds (Real.sqrt (Real.pi / (logVariance f r₀ / 2)) : ℂ)) := by
  obtain ⟨η, c, hη, hηπ, hc, hbound⟩ := saddle_local_gaussian_bound hf ha hab
  obtain ⟨q, hq0, hq1, harc⟩ := saddle_arc_uniform hf ha hab hη hηπ
  have hcore := scaled_gaussian_core_tendsto hf ha hab hη hc hbound hM hr hr₀ hrt
  have hMev : ∀ᶠ k in atTop, 0 < M k := hM.eventually (eventually_gt_atTop 0)
  have hc' : Tendsto (fun k => (Real.sqrt (M k : ℝ) : ℂ) *
      ∫ t : ℝ in -η..η, saddleIntegrand f (M k) (r k) t) atTop
      (nhds (Real.sqrt (Real.pi / (logVariance f r₀ / 2)) : ℂ)) := by
    apply Tendsto.congr' _ hcore
    filter_upwards [hMev] with k hk
    exact core_scaling_identity _ hη (Real.sqrt_pos.mpr (by exact_mod_cast hk))
  have htail : Tendsto (fun k => (Real.sqrt (M k : ℝ) : ℂ) *
      ((∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f (M k) (r k) t) -
        ∫ t : ℝ in -η..η, saddleIntegrand f (M k) (r k) t)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (sqrt_geometric_tendsto_zero hq0 hq1 hM).const_mul (2 * Real.pi)
    apply squeeze_zero (fun k => norm_nonneg _) _ (by simpa only [mul_zero] using h)
    intro k
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hb := saddle_integral_minus_core_bound hf ha hη hηπ harc (M k) (hr k)
    have hmul := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (M k : ℝ))
    nlinarith
  have hsum := htail.add hc'
  convert hsum using 1
  · ext k
    ring
  · simp only [zero_add]

private lemma saddle_integral_eventually_pos {f : ℝ[X]} (hf : StronglyPositiveOnCircles f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ r ∈ Set.Icc a b,
      0 < (∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f m r t).re := by
  classical
  by_contra hn
  push Not at hn
  choose m hm r hr hnpos using hn
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨r₀, hr₀, φ, hφ, hrt⟩ := isCompact_Icc.tendsto_subseq hr
  have hM : Tendsto (m ∘ φ) atTop atTop := hmt.comp hφ.tendsto_atTop
  have hlim := saddle_integral_scaled_tendsto hf ha hab hM (fun k => hr (φ k)) hr₀ hrt
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hpos : 0 < Real.sqrt (Real.pi / (logVariance f r₀ / 2)) :=
    Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos (stronglyPositive_logVariance_pos hf (ha.trans_le hr₀.1))))
  have he : ∀ᶠ k in atTop, 0 < ((Real.sqrt (m (φ k) : ℝ) : ℂ) *
      ∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f (m (φ k)) (r (φ k)) t).re :=
    hlimR.eventually (eventually_gt_nhds hpos)
  obtain ⟨k, hk⟩ := he.exists
  have hnon : ((Real.sqrt (m (φ k) : ℝ) : ℂ) *
      ∫ t : ℝ in -Real.pi..Real.pi, saddleIntegrand f (m (φ k)) (r (φ k)) t).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (hnpos (φ k))
  exact not_lt_of_ge hnon hk

private lemma interior_coeff_eventually_positive {f : ℝ[X]} (hf : StronglyPositiveOnCircles f)
    (h0 : 0 < f.coeff 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ,
      δ * m ≤ n → (n : ℝ) ≤ (f.natDegree - δ) * m → 0 < (f ^ m).coeff n := by
  let ε := min (δ / 2) ((f.natDegree : ℝ) / 4)
  have hd : 0 < f.natDegree := by
    by_contra hn
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hn)
    have h := hf.2 (-1) (Or.inr (by norm_num))
    rw [he] at h
    simp only [eval₂_C, eval_C, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at h
    exact not_lt_of_ge (le_abs_self _) h
  have hdR : (0 : ℝ) < f.natDegree := by exact_mod_cast hd
  have hε : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (by linarith)
  have hεd : 2 * ε < f.natDegree := by
    have he := min_le_right (δ / 2) ((f.natDegree : ℝ) / 4)
    linarith
  obtain ⟨a, b, ha, hab, hsaddle⟩ := saddle_radius_compact hf h0 hε hεd
  obtain ⟨M, hM⟩ := saddle_integral_eventually_pos hf ha hab
  refine ⟨max M 1, ?_⟩
  intro m hm n hn hn'
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hα : ε ≤ (n : ℝ) / m := hεδ.trans ((le_div_iff₀ hmR).mpr hn)
  have hα' : (n : ℝ) / m ≤ f.natDegree - ε :=
    ((div_le_iff₀ hmR).mpr hn').trans (by linarith)
  obtain ⟨r, hr, heq⟩ := hsaddle _ hα hα'
  have hr0 : 0 < r := ha.trans_le hr.1
  have hmn : (m : ℝ) * logMean f r = n := by rw [heq]; field_simp
  have hi := hM m (le_trans (le_max_left _ _) hm) r hr
  rw [saddleIntegrand_coeff (stronglyPositive_eval_pos hf hr0) m n hmn] at hi
  have he : ((2 * Real.pi : ℂ) * (f ^ m).coeff n * (r : ℂ) ^ n / (f.eval r : ℝ) ^ m).re =
      (2 * Real.pi * (f ^ m).coeff n * r ^ n / (f.eval r) ^ m : ℝ) := by
    norm_cast
  rw [he] at hi
  have hp : 0 < 2 * Real.pi * r ^ n / (f.eval r) ^ m := by
    exact div_pos (mul_pos Real.two_pi_pos (pow_pos hr0 n))
      (pow_pos (stronglyPositive_eval_pos hf hr0) m)
  have hi' : 0 < (2 * Real.pi * r ^ n / (f.eval r) ^ m) * (f ^ m).coeff n := by
    convert hi using 1
    ring
  exact pos_of_mul_pos_right hi' hp.le

private lemma reverse_pow_real (f : ℝ[X]) (m : ℕ) : (f ^ m).reverse = f.reverse ^ m := by
  induction m with
  | zero => simp only [pow_zero]; exact reverse_C 1
  | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

private lemma strong_cover_eventuallyNonnegative {f : ℝ[X]} (hs : StronglyPositiveOnCircles f)
    (hc : PositiveCoeffCover f) : EventuallyPowCoeffNonneg f := by
  obtain ⟨δ₁, hδ₁, hleft⟩ := boundary_nonnegative hc.1 hc.2.2.1
  obtain ⟨δ₂, hδ₂, hright⟩ := boundary_nonnegative
    (by simpa only [coeff_zero_reverse] using hc.2.1) hc.2.2.2
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨M, hmid⟩ := interior_coeff_eventually_positive hs hc.1 hδ
  refine ⟨max M 1, ?_⟩
  intro m hm n
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hM : M ≤ m := le_trans (le_max_left _ _) hm
  have hmn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  by_cases hnmax : f.natDegree * m < n
  · have hd : (f ^ m).natDegree < n := by simpa only [natDegree_pow, Nat.mul_comm m] using hnmax
    rw [coeff_eq_zero_of_natDegree_lt hd]
  have hnle : n ≤ f.natDegree * m := Nat.le_of_not_gt hnmax
  by_cases hlow : (n : ℝ) ≤ δ₁ * m
  · exact hleft m hm1 n hlow
  by_cases hhigh : ((f.natDegree * m - n : ℕ) : ℝ) ≤ δ₂ * m
  · have h := hright m hm1 (f.natDegree * m - n) hhigh
    rw [← reverse_pow_real, coeff_reverse, natDegree_pow, Nat.mul_comm m,
      revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hnle] at h
    exact h
  have hlow' : δ * m ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hmn).trans (le_of_lt (lt_of_not_ge hlow))
  have hhigh' : (n : ℝ) ≤ (f.natDegree - δ) * m := by
    have he : ((f.natDegree * m - n : ℕ) : ℝ) = (f.natDegree : ℝ) * m - n := by
      rw [Nat.cast_sub hnle, Nat.cast_mul]
    have hh := lt_of_not_ge hhigh
    rw [he] at hh
    have hd := mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) hmn
    change δ * (m : ℝ) ≤ δ₂ * m at hd
    nlinarith
  exact (hmid m hM n hlow' hhigh').le

private lemma classification_eventuallyNonnegative {f : ℝ[X]}
    (h : ∃ (k l : ℕ) (g : ℝ[X]), f = X ^ k * g.comp (X ^ l) ∧
      StronglyPositiveOnCircles g ∧ PositiveCoeffCover g) : EventuallyPowCoeffNonneg f := by
  obtain ⟨k, l, g, rfl, hs, hc⟩ := h
  apply (eventuallyNonnegative_X_pow_mul_iff k _).mpr
  rcases l.eq_zero_or_pos with rfl | hl
  · have hp : 0 < g.eval 1 := stronglyPositive_eval_pos hs zero_lt_one
    rw [pow_zero, comp_one]
    apply eventuallyPowCoeffNonneg_of_coeff_nonneg
    intro n
    rw [coeff_C]
    split_ifs
    · exact hp.le
    · exact le_rfl
  · exact (eventuallyNonnegative_expand_iff hl g).mpr (strong_cover_eventuallyNonnegative hs hc)

/-- Theorem 3 of Michelen and Sahasrabudhe: classification of nonconstant real polynomials
whose sufficiently high powers have only nonnegative coefficients. The iff is: `f` is eventually
nonnegative exactly when there are naturals `k, l` (with `l = 0` available, e.g. for monomials)
and a polynomial `g` with `f = X ^ k * g.comp (X ^ l)`, `StronglyPositiveOnCircles g`, and
`PositiveCoeffCover g`. -/
public theorem eventuallyPowCoeffNonneg_iff (f : ℝ[X]) (hf : ¬ ∃ a : ℝ, f = C a) :
    EventuallyPowCoeffNonneg f ↔
      ∃ (k l : ℕ) (g : ℝ[X]), f = X ^ k * g.comp (X ^ l) ∧
        StronglyPositiveOnCircles g ∧ PositiveCoeffCover g := by
  constructor
  · intro he
    apply eventuallyNonnegative_classification_forward_nat he
    intro hzero
    exact hf ⟨0, by simpa only [C_0] using hzero⟩
  · exact classification_eventuallyNonnegative

end Polynomial
