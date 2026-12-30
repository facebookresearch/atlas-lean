/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Algebra.Polynomial

/-! # Integrability and summability of exponential polynomials

Forward shifts preserve both integrability on the half-line and absolute summability.
Subtracting a multiple of the original function from its forward shift lowers the degree
at the matching shift factor, while preserving nonzero terms at distinct shift factors.
This isolates each nonzero term without estimates on cancellations between exponents.
-/

namespace MathlibExt.Analysis.Control.ExponentialPolynomialIntegrability

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

private noncomputable def shiftPolynomial (c a b : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  C a * p.comp (X + C c) - C b * p

private lemma shiftPolynomial_zero (c a b : ℂ) : shiftPolynomial c a b 0 = 0 := by
  simp [shiftPolynomial]

private lemma eval_shiftPolynomial (c a b z : ℂ) (p : Polynomial ℂ) :
    (shiftPolynomial c a b p).eval z = a * p.eval (z + c) - b * p.eval z := by
  simp [shiftPolynomial, eval_comp]

private lemma coeff_shiftPolynomial (c a b : ℂ) (p : Polynomial ℂ) :
    (shiftPolynomial c a b p).coeff p.natDegree = (a - b) * p.leadingCoeff := by
  have hd : (p.comp (X + C c)).natDegree = p.natDegree := by
    simp [Polynomial.natDegree_comp]
  have hl : (p.comp (X + C c)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp)]
    simp
  rw [shiftPolynomial, coeff_sub, coeff_C_mul, coeff_C_mul, ← hd, coeff_natDegree, hl,
    hd, coeff_natDegree, sub_mul]

private lemma shiftPolynomial_ne_zero {c a b : ℂ} {p : Polynomial ℂ}
    (hab : a ≠ b) (hp : p ≠ 0) : shiftPolynomial c a b p ≠ 0 := by
  intro h
  have : (a - b) * p.leadingCoeff = 0 := by
    rw [← coeff_shiftPolynomial c a b p, h, coeff_zero]
  exact mul_ne_zero (sub_ne_zero.mpr hab) (leadingCoeff_ne_zero.mpr hp) this

private lemma shiftPolynomial_degree_lt {c a : ℂ} {p : Polynomial ℂ} :
    (shiftPolynomial c a a p).degree < (p.natDegree : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rcases hm.eq_or_lt with rfl | hm
  · simp [coeff_shiftPolynomial]
  · simp [shiftPolynomial, coeff_eq_zero_of_natDegree_lt hm,
      coeff_eq_zero_of_natDegree_lt (p := p.comp (X + C c))
        (by simpa [Polynomial.natDegree_comp] using hm)]

section Isolation

variable {ι α : Type*} [Fintype ι]
variable (x : α → ℂ) (mode : ι → α → ℂ) (factor : ι → ℂ)
variable (shift : α → α) (c : ℂ) (Good : (α → ℂ) → Prop)

private def modeSum (p : ι → Polynomial ℂ) (t : α) : ℂ := ∑ i, (p i).eval (x t) * mode i t

private lemma modeSum_shift (p : ι → Polynomial ℂ) (z : ℂ)
    (hx : ∀ t, x (shift t) = x t + c)
    (hm : ∀ i t, mode i (shift t) = factor i * mode i t) :
    (fun t => modeSum x mode p (shift t) - z * modeSum x mode p t) =
      modeSum x mode (fun i => shiftPolynomial c (factor i) z (p i)) := by
  funext t
  simp only [modeSum, hx, hm, eval_shiftPolynomial, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Repeatedly apply the shift difference at `j` until its coefficient vanishes.
-- Already-zero coefficients stay zero, and the distinguished `i` stays nonzero.
private lemma eliminateMode {i j : ι} (hij : factor i ≠ factor j)
    (hx : ∀ t, x (shift t) = x t + c)
    (hm : ∀ k t, mode k (shift t) = factor k * mode k t)
    (hGood : ∀ (f : α → ℂ) z, Good f → Good (fun t => f (shift t) - z * f t))
    (p : ι → Polynomial ℂ) (hp : p i ≠ 0) (hg : Good (modeSum x mode p)) :
    ∃ q : ι → Polynomial ℂ, Good (modeSum x mode q) ∧ q i ≠ 0 ∧ q j = 0 ∧
      ∀ k, p k = 0 → q k = 0 := by
  suffices aux : ∀ (n : ℕ) (p : ι → Polynomial ℂ), (p j).degree < (n : WithBot ℕ) →
      p i ≠ 0 → Good (modeSum x mode p) → ∃ q : ι → Polynomial ℂ, Good (modeSum x mode q) ∧
        q i ≠ 0 ∧ q j = 0 ∧ ∀ k, p k = 0 → q k = 0 from
    aux _ p ((degree_le_natDegree (p := p j)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))) hp hg
  intro n p hn hp hg
  induction n generalizing p with
  | zero =>
    have hj : p j = 0 := by
      by_contra h
      rw [degree_eq_natDegree h] at hn
      exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le (p j).natDegree))) hn
    exact ⟨p, hg, hp, hj, fun _ h => h⟩
  | succ n ih =>
    by_cases hj : p j = 0
    · exact ⟨p, hg, hp, hj, fun _ h => h⟩
    let p' k := shiftPolynomial c (factor k) (factor j) (p k)
    have hdeg : (p j).natDegree ≤ n := by
      exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hj).mpr hn)
    have hn' : (p' j).degree < (n : WithBot ℕ) :=
      shiftPolynomial_degree_lt.trans_le (WithBot.coe_le_coe.mpr hdeg)
    have hg' : Good (modeSum x mode p') := by
      rw [← modeSum_shift x mode factor shift c p (factor j) hx hm]
      exact hGood _ _ hg
    obtain ⟨q, hqg, hqi, hqj, hq⟩ :=
      ih p' hn' (shiftPolynomial_ne_zero hij hp) hg'
    exact ⟨q, hqg, hqi, hqj, fun k hk => hq k (by simp [p', hk, shiftPolynomial_zero])⟩

private lemma isolateMode {i : ι} (hf : ∀ j, factor j = factor i → j = i)
    (hx : ∀ t, x (shift t) = x t + c)
    (hm : ∀ k t, mode k (shift t) = factor k * mode k t)
    (hGood : ∀ (f : α → ℂ) z, Good f → Good (fun t => f (shift t) - z * f t))
    {p : ι → Polynomial ℂ} (hp : p i ≠ 0) (hg : Good (modeSum x mode p)) :
    ∃ q : Polynomial ℂ, q ≠ 0 ∧ Good (fun t => q.eval (x t) * mode i t) := by
  classical
  have hkill (s : Finset ι) (hi : i ∉ s) :
      ∃ q : ι → Polynomial ℂ, Good (modeSum x mode q) ∧ q i ≠ 0 ∧ ∀ j ∈ s, q j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨p, hg, hp, by simp⟩
    | @insert j s hj ih =>
      have hne : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨q, hqg, hqi, hqs⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
      obtain ⟨r, hrg, hri, hrj, hr⟩ :=
        eliminateMode x mode factor shift c Good (fun h => hne (hf j h.symm).symm) hx hm hGood
          q hqi hqg
      refine ⟨r, hrg, hri, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hrj
      · exact hr k (hqs k hk)
  obtain ⟨q, hqg, hqi, hq⟩ := hkill (Finset.univ.erase i) (Finset.notMem_erase _ _)
  refine ⟨q i, hqi, ?_⟩
  convert hqg using 1
  funext t
  symm
  exact Finset.sum_eq_single i (fun j _ hji => by
    simp [hq j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)]) (by simp)

end Isolation

private lemma integrableOn_forwardShift {f : ℝ → ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hf : IntegrableOn f (Ici 0)) : IntegrableOn (fun t => f (t + h)) (Ici 0) := by
  have hm := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage
    (s := Ici 0) measurableSet_Ici
  have hi := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  exact IntegrableOn.mono_set hi (fun t ht => add_nonneg ht hh)

-- Choose the shift small enough to avoid aliasing between the complex exponents.
private lemma exists_injective_exp_shift {ι : Type*} [Finite ι] (lam : ι → ℂ)
    (hlam : Function.Injective lam) :
    ∃ h : ℝ, 0 < h ∧ Function.Injective (fun i => Complex.exp (lam i * (h : ℂ))) := by
  classical
  let := Fintype.ofFinite ι
  let M : ℝ := ∑ i, |(lam i).im|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let h := Real.pi / (M + 1)
  have hm : 0 < M + 1 := by positivity
  have hh : 0 < h := div_pos Real.pi_pos hm
  have him (i : ι) : |(lam i * (h : ℂ)).im| < Real.pi := by
    have hi : |(lam i).im| ≤ M :=
      Finset.single_le_sum (fun j _ => abs_nonneg (lam j).im) (Finset.mem_univ i)
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      abs_mul, abs_of_pos hh]
    change |(lam i).im| * (Real.pi / (M + 1)) < Real.pi
    rw [← mul_div_assoc, div_lt_iff₀ hm, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (hi.trans_lt (lt_add_one M)) Real.pi_pos
  refine ⟨h, hh, fun i j hij => hlam (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne') ?_)⟩
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp (him i)
  obtain ⟨hj₁, hj₂⟩ := abs_lt.mp (him j)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi hi₁ hi₂.le hj₁ hj₂.le hij

private lemma norm_exp_mul_real (a : ℂ) (t : ℝ) :
    ‖Complex.exp (a * (t : ℂ))‖ = Real.exp (a.re * t) := by
  simp [Complex.norm_exp, Complex.mul_re]

-- The reversed leading-monomial estimate gives a positive uniform lower bound
-- on a tail, including when the polynomial is a nonzero constant.
private lemma eventually_pos_le_norm_eval {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℝ in atTop, b ≤ ‖p.eval (t : ℂ)‖ := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun t => (le_abs_self t).trans_eq (Complex.norm_real t).symm)
      tendsto_id
  obtain ⟨C, hC, hbound⟩ :=
    (p.isEquivalent_cobounded_leading_monomial.isBigO_symm.comp_tendsto hcast).exists_pos
  have hl : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  refine ⟨‖p.leadingCoeff‖ / C, div_pos hl hC, ?_⟩
  filter_upwards [hbound.bound, eventually_ge_atTop (1 : ℝ)] with t ht h1
  simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans h1)] at ht
  apply (div_le_iff₀ hC).mpr
  calc
    ‖p.leadingCoeff‖ ≤ ‖p.leadingCoeff‖ * t ^ p.natDegree := by
      exact le_mul_of_one_le_right hl.le (one_le_pow₀ h1)
    _ ≤ C * ‖p.eval (t : ℂ)‖ := ht
    _ = ‖p.eval (t : ℂ)‖ * C := mul_comm _ _

private lemma re_neg_of_integrableOn_term {a : ℂ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hf : IntegrableOn (fun t : ℝ => p.eval (t : ℂ) * Complex.exp (a * (t : ℂ))) (Ici 0)) :
    a.re < 0 := by
  by_contra! ha
  obtain ⟨b, hb, h⟩ := eventually_pos_le_norm_eval hp
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  have htail := hf.mono_set (Ici_subset_Ici.mpr (le_max_right T 0))
  have hc : IntegrableOn (fun _ : ℝ => b) (Ici (max T 0)) := by
    apply htail.integrable.mono continuous_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1 : 1 ≤ Real.exp (a.re * t) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ha ((le_max_right T 0).trans ht))
    rw [Real.norm_of_nonneg hb.le, norm_mul, norm_exp_mul_real]
    exact (hT t ((le_max_left T 0).trans ht)).trans
      (le_mul_of_one_le_right (norm_nonneg _) h1)
  simpa [Real.volume_Ici, hb.ne'] using ((integrableOn_const_iff (C := b)).mp hc)

private lemma norm_lt_one_of_summable_term {a : ℂ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hf : Summable (fun n : ℕ => p.eval (n : ℂ) * a ^ n)) : ‖a‖ < 1 := by
  by_contra! ha
  obtain ⟨b, hb, h⟩ := eventually_pos_le_norm_eval hp
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  have hlim := (hf.tendsto_atTop_zero.norm).eventually_lt_const (by simpa using hb)
  obtain ⟨n, hn, hlt⟩ := (hnat.and hlim).exists
  simp only [Complex.ofReal_natCast] at hn
  apply (not_lt_of_ge ?_) hlt
  rw [norm_mul, norm_pow]
  exact hn.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ha))

private lemma integrableOn_exp_monomial (a : ℂ) (ha : a.re < 0) (k : ℕ) (c : ℂ) :
    IntegrableOn (fun t : ℝ => (c * (t : ℂ) ^ k) * Complex.exp (a * (t : ℂ))) (Ici 0) := by
  have hcont : Continuous (fun t : ℝ => (c * (t : ℂ) ^ k) * Complex.exp (a * (t : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.pow _)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hpow : IntegrableOn (fun t : ℝ => Real.exp (a.re * t) * t ^ k) (Ici 0) := by
    have hloc := (continuous_id.pow k).continuousOn.locallyIntegrableOn
      (μ := volume) (measurableSet_Ici (a := (0 : ℝ)))
    have hb : 0 < -a.re / 2 := by linarith
    simpa using (integrableOn_exp_neg_mul_of_isBigO_exp (b := -a.re) hloc
      (isLittleO_pow_exp_pos_mul_atTop k hb).isBigO (by linarith))
  refine (hpow.integrable.const_mul ‖c‖).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht' : 0 ≤ t := ht
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht',
    norm_exp_mul_real]
  exact le_of_eq (by ring)

private lemma integrableOn_exp_term (a : ℂ) (ha : a.re < 0) (p : Polynomial ℂ) :
    IntegrableOn (fun t : ℝ => p.eval (t : ℂ) * Complex.exp (a * (t : ℂ))) (Ici 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [IntegrableOn, eval_add, add_mul, Pi.add_def] using hp.integrable.add hq.integrable
  | monomial k c => simpa only [eval_monomial] using integrableOn_exp_monomial a ha k c

private lemma summable_pow_term (a : ℂ) (ha : ‖a‖ < 1) (p : Polynomial ℂ) :
    Summable (fun n : ℕ => p.eval (n : ℂ) * a ^ n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, add_mul] using hp.add hq
  | monomial k c =>
    simpa only [eval_monomial, ← mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k ha).mul_left c

/-- For a finite family of complex exponents and complex polynomial coefficients, where the
exponents carrying a nonzero coefficient polynomial are pairwise distinct (an exponent may be
repeated on terms whose coefficient is zero), the exponential polynomial is integrable on the
nonnegative real half-line if and only if every exponent with a nonzero coefficient polynomial
has strictly negative real part. Its discrete counterpart has summable norms if and only if
each such base is strictly inside the unit disk. The discrete powers have natural exponents and
include the term at index zero, even when a base is zero. The usual formulation, with all
exponents pairwise distinct (`Function.Injective lam`), is the special case
`hlam := hinj.injOn`.

Sontag, [*Mathematical Control Theory*](https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf),
2nd ed. (1998), §7.3, proof of Proposition 7.3.3, p. 328, uses the decay-implies-integrability
direction for entries of impulse kernels. The general criteria and their non-decay directions
are the assertions here, not results attributed to that proposition. They concern the given
nonzero terms, not all eigenvalues of a realization. -/
public theorem exponential_polynomial_integrability_criteria {ι : Type*} [Fintype ι]
    (lam : ι → ℂ) (p : ι → Polynomial ℂ) (hlam : Set.InjOn lam {i | p i ≠ 0}) :
    (IntegrableOn (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (lam i * (t : ℂ)))
        (Set.Ici (0 : ℝ)) ↔ ∀ i, p i ≠ 0 → (lam i).re < 0) ∧
    (Summable (fun n : ℕ => ‖∑ i, (p i).eval (n : ℂ) * lam i ^ n‖) ↔
      ∀ i, p i ≠ 0 → ‖lam i‖ < 1) := by
  classical
  -- Terms with zero coefficient contribute nothing, so restrict to the support, where the
  -- exponents are pairwise distinct, and prove the criteria for an injective family there.
  suffices H : ∀ (S : ι → Prop) [Fintype (Subtype S)] (lam : Subtype S → ℂ)
      (p : Subtype S → Polynomial ℂ), Function.Injective lam →
      (IntegrableOn (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (lam i * (t : ℂ)))
          (Set.Ici (0 : ℝ)) ↔ ∀ i, p i ≠ 0 → (lam i).re < 0) ∧
      (Summable (fun n : ℕ => ‖∑ i, (p i).eval (n : ℂ) * lam i ^ n‖) ↔
        ∀ i, p i ≠ 0 → ‖lam i‖ < 1) by
    have hinj : Function.Injective (fun i : {i // p i ≠ 0} => lam i) :=
      fun a b h => Subtype.ext (hlam a.2 b.2 h)
    have key : ∀ f : ι → ℂ, (∀ i, p i = 0 → f i = 0) →
        ∑ i, f i = ∑ i : {i // p i ≠ 0}, f i := by
      intro f hf
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => p i ≠ 0)) (by simp) f]
      exact (Finset.sum_filter_of_ne (p := fun i => p i ≠ 0) (s := Finset.univ)
        (fun x _ hx hp => hx (hf x hp))).symm
    have hint : (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (lam i * (t : ℂ))) =
        fun t : ℝ => ∑ i : {i // p i ≠ 0}, (p i).eval (t : ℂ) * Complex.exp (lam i * (t : ℂ)) := by
      funext t
      exact key _ (fun i hi => by simp [hi])
    have hdis : (fun n : ℕ => ‖∑ i, (p i).eval (n : ℂ) * lam i ^ n‖) =
        fun n : ℕ => ‖∑ i : {i // p i ≠ 0}, (p i).eval (n : ℂ) * lam i ^ n‖ := by
      funext n
      rw [key _ (fun i hi => by simp [hi])]
    have hall : ∀ P : ι → Prop,
        (∀ i, p i ≠ 0 → P i) ↔ (∀ i : {i // p i ≠ 0}, p i ≠ 0 → P i) :=
      fun P => ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, hi⟩ hi⟩
    rw [hint, hdis, hall, hall]
    exact H (fun i => p i ≠ 0) (fun i => lam i) (fun i => p i) hinj
  intro S _ lam p hlam
  constructor
  · constructor
    · intro h i hp
      obtain ⟨s, hs, hfac⟩ := exists_injective_exp_shift lam hlam
      have hx (t : ℝ) : ((t + s : ℝ) : ℂ) = (t : ℂ) + (s : ℂ) := Complex.ofReal_add _ _
      have hm (j : Subtype S) (t : ℝ) : Complex.exp (lam j * ((t + s : ℝ) : ℂ)) =
          Complex.exp (lam j * (s : ℂ)) * Complex.exp (lam j * (t : ℂ)) := by
        rw [hx, mul_add, Complex.exp_add, mul_comm]
      obtain ⟨q, hq, hqi⟩ := isolateMode (fun t : ℝ => (t : ℂ))
        (fun j t => Complex.exp (lam j * (t : ℂ))) _ (fun t => t + s) (s : ℂ)
        (fun f => IntegrableOn f (Ici 0) volume) (fun j h => hfac h) hx hm (fun f z hf => by
          simpa only [IntegrableOn, Pi.sub_def] using
            (integrableOn_forwardShift hs.le hf).integrable.sub (hf.integrable.const_mul z)) hp h
      exact re_neg_of_integrableOn_term hq hqi
    · intro h
      refine integrable_finsetSum Finset.univ (fun i _ => ?_)
      by_cases hp : p i = 0
      · simp [hp]
      · exact integrableOn_exp_term (lam i) (h i hp) (p i)
  · rw [summable_norm_iff]
    constructor
    · intro h i hp
      have hx (n : ℕ) : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by simp
      have hm (j : Subtype S) (n : ℕ) : lam j ^ (n + 1) = lam j * lam j ^ n := pow_succ' _ _
      obtain ⟨q, hq, hqi⟩ := isolateMode (fun n : ℕ => (n : ℂ))
        (fun j n => lam j ^ n) lam (fun n => n + 1) 1 (fun f => Summable f) (fun j h => hlam h)
        hx hm
        (fun f z hf => ((summable_nat_add_iff (f := f) 1).mpr hf).sub (hf.mul_left z)) hp h
      exact norm_lt_one_of_summable_term hq hqi
    · intro h
      have hs (i : Subtype S) : Summable (fun n : ℕ => (p i).eval (n : ℂ) * lam i ^ n) := by
        by_cases hp : p i = 0
        · simp [hp]
        · exact summable_pow_term (lam i) (h i hp) (p i)
      exact summable_sum (s := Finset.univ) (fun i _ => hs i)

end MathlibExt.Analysis.Control.ExponentialPolynomialIntegrability

namespace WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted

open MathlibExt.Analysis.Control

@[deprecated (since := "2026-12-03")]
public alias exponential_polynomial_integrability_criteria :=
  ExponentialPolynomialIntegrability.exponential_polynomial_integrability_criteria

end WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted
