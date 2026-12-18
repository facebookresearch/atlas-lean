/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace InformationTheory

open Real MeasureTheory Set Filter

private noncomputable def cutoff (a x : ℝ) : ℝ := if x ≤ a then 1 else 0

private lemma cutoff_int {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, cutoff a x * f x) = ∫ x in (0:ℝ)..a, f x := by
  rw [← intervalIntegral.integral_indicator (μ := volume) (f := f) ha]
  apply intervalIntegral.integral_congr;intro x _;by_cases h : x ≤ a <;> simp [cutoff,h]

private lemma bounded_int {f : ℝ → ℝ} (hf : Measurable f) (b : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [norm_eq_abs,abs_of_nonneg (b x).1];exact (b x).2)

private lemma divergence_integrals :
    (∫ x in (0:ℝ)..1, -log (2*x)) = 1-log 2 ∧
    (∫ x in (0:ℝ)..1, 2*x*log (2*x)) = log 2-1/2 := by
  have l : (∫ x in (0:ℝ)..1,log x) = -1 := by rw [integral_log_from_zero];norm_num
  have sqx (x : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have mon (x : ℝ) (hx : x ∈ Ioo (min (0:ℝ) 1) (max 0 1)) : 0 ≤ 2*x := by
    simp only [min_eq_left zero_le_one,max_eq_right zero_le_one] at hx;linarith [hx.1]
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := log)
    (by fun_prop : ContinuousOn (fun x : ℝ => x^2) _) (fun x _ => sqx x) mon
  have q : (∫ x in (0:ℝ)..1,x*log x) = -1/4 := by
    have eq x : (log ∘ (fun x : ℝ => x^2)) x * (2*x) = 4*(x*log x) := by
      simp only [Function.comp_apply,log_pow,Nat.cast_ofNat];ring
    simp_rw [eq] at sub;norm_num [intervalIntegral.integral_const_mul,l] at sub;linarith
  constructor
  · rw [intervalIntegral.integral_neg]
    have eq : (∫ x in (0:ℝ)..1,log (2*x)) = ∫ x in (0:ℝ)..1,log 2+log x := by
      apply intervalIntegral.integral_congr_ae;exact ae_of_all _ fun x hx =>
        log_mul two_ne_zero (ne_of_gt (by
          simpa using (Set.uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ hx).1))
    rw [eq,intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log',l,
      intervalIntegral.integral_const];simp;ring
  · have eq x : 2*x*log (2*x) = (2*log 2)*x + 2*(x*log x) := by
      by_cases h : x=0
      · simp [h]
      · rw [log_mul two_ne_zero h];ring
    simp_rw [eq];rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ => (2*log 2)*x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ => 2*(x*log x))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,q,integral_id]
    ring

/-- **A uniform law and a triangular law realize a quadratic testing frontier.**
On $[0,1]$ take densities $1$ and $2x$ with respect to length. At required acceptance
$\alpha$ under the uniform law, the least acceptance under the triangular law over all
measurable randomized tests is $\alpha^2$. The minimum is attained for every
$\alpha\in[0,1]$, including both endpoints. The largest difference of the two acceptance
probabilities is $1/4$. Writing $P$ for the uniform law and $Q$ for the law of density $2x$, the
relative entropies in nats are $D(P\|Q)=\int_0^1-\log(2x)\,dx=1-\log 2$ and
$D(Q\|P)=\int_0^1 2x\log(2x)\,dx=\log 2-1/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.9, p. 331, asks for total variation and both KL
values given a quadratic frontier. The specific continuous realization and its optimal tests
are proved here; no classification of general experiments is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quadratic_testing_tradeoff :
    let test := fun f : ℝ → ℝ => Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1
    let P := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1,f x
    let Q := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..1,f x*(2*x)
    (∀ a ∈ Icc (0 : ℝ) 1, IsLeast {q | ∃ f, test f ∧ a ≤ P f ∧ Q f = q} (a^2)) ∧
      IsGreatest {v | ∃ f, test f ∧ P f - Q f = v} (1/4) ∧
      (∫ x in (0:ℝ)..1,-log (2*x)) = 1-log 2 ∧
      (∫ x in (0:ℝ)..1,2*x*log (2*x)) = log 2-1/2 := by
  intro test P Q
  have admiss a : test (cutoff a) := by
    refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,?_⟩
    intro x;unfold cutoff;split <;> norm_num
  have pc a (h : a ∈ Icc (0 : ℝ) 1) : P (cutoff a)=a := by
    simpa [P,intervalIntegral.integral_const] using cutoff_int h (fun _ => (1:ℝ))
  have qc a (h : a ∈ Icc (0 : ℝ) 1) : Q (cutoff a)=a^2 := by
    dsimp only [Q];rw [cutoff_int h,intervalIntegral.integral_const_mul,integral_id];ring
  have least a (ha : a ∈ Icc (0 : ℝ) 1) : IsLeast {q | ∃ f, test f ∧ a ≤ P f ∧ Q f = q} (a^2) := by
    refine ⟨⟨cutoff a,admiss a,(pc _ ha).ge,(qc _ ha)⟩,?_⟩
    rintro q ⟨f,tf,pa,rfl⟩
    have pos x : 2*a*(f x-cutoff a x) ≤ (f x-cutoff a x)*(2*x) := by
      by_cases h : x≤a
      · simp only [cutoff,ite_eq_left h]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (tf.2 x).2)]
      · simp only [cutoff,ite_eq_right h,sub_zero]
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (tf.2 x).1]
    have int := bounded_int tf.1 tf.2
    have ic := bounded_int (admiss a).1 (admiss a).2
    have u := intervalIntegral.integral_mono zero_le_one ((int.sub ic).const_mul (2*a))
      ((int.sub ic).mul_continuousOn (by fun_prop : ContinuousOn (fun x : ℝ => 2*x) _)) pos
    simp_rw [sub_mul] at u
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub int ic,
      intervalIntegral.integral_sub (int.mul_continuousOn (by fun_prop))
        (ic.mul_continuousOn (by fun_prop))] at u
    change 2*a*(P f - P (cutoff a)) ≤ Q f - Q (cutoff a) at u
    rw [pc a ha,qc a ha] at u
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr pa)]
  refine ⟨least,⟨⟨cutoff (1/2),admiss _,?_⟩,?_⟩,divergence_integrals⟩
  · have h : (1/2:ℝ) ∈ Icc 0 1 := ⟨by norm_num,by norm_num⟩
    rw [pc _ h,qc _ h];norm_num
  · rintro v ⟨f,tf,rfl⟩
    have mem : P f ∈ Icc (0 : ℝ) 1 := by
      refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun x _ => (tf.2 x).1),?_⟩
      have u := intervalIntegral.integral_mono zero_le_one (bounded_int tf.1 tf.2)
        (intervalIntegrable_const (b := (1:ℝ))) (fun x => (tf.2 x).2)
      simpa [P] using u
    have b := (least (P f) mem).2 (show Q f ∈ _ from ⟨f,tf,le_rfl,rfl⟩)
    nlinarith [sq_nonneg (P f - 1/2)]

end InformationTheory
