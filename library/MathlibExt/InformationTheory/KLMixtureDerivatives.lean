/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open MeasureTheory Real Set Finset
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private lemma forward_atom (p q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => (q+t*(p-q))*log ((q+t*(p-q))/q)) (p-q) 0 := by
  have h : HasDerivAt (fun t : ℝ => q+t*(p-q)) (p-q) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p-q)).const_add q
  have hlog := (h.div_const q).log (by simp [hq.ne'])
  convert h.mul hlog using 1; simp [hq.ne']; field_simp

private lemma reverse_atom (p q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => q*log (q/(q+t*(p-q)))) (q-p) 0 := by
  have h : HasDerivAt (fun t : ℝ => q+t*(p-q)) (p-q) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p-q)).const_add q
  have hdiv := (hasDerivAt_const (0:ℝ) q).div h (by simp [hq.ne'])
  have hlog := hdiv.log (by simp [hq.ne'])
  convert hlog.const_mul q using 1; simp [hq.ne']; field_simp; ring

/-- **First variation of KL divergence along a mixture.** On a finite alphabet let
$R_t=(1-t)Q+tP$. When $P$ is supported on the support of $Q$, $D(R_t\Vert Q)$ has right
derivative zero at $t=0$. In the opposite order, the right derivative of $D(Q\Vert R_t)$
is the mass that $P$ gives to the zero atoms of $Q$; it vanishes exactly under support
inclusion. Divergences are in nats. The half-interval $[0,1/2]$ specifies a right neighborhood
on which all the divergences being differentiated are finite.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6.1, Proposition 2.20 and (2.29), pp. 36–37, for the vanishing
right derivatives; the explicit reverse derivative is computed here for finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kl_mixture_directional_derivatives {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p q : PMF A) (r : ℝ → PMF A)
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ a, (r t a).toReal =
      (q a).toReal + t * ((p a).toReal - (q a).toReal)) :
    let S := Set.Icc (0 : ℝ) (1 / 2)
    let m := ∑ a, if q a = 0 then (p a).toReal else 0
    ((∀ a, q a = 0 → p a = 0) → HasDerivWithinAt
      (fun t => (klDiv (r t).toMeasure q.toMeasure).toReal) 0 S 0) ∧
    HasDerivWithinAt (fun t => (klDiv q.toMeasure (r t).toMeasure).toReal) m S 0 ∧
    (m = 0 ↔ ∀ a, q a = 0 → p a = 0) := by
  classical
  let S := Set.Icc (0 : ℝ) (1 / 2)
  have hS : 0 ∈ S := ⟨le_rfl, by norm_num⟩
  let P := fun a => (p a).toReal
  let Q := fun a => (q a).toReal
  let v := fun a (t : ℝ) => Q a + t*(P a-Q a)
  have hpq (a) (ha : q a ≠ 0) : 0 < Q a := ENNReal.toReal_pos ha (q.apply_ne_top a)
  have zreal (t : PMF A) (a) : (t a).toReal = 0 ↔ t a = 0 :=
    (ENNReal.toReal_eq_zero_iff _).trans (or_iff_left (t.apply_ne_top a))
  have hsum : ∑ a, (P a-Q a) = 0 := by simp [P,Q,sum_sub_distrib,sum_toReal_eq_one]
  constructor
  · intro hac
    have hdiff (a : A) : HasDerivAt (fun t => v a t * log (v a t / Q a)) (P a-Q a) 0 := by
      by_cases h : q a = 0
      · simp [v,P,Q,h,hac a h,hasDerivAt_const]
      · exact forward_atom _ _ (hpq a h)
    have hd := HasDerivAt.fun_sum (u := univ) fun a _ => hdiff a
    rw [hsum] at hd
    refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) hS
    rw [toReal_klDiv_toMeasure (fun a h => (zreal (r t) a).mp (by simp [hr t ht a,h,hac a h]))]
    simp only [hr t ht, v, P, Q]
  · constructor
    · have hdiff (a : A) : HasDerivAt (fun t => Q a * log (Q a / v a t))
          (if q a = 0 then 0 else Q a-P a) 0 := by
        by_cases h : q a = 0
        · simp [Q,h,hasDerivAt_const]
        · simpa [h] using reverse_atom (P a) (Q a) (hpq a h)
      have hd := HasDerivAt.fun_sum (u := univ) fun a _ => hdiff a
      have hzero : (∑ a, if q a = 0 then 0 else Q a-P a) =
          ∑ a, if q a = 0 then P a else 0 := by
        rw [← sub_eq_zero, ← sum_sub_distrib]
        calc _ = ∑ a, (Q a-P a) := by
               apply sum_congr rfl; intro a _; by_cases h : q a = 0 <;> simp [h,Q]
             _ = 0 := by simp [P,Q,sum_sub_distrib,sum_toReal_eq_one]
      rw [hzero] at hd
      refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) hS
      have hac (a : A) (ha : r t a = 0) : q a = 0 := by
        by_contra hq
        have hz := (zreal (r t) a).mpr ha
        rw [hr t ht] at hz
        have hh := mul_pos (show (0:ℝ) < 1-t by linarith [ht.2]) (hpq a hq)
        have hnon := mul_nonneg ht.1 (ENNReal.toReal_nonneg (a := p a))
        dsimp [Q] at hh; linarith
      rw [toReal_klDiv_toMeasure hac]; simp only [hr t ht, v, P, Q]
    · rw [sum_eq_zero_iff_of_nonneg (fun a _ => by split <;> positivity)]
      simp [zreal]

end InformationTheory
