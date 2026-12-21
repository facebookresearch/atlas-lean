/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real

/-- **Binary relative entropy controls both Poisson-binomial tails.**
Let $n>0$ independent bits have success probabilities in $[0,1]$, with average $p$ strictly
between zero and one. For any interior fraction $u$, the probability of at least $nu$
successes when $u>p$, or at most $nu$ successes when $u<p$, is at most
$\exp[-nD(u\Vert p)]$, where $D(u\Vert p)=u\log(u/p)+(1-u)\log((1-u)/(1-p))$ in nats.
Individual bits need not have the same bias and may even be deterministic.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §15.2, Example 15.1, (15.18)–(15.19), p. 301, for interior thresholds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_binomial_kl_tails {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) {p u : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hu : u ∈ Set.Ioo 0 1) (hav : (∑ i, r i) / n = p) :
    let mass := fun w : Fin n → Bool => ∏ i, if w i then r i else 1-r i
    let cnt := fun w : Fin n → Bool => ∑ i, if w i then (1:ℝ) else 0
    let D := u*log (u/p)+(1-u)*log ((1-u)/(1-p))
    (p < u → (∑ w, if n*u ≤ cnt w then mass w else 0) ≤ exp (-(n:ℝ)*D)) ∧
      (u < p → (∑ w, if cnt w ≤ n*u then mass w else 0) ≤ exp (-(n:ℝ)*D)) := by
  classical
  intro mass cnt D
  have mean : ∑ i, r i = n*p := by
    have := (div_eq_iff (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)).mp hav; linarith
  let a := u/p; let b := (1-u)/(1-p)
  have a0 : 0<a := div_pos hu.1 hp.1
  have b0 : 0<b := div_pos (sub_pos.mpr hu.2) (sub_pos.mpr hp.2)
  let L := fun (w : Fin n → Bool) => cnt w*log a+((n:ℝ)-cnt w)*log b
  have moment : (∑ w, mass w*exp (L w)) ≤ 1 := by
    let g := fun i => r i*a+(1-r i)*b
    have mgf w : mass w*exp (L w) = ∏ i, if w i then r i*a else (1-r i)*b := by
      have sumL : L w = ∑ i, if w i then log a else log b := by
        have point i : (if w i then log a else log b) =
            (if w i then (1:ℝ) else 0)*(log a-log b)+log b := by cases w i <;> simp
        simp_rw [point,sum_add_distrib,← sum_mul]
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [L,cnt]; ring
      rw [sumL,exp_sum]; dsimp only [mass]; rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by cases w i <;> simp [exp_log a0,exp_log b0]
    simp_rw [mgf]; rw [← Fintype.prod_sum (fun i (x : Bool) => if x then r i*a else (1-r i)*b)]
    simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
    change ∏ i, g i ≤ 1
    have sumg : ∑ i, g i = n := by
      dsimp only [g]; rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,mean]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      dsimp only [a,b]; field_simp [hp.1.ne',sub_ne_zero.mpr hp.2.ne']; ring
    calc _ ≤ ∏ i, exp (g i-1) := prod_le_prod₀
           (fun i _ => add_nonneg (mul_nonneg (hr i).1 a0.le)
             (mul_nonneg (sub_nonneg.mpr (hr i).2) b0.le))
           (fun i _ => by linarith [add_one_le_exp (g i-1)])
         _ = 1 := by rw [← exp_sum,sum_sub_distrib,sumg]; simp
  have nn w : 0 ≤ mass w := prod_nonneg fun i _ => by cases w i <;> simp [(hr i).1,(hr i).2]
  have tail (E : (Fin n → Bool) → Prop) [DecidablePred E] (H : ∀ w, E w → n*D ≤ L w) :
      (∑ w, if E w then mass w else 0) ≤ exp (-(n:ℝ)*D) := by
    rw [neg_mul,exp_neg,← one_div,le_div_iff₀ (exp_pos _),sum_mul]
    refine (sum_le_sum (s := univ) (fun w _ => ?_)).trans moment
    by_cases he : E w
    · simpa [he] using mul_le_mul_of_nonneg_left (exp_le_exp.mpr (H w he)) (nn w)
    · simp [he,mul_nonneg (nn w) (exp_pos _).le]
  have gap w : L w-n*D = (cnt w-n*u)*(log a-log b) := by dsimp [L,D,a,b]; ring
  constructor
  · intro h; apply tail; intro w hw; apply sub_nonneg.mp; rw [gap]
    apply mul_nonneg (sub_nonneg.mpr hw); apply sub_nonneg.mpr; apply log_le_log b0
    dsimp [a,b]; rw [div_le_div_iff₀ (sub_pos.mpr hp.2) hp.1]; nlinarith
  · intro h; apply tail; intro w hw; apply sub_nonneg.mp; rw [gap]
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw)
    apply sub_nonpos.mpr; apply log_le_log a0
    dsimp [a,b]; rw [div_le_div_iff₀ hp.1 (sub_pos.mpr hp.2)]; nlinarith

end InformationTheory
