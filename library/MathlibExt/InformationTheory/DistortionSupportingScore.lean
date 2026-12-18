/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Filter
open scoped Topology

/-- **Posterior log scores certify rate-distortion optimality.**
Fix a strictly positive source law $p$ on a finite nonempty alphabet and a finite
reconstruction alphabet, a real distortion table and an expected-distortion budget. Let $J$
be a strictly positive feasible joint law with input marginal $p$. It minimizes mutual
information over feasible joint laws exactly when every such law $K$ gives expected score
at least $I(J)$ to $\log(J(x\mid y)/p_x)$. Feasible competitors may have zero masses;
information is measured in nats. The supporting-score comparison also holds when all
competitors have the same unnormalized positive input marginal.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.2, Theorem 26.4, (26.6), pp. 512–513, gives the supporting-score
criterion for probability laws. With a strictly positive finite candidate its domination and
finiteness conditions hold. This formalization also proves the comparison for a common
unnormalized input marginal.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem distortion_supporting_score {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (d J : X → Y → ℝ) (pos : ∀ x y, 0 < J x y)
    (D : ℝ) (marg : ∀ x, ∑ y, J x y = p x) (cost : (∑ x, ∑ y, J x y * d x y) ≤ D) :
    let feasible := fun K : X → Y → ℝ => (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y=p x) ∧
      (∑ x, ∑ y, K x y*d x y) ≤ D
    let out := fun (K : X → Y → ℝ) y => ∑ x, K x y
    let I := fun K => (∑ x, ∑ y, K x y*log (K x y))-(∑ y, out K y*log (out K y))-
      ∑ x, p x*log (p x)
    let S := fun K : X → Y → ℝ => ∑ x, ∑ y, K x y*log (J x y/(out J y*p x))
    (∀ K, feasible K → I J ≤ I K) ↔ (∀ K, feasible K → I J ≤ S K) := by
  classical
  intro feasible out I S
  have jp y : 0<out J y := sum_pos (fun x _ => pos x y) univ_nonempty
  have score x y : log (J x y/(out J y*p x)) = log (J x y)-log (out J y)-log (p x) := by
    rw [log_div (pos _ _).ne' (mul_pos (jp _) (hp _)).ne',log_mul (jp _).ne' (hp _).ne']; ring
  have linear (K : X → Y → ℝ) (km : ∀ x, ∑ y, K x y=p x) : S K =
      (∑ x, ∑ y, K x y*log (J x y))-(∑ y, out K y*log (out J y))-(∑ x, p x*log (p x)) := by
    dsimp only [S]; simp_rw [score,mul_sub,sum_sub_distrib,← sum_mul,km]; congr 1; congr 1
    rw [sum_comm]; simp_rw [← sum_mul]; rfl
  have base : S J=I J := linear J marg
  constructor
  · intro opt K hk
    let T := fun (t:ℝ) x y => (1-t)*J x y+t*K x y
    have mix t y : out (T t) y=(1-t)*out J y+t*out K y := by
      dsimp [out,T]; rw [sum_add_distrib,← mul_sum,← mul_sum]
    have valid t (ht : t ∈ Set.Icc (0:ℝ) 1) : feasible (T t) := by
      refine ⟨fun x y => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (pos _ _).le)
        (mul_nonneg ht.1 (hk.1 _ _)),?_,?_⟩
      · intro x; dsimp [T]; rw [sum_add_distrib,← mul_sum,← mul_sum,marg,hk.2.1]; ring
      · dsimp only [T]; simp_rw [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
        exact (add_le_add (mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hk.2.2 ht.1)).trans_eq (by ring)
    have der (u v : ℝ) (u0 : 0<u) : HasDerivAt (fun t : ℝ => ((1-t)*u+t*v)*log ((1-t)*u+t*v))
        ((v-u)*(log u+1)) 0 := by
      have h := (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const u).add
        ((hasDerivAt_id (0:ℝ)).mul_const v)
      have h0 : HasDerivAt (fun t : ℝ => (1-t)*u+t*v) (v-u) 0 := by
        change HasDerivAt (fun t : ℝ => (1-t)*u+t*v) _ 0 at h; convert h using 1; ring
      have at0 : HasDerivAt (fun z => z*log z) (log u+1) ((1-(0:ℝ))*u+0*v) := by
        simpa using hasDerivAt_mul_log u0.ne'
      simpa only [Function.comp_def,mul_comm (v-u)] using at0.comp 0 h0
    have h₁ := HasDerivAt.fun_sum (u := univ) (fun x _ => HasDerivAt.fun_sum (u := univ)
      (fun y _ => der (J x y) (K x y) (pos x y)))
    have h₂ := HasDerivAt.fun_sum (u := univ) (fun y _ => der (out J y) (out K y) (jp y))
    have all := (h₁.sub h₂).sub_const (∑ x, p x*log (p x))
    let F := fun t : ℝ => I (T t)
    have z : F 0=I J := by dsimp [F]; congr 1; funext x y; simp [T]
    have fd : HasDerivAt F (S K-I J) 0 := by
      convert all using 1
      · funext t; dsimp only [F,I,T,Pi.sub_apply]; simp only [← mix]; rfl
      · rw [linear K hk.2.1]; dsimp only [I]
        simp only [sub_mul,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
        have tot (H : X → Y → ℝ) : (∑ y, out H y)=∑ x, ∑ y, H x y := sum_comm; rw [tot,tot]; ring
    have slope := fd.tendsto_slope_zero_right
    have non : 0 ≤ S K-I J := ge_of_tendsto slope (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
      simp only [smul_eq_mul,zero_add,z]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le)
        (sub_nonneg.mpr (opt _ (valid t ⟨ht.1.le,ht.2.le⟩))))
    linarith
  · intro support K hk
    have row y := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div univ
      (fun x => K x y) (fun x => J x y) (fun x _ => hk.1 x y) (fun x _ => pos x y)
    have cancel a b (ap : 0 ≤ a) (bp : 0<b) : a*log (a/b)=a*log a-a*log b := by
      rcases ap.eq_or_lt with h|h
      · simp [← h]
      · rw [log_div h.ne' bp.ne']; ring
    have gap := sum_le_sum (s := univ) fun y _ => row y
    change (∑ y, out K y*log (out K y/out J y)) ≤ _ at gap
    have g y : out K y*log (out K y/out J y) = out K y*log (out K y)-out K y*log (out J y) :=
      cancel _ _ (sum_nonneg fun x _ => hk.1 x y) (jp y)
    have k x y : K x y*log (K x y/J x y) = K x y*log (K x y)-K x y*log (J x y) :=
      cancel _ _ (hk.1 x y) (pos x y)
    simp only [g,k,sum_sub_distrib] at gap
    rw [sum_comm (f := fun y x => K x y*log (K x y)),
      sum_comm (f := fun y x => K x y*log (J x y))] at gap
    exact (support K hk).trans (by rw [linear K hk.2.1]; dsimp only [I]; linarith)

end InformationTheory
