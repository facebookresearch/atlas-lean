/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

namespace InformationTheory

open Real Finset Filter
open scoped Topology

private noncomputable def divergence {A : Type*} [Fintype A] (r s : A → ℝ) :=
  ∑ y, r y*log (r y/s y)

private lemma rare_prior {A : Type*} [Fintype A] (r s : A → ℝ) (hr : ∀ y, 0 < r y)
    (hs : ∀ y, 0 < s y) (rn : ∑ y, r y = 1) (sn : ∑ y, s y = 1) :
    let m := fun t y => t*r y+(1-t)*s y
    Tendsto (fun t : ℝ => (t*divergence r (m t)+(1-t)*divergence s (m t))/t)
      (𝓝[>] 0) (𝓝 (divergence r s)) := by
  intro m
  have dm (y) : HasDerivAt (fun t => m t y) (r y-s y) 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).mul_const (r y)).add
      (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (s y))
    change HasDerivAt (fun t => m t y) _ 0 at hh; simpa [sub_eq_add_neg] using hh
  have dk (p : A → ℝ) (h : ∀ y, 0 < p y) : HasDerivAt (fun t => divergence p (m t))
      (∑ y, -(p y*((r y-s y)/s y))) 0 := by
    apply HasDerivAt.fun_sum; intro y _
    have d := (((hasDerivAt_const (0:ℝ) (p y)).div (dm y) (by simp [m,(hs y).ne'])).log
      (by simp [m,(hs y).ne',(h y).ne'])).const_mul (p y)
    change HasDerivAt (fun t => p y*log (p y/m t y)) _ 0 at d; convert d using 1
    simp [m]; field_simp [(hs y).ne',(h y).ne']
  have zero : (∑ y, -(s y*((r y-s y)/s y)))=0 := by
    simp_rw [mul_div_cancel₀ _ (hs _).ne',sum_neg_distrib,sum_sub_distrib,rn,sn]; ring
  have d := ((hasDerivAt_id (0:ℝ)).mul (dk r hr)).add
    (((hasDerivAt_id (0:ℝ)).const_sub 1).mul (dk s hs))
  change HasDerivAt (fun t => t*divergence r (m t)+(1-t)*divergence s (m t)) _ 0 at d
  have d0 : divergence s s = 0 := by simp [divergence,(hs _).ne']
  have e : m 0 = s := by funext y; simp [m]
  rw [zero] at d; simpa [e,d0,smul_eq_mul,div_eq_inv_mul] using d.tendsto_slope_zero_right

private lemma image_law {X A : Type*} [Fintype X] [Fintype A]
    (K : X → A → ℝ) (k0 : ∀ x y, 0 < K x y) (kn : ∀ x, ∑ y, K x y = 1)
    (a : X → ℝ) (h : (∀ x, 0 ≤ a x) ∧ ∑ x, a x = 1) :
    (∀ y, 0 < ∑ x, a x*K x y) ∧ ∑ y, ∑ x, a x*K x y = 1 := by
  have ex : ∃ j, 0 < a j := by
    by_contra! z; have hh := sum_nonpos (s := univ) fun x _ => z x; linarith [h.2]
  obtain ⟨j,hj⟩ := ex
  refine ⟨fun y => sum_pos' (fun x _ => mul_nonneg (h.1 x) (k0 _ _).le)
    ⟨j,mem_univ _,mul_pos hj (k0 _ _)⟩,?_⟩
  rw [sum_comm]; simp only [← mul_sum,kn,mul_one,h.2]

/-- **KL criterion for the less-noisy channel order.** Consider two channels $W,V$ sharing a
finite input alphabet, with finite output alphabets and strictly positive transition rows.
Then $V$ is less noisy than $W$ precisely when $D(pW\Vert qW)\le D(pV\Vert qV)$ for every pair
of input laws $p,q$. Less noisy means that for every finite auxiliary label $U$, any prior on
its labels and any conditional input law given $U$, the mutual information of $U$ with the
$W$ output is no larger than with the $V$ output. All divergences are in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.7, Definition 33.15 and its equivalent divergence criterion, pp. 646–647.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem less_noisy_kl_order {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : X → Y → ℝ) (V : X → Z → ℝ) (hw : ∀ x y, 0 < W x y) (hv : ∀ x z, 0 < V x z)
    (wn : ∀ x, ∑ y, W x y = 1) (vn : ∀ x, ∑ z, V x z = 1) :
    let law := fun p : X → ℝ => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let outW := fun (p : X → ℝ) y => ∑ x, p x*W x y
    let outV := fun (p : X → ℝ) z => ∑ x, p x*V x z
    let DW := fun p q => ∑ y, outW p y*log (outW p y/outW q y)
    let DV := fun p q => ∑ z, outV p z*log (outV p z/outV q z)
    (∀ n (a : Fin n → ℝ) (r : Fin n → X → ℝ), (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      (∀ i, law (r i)) → let m := fun x => ∑ i, a i*r i x
      (∑ i, a i*DW (r i) m) ≤ ∑ i, a i*DV (r i) m) ↔ ∀ p q, law p → law q → DW p q ≤ DV p q := by
  classical
  intro law outW outV DW DV
  constructor
  · intro H p q hp hq
    have limitW := rare_prior (outW p) (outW q) (image_law W hw wn p hp).1
      (image_law W hw wn q hq).1
      (image_law W hw wn p hp).2 (image_law W hw wn q hq).2
    have limitV := rare_prior (outV p) (outV q) (image_law V hv vn p hp).1
      (image_law V hv vn q hq).1
      (image_law V hv vn p hp).2 (image_law V hv vn q hq).2
    apply le_of_tendsto_of_tendsto limitW limitV
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    apply div_le_div_of_nonneg_right _ ht.1.le
    have inlaw (i : Fin 2) : law ((![(p),(q)] : Fin 2 → X → ℝ) i) := by fin_cases i <;> assumption
    have h := H 2 ![t,1-t] ![p,q]
      (by intro i; fin_cases i <;> simp [ht.1.le,ht.2.le,sub_nonneg.mpr])
      (by simp) inlaw
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
    have mix (f : X → ℝ) : (∑ x, (t*p x+(1-t)*q x)*f x) =
        t*(∑ x, p x*f x)+(1-t)*(∑ x, q x*f x) := by
      simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    simpa only [DW,DV,outW,outV,mix,divergence] using h
  · intro H n a r ha an hr m
    have hm : law m := ⟨fun x => sum_nonneg fun i _ => mul_nonneg (ha _) ((hr i).1 x),by
      dsimp only [m]; rw [sum_comm]; simp_rw [← mul_sum,(hr _).2,mul_one]; exact an⟩
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (H _ _ (hr i) hm) (ha _)

end InformationTheory
