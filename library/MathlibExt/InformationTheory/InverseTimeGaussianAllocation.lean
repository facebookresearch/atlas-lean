/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
public import MathlibExt.Analysis.Convex.WaterFillingCertificate



open Filter Topology Set
open scoped BigOperators

namespace InformationTheory
namespace InverseTimeGaussian

private noncomputable def gain (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private noncomputable def score {n : ℕ} (v : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∑ i, Real.log (1 + (u i / v) * gain i.val ^ 2)) / 2

private def feasibleValues (n : ℕ) (v E : ℝ) : Set ℝ :=
  {r | ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ E ∧ score v u = r}

private noncomputable def blockValue (n : ℕ) (v E : ℝ) : ℝ := sSup (feasibleValues n v E)

private theorem log_one_add_sq_le {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t ^ 2) ≤ t := by
  let f : ℝ → ℝ := fun x => x - Real.log (1 + x ^ 2)
  have hd (x : ℝ) : HasDerivAt f (1 - (2 * x) / (1 + x ^ 2)) x := by
    have hi : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    have hl := (Real.hasDerivAt_log (by positivity : 1 + x ^ 2 ≠ 0)).comp x hi
    have hh := (hasDerivAt_id x).sub hl
    change HasDerivAt f (1-(1+x^2)⁻¹*(2*x)) x at hh
    simpa only [div_eq_mul_inv,mul_comm] using hh
  have hm : MonotoneOn f (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x _
      exact (hd x).continuousAt.continuousWithinAt
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      apply sub_nonneg.mpr
      apply (div_le_one (by positivity : 0 < 1 + x ^ 2)).mpr
      nlinarith only [sq_nonneg (x - 1)]
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h
  exact sub_nonneg.mp h

private theorem gain_step (j : ℕ) :
    gain j ^ 2 ≤ 2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2) := by
  let x : ℝ := j
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have h1 : 0 < x + 1 := by linarith
  have h2 : 0 < x + 2 := by linarith
  have he : 2 / (x + 1) - 2 / (x + 2) = 2 / ((x + 1) * (x + 2)) := by
    field_simp [h1.ne', h2.ne']; ring
  change (1 / (x + 1)) ^ 2 ≤ 2 / (x + 1) - 2 / (x + 2)
  rw [he, div_pow, one_pow, div_le_div_iff₀ (pow_pos h1 2) (mul_pos h1 h2)]
  nlinarith only [mul_nonneg hx h1.le]

private theorem gain_sq_sum (n : ℕ) :
    (∑ i : Fin n, gain i.val ^ 2) ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, gain i.val ^ 2) + gain n ^ 2 ≤ _
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    linarith only [ih, gain_step n]

private theorem score_le {n : ℕ} {E v : ℝ} (hv : 0 < v)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : (∑ i, u i) ≤ E) :
    score v u ≤ Real.sqrt ((E / v) * 2) / 2 := by
  classical
  let a : Fin n → ℝ := fun i => Real.sqrt (u i / v)
  have ha (i : Fin n) : a i ^ 2 = u i / v :=
    Real.sq_sqrt (div_nonneg (hu i) hv.le)
  have hE : 0 ≤ E := (Finset.sum_nonneg fun i _ => hu i).trans hs
  have hsumA : (∑ i, a i ^ 2) ≤ E / v := by
    simp_rw [ha]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hs hv.le
  have hsumG : (∑ i : Fin n, gain i.val ^ 2) ≤ 2 :=
    (gain_sq_sum n).trans (sub_le_self _ (by positivity))
  have hcs : (∑ i, a i * gain i.val) ^ 2 ≤
      (∑ i, a i ^ 2) * ∑ i : Fin n, gain i.val ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => gain i.val)
  have hnorm : (∑ i, a i * gain i.val) ≤ Real.sqrt ((E / v) * 2) := by
    apply Real.le_sqrt_of_sq_le
    exact hcs.trans (mul_le_mul hsumA hsumG
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (div_nonneg hE hv.le))
  have hcoord (i : Fin n) :
      Real.log (1 + (u i / v) * gain i.val ^ 2) ≤ a i * gain i.val := by
    rw [← ha i, ← mul_pow]
    exact log_one_add_sq_le (mul_nonneg (Real.sqrt_nonneg _) (by unfold gain; positivity))
  exact div_le_div_of_nonneg_right
    ((Finset.sum_le_sum fun i _ => hcoord i).trans hnorm) (by norm_num)

private theorem zero_mem {n : ℕ} {v E : ℝ} (hE : 0 ≤ E) :
    0 ∈ feasibleValues n v E := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · simpa using hE
  · simp [score]

private theorem bounded_values {n : ℕ} {v E : ℝ} (hv : 0 < v) :
    BddAbove (feasibleValues n v E) := by
  refine ⟨Real.sqrt ((E / v) * 2) / 2, ?_⟩
  rintro _ ⟨u, hu, hs, rfl⟩
  exact score_le hv u hu hs

private theorem block_bounds {n : ℕ} {v E : ℝ} (hv : 0 < v) (hE : 0 ≤ E) :
    0 ≤ blockValue n v E ∧ blockValue n v E ≤ Real.sqrt ((E / v) * 2) / 2 := by
  refine ⟨le_csSup (bounded_values hv) (zero_mem hE), ?_⟩
  apply csSup_le ⟨0, zero_mem hE⟩
  rintro _ ⟨u, hu, hs, rfl⟩
  exact score_le hv u hu hs

private theorem first_coordinate_le (n : ℕ) {v E : ℝ} (hv : 0 < v) (hE : 0 ≤ E) :
    Real.log (1 + E / v) / 2 ≤ blockValue (n + 1) v E := by
  classical
  let u : Fin (n + 1) → ℝ := fun i => if i = 0 then E else 0
  apply le_csSup (bounded_values hv)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [u, hi, hE]
  · simp [u]
  · rw [score, Fin.sum_univ_succ]
    simp [u, gain, Fin.succ_ne_zero]

private theorem sqrt_cancel (a c : ℝ) (ha : 0 < a) :
    (Real.sqrt a * c / 2) / a = (c / 2) / Real.sqrt a := by
  apply (div_eq_div_iff ha.ne' (Real.sqrt_pos.mpr ha).ne').mpr
  calc
    Real.sqrt a * c / 2 * Real.sqrt a = (c / 2) * Real.sqrt a ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt ha.le]

open MathlibExt.Analysis.Convex.WaterFillingCertificate in
private theorem image_eq_feasibleValues (n : ℕ) (v E : ℝ) :
    (fun u : Fin n → ℝ => Real.log 2 *
      sumRateBits (fun i => (1 / ((i.val : ℝ) + 1)) ^ 2 / v) u) '' powerFeasible E =
    feasibleValues n v E := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hs (u : Fin n → ℝ) : Real.log 2 *
      sumRateBits (fun i => (1 / ((i.val : ℝ) + 1)) ^ 2 / v) u = score v u := by
    unfold sumRateBits score gain
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (1 / ((i.val : ℝ) + 1)) ^ 2 / v * u i = u i / v * (1 / ((i.val : ℝ) + 1)) ^ 2 by
      ring]
    field_simp
  ext r
  constructor
  · rintro ⟨u, ⟨hu, hsum⟩, rfl⟩
    exact ⟨u, hu, hsum, (hs u).symm⟩
  · rintro ⟨u, hu, hsum, rfl⟩
    exact ⟨u, ⟨hu, hsum⟩, hs u⟩

end InverseTimeGaussian

open InverseTimeGaussian
open MathlibExt.Analysis.Convex.WaterFillingCertificate

/-- **Vanishing parallel-Gaussian allocation rate for inverse-time gain.**
Let $P\ge 0$ and $v>0$. For each $n$, let $V_n$ be the supremum, over allocations
$u_1,\ldots,u_n\ge 0$ with $u_1+\cdots+u_n\le nP$, of the information objective
$\frac12\sum_{i=1}^n\log(1+u_i/(i^2v))$ in nats, that is $\log 2$ times the bit rate
`sumRateBits` at gains $\lambda_i=1/(i^2v)$ over the allocations of `powerFeasible`
(amplitude gain $1/i$ at use $i$ and noise variance $v$). Then
$V_n\ge\frac12\log(1+nP/v)$ for every $n\ge1$ (all power on the first use),
$V_n\le\frac12\sqrt{2nP/v}$ for every $n$, and $V_n/n\to0$ as $n\to\infty$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.22, p. 466, asks for zero channel capacity when
amplitude gains decay as $1/i$; Section 20.4, proof of Theorem 20.14, p. 402, motivates the
parallel-channel allocation formula. This declaration proves the allocation bounds and the
limit only, not the operational capacity statement of the exercise.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem inverse_time_gaussian_allocation {P v : ℝ} (hP : 0 ≤ P) (hv : 0 < v) :
    let V := fun n : ℕ => sSup ((fun u : Fin n → ℝ => Real.log 2 *
      sumRateBits (fun i => (1 / ((i.val : ℝ) + 1)) ^ 2 / v) u) '' powerFeasible ((n : ℝ) * P))
    (∀ n : ℕ, Real.log (1+((n+1:ℕ):ℝ)*P/v)/2 ≤ V (n+1)) ∧
    (∀ n : ℕ, V n ≤
      Real.sqrt ((((n : ℝ) * P) / v) * 2) / 2) ∧
    Tendsto (fun n : ℕ => V n / (n : ℝ)) atTop (𝓝 0) := by
  intro V
  have hV (n : ℕ) : V n = blockValue n v ((n : ℝ) * P) :=
    congrArg sSup (image_eq_feasibleValues n v _)
  simp only [hV]
  refine ⟨fun n => first_coordinate_le n hv (mul_nonneg (Nat.cast_nonneg _) hP),?_⟩
  have hb (n : ℕ) :=
    InverseTimeGaussian.block_bounds (n := n) hv (mul_nonneg (Nat.cast_nonneg n) hP)
  refine ⟨fun n => (hb n).2, ?_⟩
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto
      (fun n : ℕ => (Real.sqrt ((P / v) * 2) / 2) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hroot
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (hb n).1 (Nat.cast_nonneg n)) ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (Real.sqrt ((((n : ℝ) * P) / v) * 2) / 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right (hb n).2 hn'.le
    _ = _ := by
      rw [show (((n : ℝ) * P) / v) * 2 = (n : ℝ) * ((P / v) * 2) by ring,
        Real.sqrt_mul hn'.le, InverseTimeGaussian.sqrt_cancel _ _ hn']

end InformationTheory
