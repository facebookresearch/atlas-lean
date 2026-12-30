/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite frequency bands on the unit circle

Keep repeated frequencies during multiplication. Only the bounded profile needs to be
regrouped, before dilating it. To lift a real sum analytically, conjugate the individual
negative-frequency terms. This preserves their real parts and their coefficient norms.
-/

open Finset Real Metric
open scoped ComplexConjugate

noncomputable section

namespace MathlibExt.Analysis.BergmanPlateaux

/-- On the unit circle `f` is a finite sum of complex monomials with signed integer
frequencies of absolute values from `l` through `d` and sum of coefficient norms at most `b`.
Frequencies need not be distinct. -/
@[expose] public def Band (f : ℂ → ℝ) (l d : ℕ) (b : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ),
    (∀ i ∈ s, l ≤ (k i).natAbs ∧ (k i).natAbs ≤ d) ∧ (∑ i ∈ s, ‖a i‖) ≤ b ∧
    ∀ z : ℂ, ‖z‖ = 1 → (f z : ℂ) = ∑ i ∈ s, a i * z ^ k i

variable {f g : ℂ → ℝ} {l d L D : ℕ} {b B : ℝ}

/-- The constant real profile has a zero-frequency expansion of cost its absolute value. -/
public theorem Band.const (x : ℝ) : Band (fun _ => x) 0 0 |x| := by
  exact ⟨Unit, {()}, fun _ => x, fun _ => 0, by simp, by simp, by simp⟩

/-- Enlarging the band or the coefficient budget preserves an expansion. -/
public theorem Band.mono (h : Band f l d b) (hl : L ≤ l) (hd : d ≤ D) (hb : b ≤ B) :
    Band f L D B := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  exact ⟨ι, s, a, k, fun i hi => ⟨hl.trans (hk i hi).1, (hk i hi).2.trans hd⟩, ha.trans hb, he⟩

/-- Two expansions with a common lower frequency bound add, with the greater upper
frequency bound and the sum of the two coefficient budgets. -/
public theorem Band.add (h : Band f l d b) (h' : Band g l D B) :
    Band (fun z => f z + g z) l (max d D) (b + B) := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  obtain ⟨κ, t, c, j, hj, hc, he'⟩ := h'
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim a c, Sum.elim k j, ?_, ?_, ?_⟩
  · rintro (i | i) hi
    · rw [inl_mem_disjSum] at hi
      exact ⟨(hk i hi).1, le_max_of_le_left (hk i hi).2⟩
    · rw [inr_mem_disjSum] at hi
      exact ⟨(hj i hi).1, le_max_of_le_right (hj i hi).2⟩
  · rw [sum_disjSum]
    exact add_le_add ha hc
  · intro z hz
    rw [Complex.ofReal_add, he z hz, he' z hz, sum_disjSum]
    rfl

/-- Negation does not change the frequency or cost bounds. -/
public theorem Band.neg (h : Band f l d b) : Band (fun z => -f z) l d b := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  refine ⟨ι, s, fun i => -a i, k, hk, by simpa using ha, ?_⟩
  intro z hz
  simp only [Complex.ofReal_neg, he z hz, neg_mul, Finset.sum_neg_distrib]

/-- Multiplication shifts the second band by at most the first upper frequency, and the
coefficient budget is at most the product of the two budgets. -/
public theorem Band.mul (h : Band f l d b) (h' : Band g L D B) :
    Band (fun z => f z * g z) (L - d) (d + D) (b * B) := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  obtain ⟨κ, t, c, j, hj, hc, he'⟩ := h'
  refine ⟨ι × κ, s ×ˢ t, fun p => a p.1 * c p.2, fun p => k p.1 + j p.2, ?_, ?_, ?_⟩
  · rintro ⟨i, m⟩ hp
    obtain ⟨hi, hm⟩ := mem_product.mp hp
    have := hk i hi
    have := hj m hm
    dsimp
    omega
  · rw [sum_product]
    simp only [norm_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul ha hc (by positivity) (le_trans (by positivity) ha)
  · intro z hz
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    rw [Complex.ofReal_mul, he z hz, he' z hz, sum_product, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [zpow_add₀ hn]
    ring

/-- Pulling back a profile by the `N`th power multiplies both frequency bounds by `N`
without changing the coefficient budget. -/
public theorem Band.dilate (h : Band f l d b) (N : ℕ) :
    Band (fun z => f (z ^ N)) (N * l) (N * d) b := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  refine ⟨ι, s, a, fun i => N * k i, ?_, ha, ?_⟩
  · intro i hi
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨Nat.mul_le_mul_left _ (hk i hi).1, Nat.mul_le_mul_left _ (hk i hi).2⟩
  · intro z hz
    rw [he _ (by rw [norm_pow, hz, one_pow])]
    simp only [zpow_mul, zpow_natCast]

private theorem avg_mode (k : ℤ) :
    circleAverage (fun z : ℂ => z ^ k) 0 1 = if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, circleAverage_const]
  cases k with
  | ofNat n =>
    have hn : n ≠ 0 := by rintro rfl; exact h rfl
    have hd : Differentiable ℂ (fun z : ℂ => z ^ n) := by fun_prop
    simpa [hn] using (hd.differentiableOn.diffContOnCl.circleAverage (c := 0) (R := 1))
  | negSucc n =>
    have hd : Differentiable ℂ (fun z : ℂ => z ^ (n + 1)) := by fun_prop
    rw [show (fun z : ℂ => z ^ Int.negSucc n) = (fun z : ℂ => z⁻¹ ^ (n + 1)) by
      ext z; simp [zpow_negSucc], circleAverage_zero_one_congr_inv (f := fun z => z ^ (n + 1))]
    simpa using (hd.differentiableOn.diffContOnCl.circleAverage (c := 0) (R := 1))

/-- The angular mean of a finite Laurent sum on the unit circle is the sum of the
coefficients at frequency zero, including repeated terms. -/
public theorem mean_modes {ι : Type} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) :
    circleAverage (fun z : ℂ => ∑ i ∈ s, a i * z ^ k i) 0 1 =
      ∑ i ∈ s, if k i = 0 then a i else 0 := by
  have hc (n : ℤ) : ContinuousOn (fun z : ℂ => z ^ n) (sphere 0 1) :=
    continuousOn_id.zpow₀ n fun z hz => Or.inl
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne one_ne_zero))
  rw [circleAverage_fun_sum (f := fun i z => a i * z ^ k i) (fun i _ =>
    ((hc (k i)).const_mul (a i)).circleIntegrable zero_le_one)]
  apply sum_congr rfl
  intro i _
  have ht : circleAverage (fun z : ℂ => a i * z ^ k i) 0 1 =
      a i * circleAverage (fun z : ℂ => z ^ k i) 0 1 :=
    circleAverage_fun_smul (a := a i) (f := fun z : ℂ => z ^ k i)
  rw [ht, avg_mode]
  split <;> simp_all

private theorem coefficient {ι : Type} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ)
    (he : ∀ z : ℂ, ‖z‖ = 1 → (f z : ℂ) = ∑ i ∈ s, a i * z ^ k i) (j : ℤ) :
    (∑ i ∈ s with k i = j, a i) =
      circleAverage (fun z : ℂ => (f z : ℂ) * z ^ (-j)) 0 1 := by
  rw [sum_filter]
  have h := mean_modes s a (fun i => k i - j)
  simp only [sub_eq_zero] at h
  rw [← h]
  apply circleAverage_congr_sphere
  rw [abs_one]
  intro z hz
  have hz' := mem_sphere_zero_iff_norm.mp hz
  dsimp only
  rw [he z hz', sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mp (hz'.trans_ne one_ne_zero)), mul_assoc]

/-- Regroup a continuous profile of mean zero and modulus at most one on the unit circle.
With upper frequency `d`, the result has no constant term and costs at most `2d + 1`. -/
public theorem Band.regroup (h : Band f 0 d b) (hc : Continuous f)
    (hm : circleAverage f 0 1 = 0) (hb : ∀ z : ℂ, ‖z‖ = 1 → |f z| ≤ 1) :
    Band f 1 d (2 * d + 1 : ℝ) := by
  obtain ⟨ι, s, a, k, hk, _, he⟩ := h
  let t := Icc (-(d : ℤ)) (d : ℤ)
  let c := fun j : ℤ => ∑ i ∈ s with k i = j, a i
  have hc₀ : c 0 = 0 := by
    unfold c
    rw [coefficient s a k he]
    simp only [neg_zero, zpow_zero, mul_one]
    have h' := Complex.ofRealCLM.circleAverage_comp_comm
      (hc.continuousOn.circleIntegrable (c := 0) (zero_le_one : (0 : ℝ) ≤ 1))
    rw [hm, map_zero] at h'
    exact h'
  refine ⟨ℤ, t.erase 0, c, id, ?_, ?_, ?_⟩
  · intro j hj
    have h₁ := (mem_erase.mp hj).1
    have h₂ := mem_Icc.mp (mem_erase.mp hj).2
    simp only [id]
    omega
  · have hcard : t.card = 2 * d + 1 := by unfold t; rw [Int.card_Icc]; omega
    calc
      _ ≤ ∑ _j ∈ t.erase 0, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        unfold c
        rw [coefficient s a k he]
        refine norm_circleAverage_le_circleAverage_norm.trans ?_
        apply circleAverage_mono_on_of_le_circle
        · apply ContinuousOn.circleIntegrable zero_le_one
          have hz : ContinuousOn (fun z : ℂ => z ^ (-j)) (sphere 0 1) :=
            continuousOn_id.zpow₀ _ fun z h => Or.inl
              (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp h).trans_ne one_ne_zero))
          exact ((Complex.continuous_ofReal.comp hc).continuousOn.fun_mul hz).norm
        · rw [abs_one]
          intro z hz
          have hz' := mem_sphere_zero_iff_norm.mp hz
          simpa [norm_mul, norm_zpow, hz'] using hb z hz'
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (card_erase_le.trans hcard.le)
  · intro z hz
    have hmap (i) (hi : i ∈ s) : k i ∈ t := by
      have := (hk i hi).2
      rw [show t = Icc (-(d : ℤ)) d from rfl, mem_Icc]
      omega
    have h₀ : (0 : ℤ) ∈ t := mem_Icc.mpr (by omega)
    rw [he z hz, ← sum_fiberwise_of_maps_to hmap (fun i => a i * z ^ k i)]
    refine Eq.trans (b := ∑ j ∈ t, c j * z ^ j) ?_ ?_
    · refine sum_congr rfl fun j _ => ?_
      unfold c
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    · simpa only [hc₀, zero_mul, add_zero, id] using
        (sum_erase_add t (fun j => c j * z ^ j) h₀).symm

private theorem reflect (k : ℤ) (a : ℂ) :
    ∃ c : ℂ, ‖c‖ = ‖a‖ ∧ ∀ z : ℂ, ‖z‖ = 1 → (c * z ^ k.natAbs).re = (a * z ^ k).re := by
  cases k with
  | ofNat n => exact ⟨a, rfl, fun z _ => by simp⟩
  | negSucc n =>
    refine ⟨conj a, by simp, fun z hz => ?_⟩
    have hi : conj z = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', hz]; simp)
    rw [← Complex.conj_re (conj a * _), map_mul, starRingEnd_self_apply, map_pow, hi]
    simp [zpow_negSucc]

private theorem radial_term (k : ℕ) (a z : ℂ) (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) : ‖a * (r * z) ^ k - a * z ^ k‖ ≤ ‖a‖ * (k * (1 - r)) := by
  have h : 1 + k * (r - 1) ≤ r ^ k := by
    simpa using one_add_mul_le_pow (show -2 ≤ r - 1 by linarith) k
  rw [mul_pow, ← mul_sub, ← sub_one_mul, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr hr'))]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- A real profile in the band `[l,d]` has an entire lift whose boundary real part is the
profile. At modulus at most one its norm is bounded by `b` times the modulus to the power
`l`, and its variation from radius one to `0 ≤ r ≤ 1` is at most `b * d * (1 - r)`. -/
public theorem Band.lift (h : Band f l d b) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ z, ‖z‖ = 1 → (A z).re = f z) ∧
      (∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ b * ‖z‖ ^ l) ∧
      ∀ z, ‖z‖ = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖A (r * z) - A z‖ ≤ b * d * (1 - r) := by
  obtain ⟨ι, s, a, k, hk, ha, he⟩ := h
  choose c hc hc' using fun i => reflect (k i) (a i)
  refine ⟨fun z => ∑ i ∈ s, c i * z ^ (k i).natAbs, by fun_prop, ?_, ?_, ?_⟩
  · intro z hz
    rw [Complex.re_sum, ← Complex.ofReal_re (f z), he z hz, Complex.re_sum]
    exact sum_congr rfl fun i _ => hc' i z hz
  · intro z hz
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, ‖a i‖ * ‖z‖ ^ l := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul, hc, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz (hk i hi).1)
          (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  · intro z hz r hr hr'
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, ‖a i‖ * (d * (1 - r)) := by
        apply sum_le_sum
        intro i hi
        refine (radial_term _ _ _ hz hr hr').trans ?_
        rw [hc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (hk i hi).2) (sub_nonneg.mpr hr')) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, mul_assoc b]
        exact mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity) (sub_nonneg.mpr hr'))

end MathlibExt.Analysis.BergmanPlateaux
