/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Averaging the displacements of an increasing map and its inverse

No change of variables involving a derivative of the map is available. Instead, bounding the
two areas by rectangles gives a cancellation between the primitives of the displacements.
-/

open Set Filter Topology intervalIntegral
open MeasureTheory (volume)

noncomputable section

namespace MobiusMaximal

/-- Signed displacement of an increasing bijection of the line. -/
@[expose] public def shift (g : ℝ ≃o ℝ) (x : ℝ) : ℝ := g x - x

private def area (g : ℝ ≃o ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, g t

private lemma rectangles (g : ℝ ≃o ℝ) {x y : ℝ} (h : x ≤ y) :
    (y - x) * g x ≤ area g y - area g x ∧ area g y - area g x ≤ (y - x) * g y := by
  rw [area, area, integral_interval_sub_left (g.continuous.intervalIntegrable _ _)
    (g.continuous.intervalIntegrable _ _)]
  constructor
  · simpa only [integral_const, smul_eq_mul] using integral_mono_on h
      (continuous_const.intervalIntegrable _ _) (g.continuous.intervalIntegrable (μ := volume) _ _)
      (fun _ ht => g.monotone ht.1)
  · simpa only [integral_const, smul_eq_mul] using integral_mono_on h
      (g.continuous.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable _ _)
      (fun _ ht => g.monotone ht.2)

private def error (g : ℝ ≃o ℝ) (x : ℝ) := area g x + area g.symm (g x) - x * g x

private lemma error_le (g : ℝ ≃o ℝ) (x y : ℝ) :
    |error g y - error g x| ≤ |y - x| * |g y - g x| := by
  have haux (a b : ℝ) (h : a ≤ b) :
      |error g b - error g a| ≤ |b - a| * |g b - g a| := by
    obtain ⟨h₁, h₂⟩ := rectangles g h
    obtain ⟨h₃, h₄⟩ := rectangles g.symm (g.monotone h)
    simp only [OrderIso.symm_apply_apply] at h₃ h₄
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (g.monotone h))]
    unfold error
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total x y with h | h
  · exact haux x y h
  · rw [abs_sub_comm, abs_sub_comm y, abs_sub_comm (g y)]
    exact haux y x h

private lemma error_eq (g : ℝ ≃o ℝ) (x y : ℝ) : error g x = error g y := by
  have hd (a : ℝ) : HasDerivAt (error g) 0 a := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t => |g (a + t) - g a|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hh : Continuous (fun t => |g (a + t) - g a|) := by fun_prop
      simpa using (hh.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have ht0 : t ≠ 0 := ht'
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht0)]
    simpa using error_le g a (a + t)
  exact is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt) (fun a => (hd a).deriv) x y

private def prim (g : ℝ ≃o ℝ) (x : ℝ) := area g x - x ^ 2 / 2

private lemma prim_sub (g : ℝ ≃o ℝ) (x y : ℝ) :
    prim g y - prim g x = ∫ t in x..y, shift g t := by
  have hi : (∫ t in x..y, t) = y ^ 2 / 2 - x ^ 2 / 2 := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => t ^ 2 / 2)
    · intro t _
      convert (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      ring
    · exact continuous_id.intervalIntegrable _ _
  unfold shift prim area
  rw [integral_sub (g.continuous.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
    hi, ← integral_interval_sub_left (g.continuous.intervalIntegrable 0 y)
      (g.continuous.intervalIntegrable 0 x)]
  ring

/-- The two signed areas, over an interval and its image, cancel up to endpoint squares.
This identity does not require absolute continuity of either map. -/
public theorem integral_shift_add_symm (g : ℝ ≃o ℝ) (x y : ℝ) :
    (∫ t in x..y, shift g t) + (∫ t in g x..g y, shift g.symm t) =
      (shift g x ^ 2 - shift g y ^ 2) / 2 := by
  rw [← prim_sub, ← prim_sub]
  have h := error_eq g x y
  unfold error at h
  unfold prim shift
  linarith

private lemma paired_bound {g : ℝ ≃o ℝ} {L R d x y z : ℝ} (hd : 0 ≤ d)
    (hx : x ∈ Icc L R) (hy : z + y ∈ Icc L R) (hgy : g (z + y) ∈ Icc L R)
    (hz : z + g x ∈ Icc L R)
    (hg : ∀ t ∈ Icc L R, |shift g t| ≤ d) (hi : ∀ t ∈ Icc L R, |shift g.symm t| ≤ d) :
    |prim g (z + y) + prim g.symm (z + g x) - error g (z + y)| ≤ d * (3 * d + |x - y|) := by
  have h₁ : |prim g.symm (z + g x) - prim g.symm (g (z + y))| ≤ d * |z + g x - g (z + y)| := by
    rw [prim_sub, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact hi t (uIcc_subset_Icc hgy hz (uIoc_subset_uIcc ht))
  have h₂ : |z + g x - g (z + y)| ≤ d + |x - y| + d := by
    have hx' := abs_le.mp (hg x hx)
    have hy' := abs_le.mp (hg _ hy)
    unfold shift at hx' hy'
    exact abs_le.mpr ⟨by linarith [neg_le_abs (x - y)], by linarith [le_abs_self (x - y)]⟩
  have hs : (g (z + y) - (z + y)) ^ 2 ≤ d ^ 2 := by
    simpa only [shift, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg _ hy) 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd
  rw [abs_le] at h₁ ⊢
  unfold error prim
  unfold prim at h₁
  constructor <;> nlinarith [h₁.1, h₁.2, sq_nonneg (g (z + y) - (z + y))]

variable {ι : Type*} {s : Finset ι} {q w : ι → ℝ} {j : ι}

/-- The supporting inequality for a configuration `q` with coefficients `w`,
tested at every positive scale and every translation against the displacement of `g`. -/
@[expose] public def Supports (s : Finset ι) (q w : ι → ℝ) (g : ℝ ≃o ℝ) : Prop :=
  ∀ x a : ℝ, 0 < a → (∑ i ∈ s, w i * shift g (q i * a + x)) ≤
    ∑ i ∈ s, shift g (q i * a + x) ^ 2 / a

private def avg (g : ℝ ≃o ℝ) (b x c : ℝ) := ∫ t in b..2 * b, shift g (c * t + x)

private lemma avg_le {g : ℝ ≃o ℝ} {b d x : ℝ} (hb : 0 < b) (hs : Supports s q w g)
    (hd : ∀ t ∈ Icc b (2 * b), ∀ i ∈ s, |shift g (q i * t + x)| ≤ d) :
    ∑ i ∈ s, w i * avg g b x (q i) ≤ s.card * (d ^ 2 : ℝ) := by
  have h : Continuous (shift g) := g.continuous.sub continuous_id
  have hi (i : ι) (_ : i ∈ s) : IntervalIntegrable
      (fun t => w i * shift g (q i * t + x)) volume b (2 * b) := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [avg, ← integral_const_mul, ← integral_finsetSum hi]
  have hb' : b ≤ 2 * b := by linarith
  have he : (∫ _t in b..2 * b, (s.card : ℝ) * (d^2 / b)) = s.card * d ^ 2 := by
    rw [integral_const, smul_eq_mul]
    field_simp
    ring
  rw [← he]
  refine integral_mono_on hb' ?_ (continuous_const.intervalIntegrable _ _) ?_
  · exact (continuous_finsetSum s fun i _ =>
      (show Continuous (fun t => w i * shift g (q i * t + x)) by fun_prop)).intervalIntegrable _ _
  intro t ht
  refine (hs x t (hb.trans_le ht.1)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => div_le_div₀ (sq_nonneg d) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hd t ht i hi) 2) hb ht.1

private lemma avg_pair {g : ℝ ≃o ℝ} {L R b d x y c : ℝ} (hd : 0 ≤ d)
    (hx : x ∈ Icc L R) (hg : ∀ t ∈ Icc L R, |shift g t| ≤ d)
    (hi : ∀ t ∈ Icc L R, |shift g.symm t| ≤ d) (hc : c ≠ 0)
    (hb : 0 < b) (hm : ∀ t ∈ Icc b (2 * b), c * t + y ∈ Icc (L + d) (R - d) ∧
      c * t + x ∈ Icc (L + d) (R - d)) :
    |avg g b y c + avg g.symm b (g x) c| ≤ (2 * |c⁻¹|) * (d * (3 * d + |x - y|)) := by
  have hp (t : ℝ) (ht : t ∈ Icc b (2 * b)) :
      |prim g (c * t + y) + prim g.symm (c * t + g x) - error g (c * t + y)| ≤
        d * (3 * d + |x - y|) := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hm t ht
    have hy : c * t + y ∈ Icc L R := ⟨by linarith, by linarith⟩
    have he := abs_le.mp (hg _ hy)
    have hf := abs_le.mp (hg _ hx)
    unfold shift at he hf
    exact paired_bound hd hx hy ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hg hi
  have h₁ := hp b ⟨le_rfl, by linarith⟩
  have h₂ := hp (2 * b) ⟨by linarith, le_rfl⟩
  rw [error_eq g (c * b + y) (c * (2 * b) + y)] at h₁
  rw [avg, avg, integral_comp_mul_add _ hc, integral_comp_mul_add _ hc, smul_eq_mul,
    smul_eq_mul, ← prim_sub, ← prim_sub, ← mul_add, abs_mul]
  rw [mul_comm 2 |c⁻¹|, mul_assoc |c⁻¹|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private def coeff (s : Finset ι) (q w : ι → ℝ) : ℝ :=
  2 * s.card + ∑ i ∈ s, |w i| * (2 * |(q i)⁻¹|)

private lemma oscillation_aux {g : ℝ ≃o ℝ} {L R b d x y : ℝ} (hd : 0 ≤ d) (hb : 0 < b)
    (hx : x ∈ Icc L R) (hy : y ∈ Icc L R) (hj : j ∈ s) (hz : q j = 0)
    (hq : Function.Injective q) (hs : Supports s q w g) (hs' : Supports s q w g.symm)
    (hg : ∀ t ∈ Icc L R, |shift g t| ≤ d) (hi : ∀ t ∈ Icc L R, |shift g.symm t| ≤ d)
    (hm : ∀ t ∈ Icc b (2 * b), ∀ i ∈ s, i ≠ j → q i * t + y ∈ Icc (L + d) (R - d) ∧
      q i * t + x ∈ Icc (L + d) (R - d)) :
    w j * b * (shift g y - shift g x) ≤ coeff s q w * (d * (3 * d + |x - y|)) := by
  classical
  have h₁ : (∑ i ∈ s, w i * avg g b y (q i)) ≤ s.card * d ^ 2 := by
    apply avg_le hb hs
    intro t ht i his
    apply hg
    by_cases he : i = j
    · simpa [he, hz] using hy
    · obtain ⟨h, h'⟩ := (hm t ht i his he).1
      exact ⟨by linarith, by linarith⟩
  have h₂ : (∑ i ∈ s, w i * avg g.symm b (g x) (q i)) ≤ s.card * d ^ 2 := by
    apply avg_le hb hs'
    intro t ht i his
    by_cases he : i = j
    · simpa [he, hz, shift, abs_sub_comm] using hg x hx
    · obtain ⟨h, h'⟩ := (hm t ht i his he).2
      have he' := abs_le.mp (hg x hx)
      unfold shift at he'
      exact hi _ ⟨by linarith, by linarith⟩
  let A (i : ι) := w i * (avg g b y (q i) + avg g.symm b (g x) (q i))
  let E := d * (3 * d + |x - y|)
  have he : d ^ 2 ≤ E := by dsimp [E]; nlinarith [mul_nonneg hd (abs_nonneg (x - y))]
  have hA : (∑ i ∈ s, A i) ≤ 2 * s.card * E := by
    simp only [A, mul_add, Finset.sum_add_distrib]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s.card)]
  have hB : (∑ i ∈ s.erase j, -A i) ≤ (∑ i ∈ s, |w i| * (2 * |(q i)⁻¹|)) * E := by
    rw [← Finset.sum_erase_add s (fun i => |w i| * (2 * |(q i)⁻¹|)) hj, hz]
    simp only [inv_zero, abs_zero, mul_zero, add_zero, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi'
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi'
    refine (neg_le_abs (A i)).trans ?_
    dsimp only [A]
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (avg_pair hd hx hg hi
      (fun h => hne (hq (h.trans hz.symm))) hb (fun t ht => hm t ht i his hne)) (abs_nonneg _)
  have hj' : A j = w j * b * (shift g y - shift g x) := by
    simp [A, avg, hz, integral_const, shift]
    ring
  rw [← Finset.sum_erase_add _ _ hj, hj'] at hA
  rw [Finset.sum_neg_distrib] at hB
  unfold coeff
  change _ ≤ _ * E
  linarith

/-- A support inequality for a map and its inverse bounds the oscillation of its displacement.
The other sample points must stay at least `d` inside the interval for scales in `[b,2b]`. -/
public theorem shift_oscillation (s : Finset ι) (q w : ι → ℝ) (j : ι) (hj : j ∈ s)
    (hz : q j = 0) (hw : w j ≠ 0) (hq : Function.Injective q) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ ≃o ℝ) (L R d x y : ℝ), 0 ≤ d → x ∈ Icc L R → y ∈ Icc L R →
      Supports s q w g → Supports s q w g.symm →
      (∀ t ∈ Icc L R, |shift g t| ≤ d) → (∀ t ∈ Icc L R, |shift g.symm t| ≤ d) →
      (∀ t ∈ Icc b (2 * b), ∀ i ∈ s, i ≠ j → q i * t + y ∈ Icc (L + d) (R - d) ∧
        q i * t + x ∈ Icc (L + d) (R - d)) →
      |shift g y - shift g x| ≤ C * (d * (3 * d + |x - y|)) := by
  have hne := abs_pos.mpr (mul_ne_zero hw hb.ne')
  have hc : 0 < coeff s q w := by
    have hcard := Finset.card_pos.mpr (show s.Nonempty from ⟨j, hj⟩)
    unfold coeff
    positivity
  refine ⟨coeff s q w / |w j * b|, div_pos hc hne, ?_⟩
  intro g L R d x y hd hx hy hs hs' hg hi hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hne, mul_comm, ← abs_mul]
  refine abs_le.mpr ⟨?_, oscillation_aux hd hb hx hy hj hz hq hs hs' hg hi hm⟩
  have h := oscillation_aux hd hb hy hx hj hz hq hs hs' hg hi
    (fun t ht i his he => (hm t ht i his he).symm)
  rw [abs_sub_comm y x] at h
  linarith

end MobiusMaximal
