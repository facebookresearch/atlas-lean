/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.KadiriStechkin
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Boundary conditions for a weighted sum of paired reciprocal distances
-/

@[expose] public section

namespace MetaMathlibExt.KadiriZeroFreeRegionRefined

open Complex Set Metric

variable {n : ℕ} (a w : Fin n → ℝ) (ha : ∀ i, 0 < a i)

private noncomputable def kern (b y : ℝ) := ∑ i, w i * K (1 + a i) b y

private theorem kern_symm (b y : ℝ) : kern a w (1 - b) y = kern a w b y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [K, K, show 1 + a i - (1 - b) = 1 + a i - 1 + b by ring,
    show 1 + a i - 1 + (1 - b) = 1 + a i - b by ring, add_comm]

private theorem kern_even (b y : ℝ) : kern a w b (-y) = kern a w b y := by
  simp only [kern, K, neg_sq]

private noncomputable def F (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * (1 / (1 + (a i : ℂ) - z) + 1 / ((a i : ℂ) + z))

private theorem F_re (z : ℂ) : (F a w z).re = kern a w z.re z.im := by
  rw [F, kern, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [re_ofReal_mul, add_re, one_div, inv_re, normSq_apply, sub_re, one_re,
    ofReal_re, sub_im, add_im, one_im, ofReal_im, zero_add, zero_sub, neg_mul_neg, K,
    add_sub_cancel_left, sq]

include ha in
private theorem kern_rectangle {r L U C : ℝ} (hr : 0 ≤ r)
    (hv : ∀ t ∈ Icc L U, C ≤ kern a w r t)
    (hl : ∀ b ∈ Icc r (1 - r), C ≤ kern a w b L)
    (hu : ∀ b ∈ Icc r (1 - r), C ≤ kern a w b U)
    {b y : ℝ} (hb : b ∈ Icc r (1 - r)) (hy : y ∈ Icc L U) : C ≤ kern a w b y := by
  let S := Icc r (1 - r) ×ℂ Icc L U
  have hs : IsClosed S := isClosed_Icc.reProdIm isClosed_Icc
  have hd : DifferentiableOn ℂ (fun z => exp (-F a w z)) S := by
    apply DifferentiableOn.cexp
    apply DifferentiableOn.neg
    refine DifferentiableOn.fun_sum fun i _ => ?_
    have hn (z : ℂ) (hz : z ∈ S) : 1 + (a i : ℂ) - z ≠ 0 := by
      intro he
      have := congrArg re he
      rw [sub_re, add_re, one_re, ofReal_re, zero_re] at this
      linarith [hz.1.2, ha i]
    have hp (z : ℂ) (hz : z ∈ S) : (a i : ℂ) + z ≠ 0 := by
      intro he
      have := congrArg re he
      rw [add_re, ofReal_re, zero_re] at this
      linarith [hz.1.1, ha i]
    exact (differentiableOn_const _).mul
      (((differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id) hn).add
        ((differentiableOn_const _).div ((differentiableOn_const _).add differentiableOn_id) hp))
  have hfront (z : ℂ) (hz : z ∈ frontier S) : ‖exp (-F a w z)‖ ≤ Real.exp (-C) := by
    rw [norm_exp, neg_re, F_re, Real.exp_le_exp, neg_le_neg_iff]
    change z ∈ frontier (Icc r (1 - r) ×ℂ Icc L U) at hz
    rw [frontier_reProdIm, isClosed_Icc.closure_eq, isClosed_Icc.closure_eq,
      frontier_Icc (hy.1.trans hy.2), frontier_Icc (hb.1.trans hb.2)] at hz
    rcases hz with ⟨hb', hl' | hu'⟩ | ⟨hr' | hr', ht⟩
    · rw [show z.im = L from hl']; exact hl _ hb'
    · rw [show z.im = U from hu']; exact hu _ hb'
    · rw [show z.re = r from hr']; exact hv _ ht
    · rw [show z.re = 1 - r from hr', kern_symm]; exact hv _ ht
  have hz : (⟨b, y⟩ : ℂ) ∈ closure S := subset_closure (show _ ∈ S from ⟨hb, hy⟩)
  have h := norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Icc _ _).reProdIm (isBounded_Icc _ _))
    (show DiffContOnCl ℂ (fun z => exp (-F a w z)) S from
      ⟨hd, by rw [hs.closure_eq]; exact hd.continuousOn⟩) hfront hz
  rwa [norm_exp, neg_re, F_re, Real.exp_le_exp, neg_le_neg_iff] at h

private theorem kern_lower {Y : ℝ} (hY : 0 < Y) (b : ℝ) :
    -(∑ i, |w i|) / Y ≤ kern a w b Y := by
  have h (x : ℝ) : |x / (x ^ 2 + Y ^ 2)| ≤ 1 / (2 * Y) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + Y ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (|x| - Y), sq_abs x]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hk : |K (1 + a i) b Y| ≤ 1 / Y := by
    refine (abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans_eq ?_)
    ring
  refine le_trans ?_ (neg_abs_le _)
  rw [abs_mul, neg_div, neg_le_neg_iff, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

include ha in
/-- A weighted paired kernel is nonnegative on the central strip up to height `10` and
on the whole unit strip above height `10` in absolute value if it is nonnegative on the
inner vertical edges, at height `10`, and on the outer vertical edges above that height.
The offsets `a i` from the right edge must be strictly positive. -/
theorem paired_of_boundary {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ y : ℝ, 0 ≤ ∑ i, w i * K (1 + a i) r y)
    (hh : ∀ b : ℝ, 0 < b → b < 1 → 0 ≤ ∑ i, w i * K (1 + a i) b 10)
    (ho : ∀ y : ℝ, 10 ≤ y → 0 ≤ ∑ i, w i * K (1 + a i) 0 y)
    {b y : ℝ} (hb : 0 < b) (hb' : b < 1) (hy : |y| ≤ 10 → r ≤ b ∧ r ≤ 1 - b) :
    0 ≤ ∑ i, w i * K (1 + a i) b y := by
  have hh' (u : ℝ) (hu : u ∈ Icc 0 1) : 0 ≤ kern a w u 10 := by
    rcases hu.1.eq_or_lt with hu₀ | hu₀
    · rw [← hu₀]; exact ho _ le_rfl
    rcases hu.2.eq_or_lt with hu₁ | hu₁
    · rw [hu₁, ← sub_zero (1 : ℝ), kern_symm]; exact ho _ le_rfl
    exact hh u hu₀ hu₁
  rcases le_or_gt |y| 10 with h | h
  · have hb0 (u : ℝ) (hu : u ∈ Icc r (1 - r)) : u ∈ Icc 0 1 :=
      ⟨hr.trans hu.1, hu.2.trans (by linarith)⟩
    exact kern_rectangle a w ha hr (fun t _ => hv t)
      (fun u hu => by rw [kern_even]; exact hh' u (hb0 u hu))
      (fun u hu => hh' u (hb0 u hu)) ⟨(hy h).1, by linarith [(hy h).2]⟩ (abs_le.mp h)
  change 0 ≤ kern a w b y
  rw [show kern a w b y = kern a w b |y| by rcases abs_choice y with he | he <;>
    simp [he, kern_even]]
  by_contra! hn
  let C := kern a w b |y| / 2
  have hc : C < 0 := by dsimp [C]; linarith
  obtain ⟨Y, hY, hY'⟩ := exists_gt (max |y| ((∑ i, |w i|) / (-C))) |>.imp fun Y h =>
    max_lt_iff.mp h
  have hY0 : 0 < Y := by linarith
  have hu (u : ℝ) (_ : u ∈ Icc 0 (1 - 0)) : C ≤ kern a w u Y := by
    refine le_trans ?_ (kern_lower a w hY0 u)
    rw [le_div_iff₀ hY0]
    rw [div_lt_iff₀ (by linarith)] at hY'
    nlinarith
  have h' := kern_rectangle a w ha (r := 0) le_rfl
    (fun t ht => hc.le.trans (ho t ht.1))
    (fun u hu => hc.le.trans (hh' u (by simpa using hu))) hu
    (b := b) (y := |y|) ⟨hb.le, by linarith⟩ ⟨h.le, hY.le⟩
  dsimp [C] at h'
  linarith

end MetaMathlibExt.KadiriZeroFreeRegionRefined
