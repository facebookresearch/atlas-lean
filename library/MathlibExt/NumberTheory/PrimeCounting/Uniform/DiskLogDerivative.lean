/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville

/-!
# A logarithmic derivative estimate with prescribed zeros

We use the zero removal argument of MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion
for entire functions. A subadditive estimate treats the real part and the norm together.
Two distinct prescribed zeros can be retained in the real part estimate.
-/

open Complex Filter Metric Set
open scoped Topology

namespace Complex

/-- The function $f$ is entire, $f(w) ≠ 0$, and $|f(z)| ≤ e^M |f(w)|$ on $|z-w|=1/2$. -/
public structure DiskBound (f : ℂ → ℂ) (w : ℂ) (M : ℝ) : Prop where
  entire : Differentiable ℂ f
  center : f w ≠ 0
  bound : ∀ z ∈ sphere w (1 / 2), ‖f z‖ ≤ Real.exp M * ‖f w‖

namespace DiskBound
variable {f : ℂ → ℂ} {w s ρ : ℂ} {M : ℝ}

private lemma inside (h : DiskBound f w M) {z : ℂ} (hz : z ∈ closedBall w (1 / 2)) :
    ‖f z‖ ≤ Real.exp M * ‖f w‖ := by
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball w (1 / 2)) isBounded_ball
    h.entire.differentiableOn.diffContOnCl ?_ ?_
  · rw [frontier_ball w (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    exact h.bound
  · rwa [closure_ball w (by norm_num : (1 : ℝ) / 2 ≠ 0)]

private lemma nonneg (h : DiskBound f w M) : 0 ≤ M := by
  have h₀ := h.inside (mem_closedBall_self (by norm_num))
  exact Real.one_le_exp_iff.mp (le_of_mul_le_mul_right (by simpa using h₀)
    (norm_pos_iff.mpr h.center))

private lemma remove (h : DiskBound f w M) (hr : ρ ∈ closedBall w (1 / 6))
    (hz : f ρ = 0) :
    DiskBound (dslope f ρ) w (M - 1 / 2) ∧ ∀ z, f z = (z - ρ) * dslope f ρ z := by
  have he (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
    simpa [smul_eq_mul, hz] using (sub_smul_dslope f ρ z).symm
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact h.entire.differentiableOn
  · exact fun e ↦ h.center (by rw [he w, e, mul_zero])
  · intro z hzw
    have hb := h.bound z hzw
    rw [he z, he w, norm_mul, norm_mul, ← dist_eq, ← dist_eq] at hb
    have hr' : dist w ρ ≤ 1 / 6 := by rw [dist_comm]; exact hr
    have hl : 1 / 3 ≤ dist z ρ := by
      rw [mem_sphere] at hzw
      linarith [dist_triangle z w ρ, dist_triangle z ρ w, mem_closedBall.mp hr]
    have ht : Real.exp M ≤ 2 * Real.exp (M - 1 / 2) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      linarith [Real.log_two_gt_d9]
    have hp : 0 ≤ dist w ρ := dist_nonneg
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 1 / 3)
    calc
      _ ≤ dist z ρ * ‖dslope f ρ z‖ := by gcongr
      _ ≤ _ := hb.trans <| calc
        _ ≤ (2 * Real.exp (M - 1 / 2)) * (1 / 6 * ‖dslope f ρ w‖) := by gcongr
        _ = _ := by ring

private lemma split_deriv (h : DiskBound f w M) (hr : ρ ∈ closedBall w (1 / 6))
    (hz : f ρ = 0) (hs : f s ≠ 0) :
    logDeriv f s = (s - ρ)⁻¹ + logDeriv (dslope f ρ) s := by
  obtain ⟨hd, he⟩ := h.remove hr hz
  have hn : s - ρ ≠ 0 := by intro e; exact hs (by rw [he s, e, zero_mul])
  have hds : dslope f ρ s ≠ 0 := by intro e; exact hs (by rw [he s, e, mul_zero])
  have eq : f = (fun z ↦ z - ρ) * dslope f ρ := funext he
  conv_lhs => rw [eq, logDeriv_mul (f := fun z ↦ z - ρ) s hn hds
    (by fun_prop) (hd.entire s)]
  simp [logDeriv_apply]

private lemma no_zeros (h : DiskBound f w M) (hs : s ∈ closedBall w (1 / 12))
    (hn : ∀ z ∈ closedBall w (1 / 6), f z ≠ 0) :
    ‖logDeriv f s‖ ≤ 144 * (M + 1) := by
  have hM := h.nonneg
  let D := ball w (1 / 6)
  have hn' (z : ℂ) (hz : z ∈ D) := hn z (ball_subset_closedBall hz)
  have ha : DifferentiableOn ℂ (logDeriv f) D :=
    (h.entire.differentiableOn.deriv isOpen_ball).div h.entire.differentiableOn hn'
  obtain ⟨g, hw, hg⟩ := ha.isExactOn_ball.with_val_at w 0
  have hd : DifferentiableOn ℂ g D :=
    fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  have hre (z : ℂ) (hz : z ∈ D) : (g z).re ≤ M + 1 := by
    have hz' : z ∈ closedBall w (1 / 2) :=
      ball_subset_closedBall (ball_subset_ball (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2) hz)
    have hc (v : ℂ) (hv : v ∈ D) :
        HasDerivAt (fun a ↦ f a * exp (-g a)) 0 v := by
      have hnv := hn' v hv
      convert (h.entire v).hasDerivAt.mul ((hg v hv).neg.cexp) using 1
      rw [logDeriv_apply]
      field_simp
      ring
    have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w (1 / 6)).isPreconnected
      (fun v hv ↦ (hc v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hc v hv).deriv) hz (mem_ball_self (by norm_num))
    rw [hw, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv,
      div_eq_iff (exp_ne_zero _)] at he
    have hb := h.inside hz'
    rw [he, norm_mul, norm_exp, mul_comm] at hb
    exact (Real.exp_le_exp.mp (le_of_mul_le_mul_right hb (norm_pos_iff.mpr h.center))).trans
      (by linarith)
  have hsub : ∀ z ∈ closedBall s (1 / 24), dist z w ≤ 1 / 8 := by
    intro z hz
    linarith [dist_triangle z s w, mem_closedBall.mp hs, mem_closedBall.mp hz]
  have hdiff : DiffContOnCl ℂ g (ball s (1 / 24)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1 : ℝ) / 24 ≠ 0)]
    exact hd.mono fun z hz ↦ mem_ball.mpr (lt_of_le_of_lt (hsub z hz) (by norm_num))
  have hb : ∀ z ∈ sphere s (1 / 24), ‖g z‖ ≤ 6 * (M + 1) := by
    intro z hz
    have hzw := hsub z (sphere_subset_closedBall hz)
    rw [dist_eq] at hzw
    have hmap : MapsTo (fun t : ℂ ↦ w + t) (ball (0 : ℂ) (1 / 6)) D :=
      fun t ht ↦ by simpa [D, mem_ball, dist_eq] using ht
    have hp : z - w ∈ ball (0 : ℂ) (1 / 6) := by
      rw [mem_ball, dist_zero_right]; linarith
    have ht := borelCaratheodory_zero (by linarith : 0 < M + 1)
      (hd.comp ((differentiable_const w).add differentiable_id).differentiableOn hmap)
      (fun t htm ↦ hre _ (hmap htm)) (by norm_num) hp (by simp [hw])
    simp only [Function.comp_apply, Pi.add_apply, id_eq, add_sub_cancel] at ht
    refine ht.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hb
  have hsd : s ∈ D := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hs) (by norm_num))
  rw [(hg s hsd).deriv] at hc
  exact hc.trans_eq (by ring)

private lemma bound_aux (p : ℂ → ℝ) (pa : ∀ x y, p (x + y) ≤ p x + p y)
    (pn : ∀ x, p x ≤ ‖x‖) {B : ℝ} (hB : 0 ≤ B)
    (hs : s ∈ closedBall w (1 / 12)) (n : ℕ) (hM : 2 * M < n)
    (h : DiskBound f w M) (hne : f s ≠ 0)
    (hz : ∀ ρ ∈ closedBall w (1 / 6), f ρ = 0 → p (s - ρ)⁻¹ ≤ B) :
    p (logDeriv f s) ≤ 144 * (M + 1) + 2 * M * B := by
  induction n generalizing f M with
  | zero => simp only [Nat.cast_zero] at hM; linarith [h.nonneg]
  | succ n ih =>
    by_cases h₀ : ∀ ρ ∈ closedBall w (1 / 6), f ρ ≠ 0
    · exact (pn _).trans ((h.no_zeros hs h₀).trans
        (le_add_of_nonneg_right (mul_nonneg (by linarith [h.nonneg]) hB)))
    push Not at h₀
    obtain ⟨ρ, hr, he⟩ := h₀
    obtain ⟨hd, hd'⟩ := h.remove hr he
    rw [h.split_deriv hr he hne]
    have hi := ih (M := M - 1 / 2) (by push_cast at hM; linarith) hd
      (fun e ↦ hne (by rw [hd' s, e, mul_zero]))
      (fun z hzr e ↦ hz z hzr (by rw [hd' z, e, mul_zero]))
    exact (pa _ _).trans (by linarith [hz ρ hr he])

/-- Assume `DiskBound f w M` and $|s-w| ≤ 1/12$. If every zero in $|z-w| ≤ 1/6$ is at distance
at least $δ>0$ from $s$, then $|f′(s)/f(s)| ≤ 144(M+1)+2M/δ$. Apply `bound_aux` to the norm. -/
public theorem norm_logDeriv_le (h : DiskBound f w M) (hs : s ∈ closedBall w (1 / 12))
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ ρ ∈ closedBall w (1 / 6), f ρ = 0 → δ ≤ ‖s - ρ‖) :
    ‖logDeriv f s‖ ≤ 144 * (M + 1) + 2 * M / δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  have hne : f s ≠ 0 := by
    intro he
    have hb := hz s (closedBall_subset_closedBall (by norm_num) hs) he
    simp [hδ.not_ge] at hb
  rw [div_eq_mul_inv]
  refine bound_aux (‖·‖) norm_add_le (fun _ ↦ le_rfl) (by positivity) hs n hn h hne ?_
  intro ρ hr he
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hδ (hz ρ hr he)

/-- Use `Complex.inv_re` to bound the real part of the reciprocal when $\Re ρ < \Re s$. -/
private lemma pos_re {ρ : ℂ} (hr : ρ.re < s.re) : 0 ≤ ((s - ρ)⁻¹).re := by
  rw [inv_re, sub_re]
  exact div_nonneg (sub_nonneg.mpr hr.le) (normSq_nonneg _)

/-- Assume `DiskBound f w M` and $|s-w| ≤ 1/12$. If every zero in $|z-w| ≤ 1/6$ has real part
less than $\Re s$, then $-\Re(f′(s)/f(s)) ≤ 144(M+1)$. Apply `bound_aux` to the negative real
part. -/
public theorem neg_re_logDeriv_le (h : DiskBound f w M) (hs : s ∈ closedBall w (1 / 12))
    (hz : ∀ ρ ∈ closedBall w (1 / 6), f ρ = 0 → ρ.re < s.re) :
    -(logDeriv f s).re ≤ 144 * (M + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  have hne : f s ≠ 0 := fun he ↦ lt_irrefl _
    (hz s (closedBall_subset_closedBall (by norm_num) hs) he)
  simpa using bound_aux (fun z ↦ -z.re) (fun x y ↦ by simp)
    (fun z ↦ (neg_le_abs _).trans (abs_re_le_norm z)) (B := 0) le_rfl hs n hn h hne
    (fun ρ hr he ↦ neg_nonpos.mpr (pos_re (hz ρ hr he)))

/-- Assume `DiskBound f w M`, $|s-w| ≤ 1/12$, and $\Re z < \Re s$ for all zeros in $|z-w| ≤
1/6$. For any such zero $ρ$, `neg_re_logDeriv_le` after removal of $ρ$ gives $-\Re(f′(s)/f(s))
≤ 144(M+1)-\Re(1/(s-ρ))$. -/
public theorem neg_re_logDeriv_le_of_zero (h : DiskBound f w M)
    (hs : s ∈ closedBall w (1 / 12))
    (hz : ∀ ρ ∈ closedBall w (1 / 6), f ρ = 0 → ρ.re < s.re)
    (hr : ρ ∈ closedBall w (1 / 6)) (he : f ρ = 0) :
    -(logDeriv f s).re ≤ 144 * (M + 1) - ((s - ρ)⁻¹).re := by
  have hne : f s ≠ 0 := fun e ↦ lt_irrefl _
    (hz s (closedBall_subset_closedBall (by norm_num) hs) e)
  obtain ⟨hd, hd'⟩ := h.remove hr he
  rw [h.split_deriv hr he hne, add_re]
  linarith [hd.neg_re_logDeriv_le hs (fun z hr' e ↦ hz z hr' (by rw [hd' z, e, mul_zero]))]

/-- Assume `DiskBound f w M`, $|s-w| ≤ 1/12$, and $\Re z < \Re s$ for all zeros in $|z-w| ≤
1/6$. For two distinct such zeros $ρ,τ$, applying `neg_re_logDeriv_le_of_zero` after removing
$ρ$ gives $-\Re(f′(s)/f(s)) ≤ 144(M+1)-\Re(1/(s-ρ))-\Re(1/(s-τ))$. -/
public theorem neg_re_logDeriv_le_of_two_zeros (h : DiskBound f w M)
    (hs : s ∈ closedBall w (1 / 12))
    (hz : ∀ ρ ∈ closedBall w (1 / 6), f ρ = 0 → ρ.re < s.re)
    (hr : ρ ∈ closedBall w (1 / 6)) (he : f ρ = 0) {τ : ℂ}
    (ht : τ ∈ closedBall w (1 / 6)) (he' : f τ = 0) (htr : τ ≠ ρ) :
    -(logDeriv f s).re ≤ 144 * (M + 1) - ((s - ρ)⁻¹).re - ((s - τ)⁻¹).re := by
  have hne : f s ≠ 0 := fun e ↦ lt_irrefl _
    (hz s (closedBall_subset_closedBall (by norm_num) hs) e)
  obtain ⟨hd, hd'⟩ := h.remove hr he
  have ht' : dslope f ρ τ = 0 := by rw [dslope_of_ne _ htr, slope_def_field, he', he]; simp
  rw [h.split_deriv hr he hne, add_re]
  linarith [hd.neg_re_logDeriv_le_of_zero hs
    (fun z hr' e ↦ hz z hr' (by rw [hd' z, e, mul_zero])) ht ht']

end DiskBound
end Complex
