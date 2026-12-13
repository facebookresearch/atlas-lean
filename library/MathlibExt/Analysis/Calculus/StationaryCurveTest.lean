/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Testing pointwise Lipschitz bounds with stationary curves

A bound on the increments from a *fixed* point can be detected with one-dimensional $C^1$
curves. It suffices to ask whether the composite is differentiable at zero for every such
curve that stays at the base point for negative times. No continuity of the map away from the
base point is required. The converse builds a single curve through a sequence of bad points.
-/

public section

open Set Filter Metric Asymptotics
open scoped Topology

namespace StationaryCurveTest

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem left_rest {g : ℝ → F} {q : F} (h : ∀ s ≤ 0, g s = q)
    (hd : DifferentiableAt ℝ g 0) : HasDerivAt g 0 0 := by
  have hleft : HasDerivWithinAt g 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) q).hasDerivWithinAt.congr h (h 0 le_rfl)
  have he := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  simpa only [he] using hd.hasDerivAt

/-- **Interpolating a sparse sequence with a curve initially at rest.**
Let $p$ and $z_0,z_1,\ldots$ lie in a real Banach space, and let $t_n>0$ satisfy
$t_{n+1}\le t_n/4$. If $\sum_n\|z_n-p\|/t_n$ converges, there is a $C^1$ curve on the real
line that equals $p$ at every nonpositive time, has velocity zero at zero, and takes the
value $z_n$ at each $t_n$.

Source: proved here. -/
theorem interpolate [_complete : CompleteSpace E] (p : E) (z : ℕ → E) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) (hgap : ∀ n, t (n + 1) ≤ t n / 4)
    (hs : Summable fun n => ‖z n - p‖ / t n) : ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧
      (∀ s ≤ 0, γ s = p) ∧ HasDerivAt γ 0 0 ∧ ∀ n, γ (t n) = z n := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hsmall {s : ℝ} (h : s ≤ 1 / 2) : b s = 0 := by
    apply b.zero_of_le_dist; change 1 / 2 ≤ dist s 1
    rw [Real.dist_eq]; linarith [neg_le_abs (s - 1)]
  have hlarge {s : ℝ} (h : 2 ≤ s) : b s = 0 := by
    apply b.zero_of_le_dist; change 1 / 2 ≤ dist s 1
    rw [Real.dist_eq]; linarith [le_abs_self (s - 1)]
  have hc := hb.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous hc
  let g (n : ℕ) (s : ℝ) := b (s / t n) • (z n - p)
  let D (n : ℕ) (s : ℝ) := (deriv (b : ℝ → ℝ) (s / t n) * (1 / t n)) • (z n - p)
  have hg (n : ℕ) (s : ℝ) : HasDerivAt (g n) (D n s) s := by
    have h := (hb.differentiable one_ne_zero _).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const (t n))
    exact h.smul_const (z n - p)
  have hD (n : ℕ) (s : ℝ) : ‖D n s‖ ≤ M * (‖z n - p‖ / t n) := by
    dsimp only [D]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (ht n))]
    calc
      _ ≤ (M * (1 / t n)) * ‖z n - p‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM _) (one_div_nonneg.mpr (ht n).le)) (norm_nonneg _)
      _ = _ := by ring
  have hneg (n : ℕ) {s : ℝ} (hs : s ≤ 0) : g n s = 0 := by
    have h : s / t n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs (ht n).le
    simp only [g, hsmall (h.trans (by norm_num)), zero_smul]
  have hsum (s : ℝ) := hasDerivAt_tsum (hs.mul_left M) hg hD (y₀ := 0)
    (by simpa only [hneg _ le_rfl] using (summable_zero : Summable (fun _ : ℕ => (0 : E)))) s
  let γ (s : ℝ) := p + ∑' n, g n s
  have hγ (s : ℝ) : HasDerivAt γ (∑' n, D n s) s := (hsum s).const_add p
  have smooth : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr ⟨fun s => (hγ s).differentiableAt, by
    have he : deriv γ = fun s => ∑' n, D n s := funext fun s => (hγ s).deriv
    rw [he]; apply continuous_tsum _ (hs.mul_left M) hD
    intro n; dsimp only [D]; fun_prop⟩
  have rest (s : ℝ) (hs : s ≤ 0) : γ s = p := by simp [γ, hneg _ hs]
  refine ⟨γ, smooth, rest, left_rest rest (hγ 0).differentiableAt, ?_⟩
  have anti := strictAnti_nat_of_succ_lt (f := t) fun n =>
    lt_of_le_of_lt (hgap n) (by linarith [ht n])
  intro n; dsimp only [γ]; rw [tsum_eq_single n]
  · simp [g, (ht n).ne', b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), add_comm p]
  · intro k hk; dsimp only [g]; rcases lt_or_gt_of_ne hk with hk | hk
    · rw [hsmall ?_, zero_smul]; apply (div_le_iff₀ (ht k)).mpr
      linarith [anti.antitone (Nat.succ_le_of_lt hk), hgap k, ht k]
    · rw [hlarge ?_, zero_smul]; apply (le_div_iff₀ (ht k)).mpr
      linarith [anti.antitone (Nat.succ_le_of_lt hk), hgap n, ht k]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem samples {f : E → F} {p : E} (hbad : ¬ ∃ C > (0 : ℝ),
    ∀ᶠ x in 𝓝 p, ‖f x - f p‖ ≤ C * ‖x - p‖) :
    ∃ (t : ℕ → ℝ) (z : ℕ → E), (∀ n, 0 < t n) ∧ (∀ n, t (n+1) ≤ t n / 4) ∧
      (Summable fun n => ‖z n - p‖ / t n) ∧ ∀ n, t n < ‖f (z n) - f p‖ := by
  have pick (n : ℕ) (r : Ioi (0 : ℝ)) : ∃ (u : Ioi (0 : ℝ)) (x : E),
      u.val < r.val ∧ ‖x - p‖ / u.val ≤ (1 / 2 : ℝ)^n ∧ u.val < ‖f x - f p‖ := by
    have h : ∃ x, dist x p < r.val / (2 : ℝ)^n ∧ (2 : ℝ)^n * ‖x - p‖ < ‖f x - f p‖ := by
      by_contra! h
      exact hbad ⟨2 ^ n, by positivity, Metric.eventually_nhds_iff.mpr
        ⟨r.val / (2 : ℝ) ^ n, div_pos r.property (by positivity), fun {_} hx => h _ hx⟩⟩
    obtain ⟨x, hx, hf⟩ := h; have hxp : x ≠ p := by rintro rfl; simp at hf
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    refine ⟨⟨2 ^ n * ‖x - p‖, mul_pos (pow_pos (by norm_num) _) hn⟩, x, ?_, ?_, hf⟩
    · rw [dist_eq_norm] at hx; simpa [mul_comm] using (lt_div_iff₀ (by positivity)).mp hx
    · apply le_of_eq; simp only [one_div, inv_pow]; field_simp
  choose u w H using pick
  let r : ℕ → Ioi (0 : ℝ) := Nat.rec ⟨1, zero_lt_one⟩
    (fun n r => ⟨(u n r).val / 4, div_pos (u n r).property (by norm_num)⟩)
  let t (n : ℕ) := (u n (r n)).val
  let z (n : ℕ) := w n (r n)
  exact ⟨t, z, fun n => (u n (r n)).property, fun n => (H (n+1) (r (n+1))).1.le,
    Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _) (u n (r n)).property.le)
      (fun n => (H n (r n)).2.1) summable_geometric_two, fun n => (H n (r n)).2.2⟩

/-- **Pointwise Lipschitz bounds tested by curves at rest.**
Let $f:E\to F$ map a real Banach space to a real normed space, and fix $p\in E$. Some $C>0$
bounds $\|f(x)-f(p)\|$ by $C\|x-p\|$ near $p$ if and only if $f\circ\gamma$ is differentiable
at zero for every $C^1$ curve $\gamma:\mathbb R\to E$ that equals $p$ at all nonpositive
times. The bound compares $x$ only to $p$, not arbitrary nearby pairs.

Source: proved here. -/
theorem bound_iff [_complete : CompleteSpace E] (f : E → F) (p : E) :
    (∃ C > (0 : ℝ), ∀ᶠ x in 𝓝 p, ‖f x - f p‖ ≤ C * ‖x - p‖) ↔
      ∀ γ : ℝ → E, ContDiff ℝ 1 γ → (∀ s ≤ 0, γ s = p) → DifferentiableAt ℝ (f ∘ γ) 0 := by
  constructor
  · rintro ⟨C, -, hC⟩ γ hγ hleft; have h0 := hleft 0 le_rfl
    have hd := left_rest hleft (hγ.differentiable one_ne_zero 0)
    have hs : (fun t => γ t - p) =o[𝓝 0] fun t : ℝ => t := by simpa [h0] using hd.isLittleO
    have hb := IsBigO.of_bound C hC
    have ht : Tendsto γ (𝓝 0) (𝓝 p) := h0 ▸ hd.continuousAt
    apply HasDerivAt.differentiableAt (f' := 0); rw [hasDerivAt_iff_isLittleO]
    simpa [Function.comp_def, h0] using (hb.comp_tendsto ht).trans_isLittleO hs
  · intro H; by_contra hn
    obtain ⟨t, z, ht, hgap, hs, hbad⟩ := samples hn
    obtain ⟨γ, hγ, hleft, -, hz⟩ := interpolate p z t ht hgap hs
    have hd := left_rest (g := f ∘ γ) (q := f p) (fun s h => congrArg f (hleft s h)) (H γ hγ hleft)
    have hlim : Tendsto t atTop (𝓝 0) := by
      apply squeeze_zero (fun n => (ht n).le) (g := fun n => (1 / 4 : ℝ)^n * t 0)
      · intro n; apply le_geom (by norm_num); intro k _; linarith [hgap k]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).mul_const (t 0)
    obtain ⟨n, hh⟩ := (hlim.eventually (hd.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))).exists
    simp only [Function.comp_apply, hleft 0 le_rfl, hz, smul_zero, sub_zero,
      Real.norm_of_nonneg (ht n).le] at hh
    linarith [hbad n, ht n]

end StationaryCurveTest
