/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.WeylSequence

/-!
# Weyl functions of quasi-periodic discrete Schrödinger operators

For a continuous `1`-periodic potential `v`, a frequency `α` and an energy `z` in the upper
half-plane, `weylM v α x z` is the Weyl function of the half-line operator with potential
`n ↦ v (x + n α)`. It satisfies `m x * (z - v (x + α) + m (x + α)) = -1`, is jointly continuous
in `(α, x, z)` and holomorphic in `z`.
-/

@[expose] public section

open Filter Topology Complex

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The coefficients `z - v (x + (j + 1) α)`, `j ≥ 0`, of the continued fraction of the Weyl
function. -/
noncomputable def weylCoeff (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) (j : ℕ) : ℂ :=
  z - v (x + (j + 1) * α)

/-- The Weyl function at the energy `z` of the right half-line operator with potential
`n ↦ v (x + n α)`, defined as the infinite continued fraction with coefficients
`z - v (x + (j + 1) α)`. -/
noncomputable def weylM (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) : ℂ := cfracLim (weylCoeff v α x z)

private theorem weylCoeff_succ (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) :
    (fun j ↦ weylCoeff v α x z (j + 1)) = weylCoeff v α (x + α) z := by
  funext j
  simp only [weylCoeff]
  congr 3
  push_cast
  ring

/-- The coefficients `weylCoeff v α x z j` have the imaginary part `Im z`. -/
theorem weylCoeff_im (v : ℝ → ℝ) (α x : ℝ) (z : ℂ) (j : ℕ) : (weylCoeff v α x z j).im = z.im := by
  simp [weylCoeff]

/-- If `v` is bounded by `B`, then the coefficients `weylCoeff v α x z j` have modulus at most
`‖z‖ + B`. -/
theorem norm_weylCoeff_le {v : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |v x| ≤ B) (α x : ℝ) (z : ℂ) (j : ℕ) :
    ‖weylCoeff v α x z j‖ ≤ ‖z‖ + B := by
  refine (norm_sub_le _ _).trans ?_
  gcongr
  rw [Complex.norm_real]
  exact hB _

section

variable {v : ℝ → ℝ} {B : ℝ}

/-- If `v` is bounded and `Im z > 0`, then the Weyl function has positive imaginary part. -/
theorem weylM_im_pos (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (weylM v α x z).im := by
  have hε : 0 < min z.im 1 := lt_min hz one_pos
  have hB0 : 0 ≤ ‖z‖ + B := add_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB 0))
  refine (imLower_pos hε hB0).trans_le (imLower_le_im_cfracLim hε (min_le_right _ _) ?_ ?_)
  · intro j; rw [weylCoeff_im]; exact min_le_left _ _
  · exact norm_weylCoeff_le hB α x z

/-- Let `v` be bounded by `B` and let `0 < ε ≤ 1`. If `Im z ≥ ε` and `‖z‖ ≤ R`, then the Weyl
function at `z` has imaginary part at least `imLower ε (R + B)`. -/
theorem imLower_le_im_weylM (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hz : ε ≤ z.im) (hR : ‖z‖ ≤ R) : imLower ε (R + B) ≤ (weylM v α x z).im := by
  refine imLower_le_im_cfracLim hε hε1 ?_ ?_
  · intro j; rw [weylCoeff_im]; exact hz
  · intro j; exact (norm_weylCoeff_le hB α x z j).trans (by gcongr)

/-- **Riccati recursion of the Weyl function.** If `v` is bounded and `Im z > 0`, then
`weylM v α x z * (z - v (x + α) + weylM v α (x + α) z) = -1`. -/
theorem weylM_mul_eq (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylM v α x z * (z - v (x + α) + weylM v α (x + α) z) = -1 := by
  have hε : 0 < min z.im 1 := lt_min hz one_pos
  have h := cfracLim_mul_eq (w := weylCoeff v α x z) hε (min_le_right _ _)
    (fun j ↦ by rw [weylCoeff_im]; exact min_le_left _ _) (norm_weylCoeff_le hB α x z)
  rw [weylCoeff_succ] at h
  simpa [weylM, weylCoeff] using h

/-- If `v` is bounded and `Im z > 0`, then the Weyl function does not vanish at `z`. -/
theorem weylM_ne_zero (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylM v α x z ≠ 0 := by
  intro h
  have := weylM_im_pos hB α x hz
  rw [h] at this
  simp at this

/-- If `v` is bounded and `Im z > 0`, then the Weyl function at `z` has modulus at most
`1 / Im z`. -/
theorem norm_weylM_le (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖weylM v α x z‖ ≤ 1 / z.im := by
  refine norm_le_of_mul_eq hz (weylM_mul_eq hB α x hz) (by simp) ?_
  exact (weylM_im_pos hB α (x + α) hz).le

/-- If `v` is `1`-periodic, then the Weyl function takes the same value at the phases `x + 1` and
`x`. -/
theorem weylM_add_one (hp : Function.Periodic v 1) (α x : ℝ) (z : ℂ) :
    weylM v α (x + 1) z = weylM v α x z := by
  unfold weylM
  congr 1
  funext j
  simp only [weylCoeff]
  rw [show x + 1 + ((j : ℝ) + 1) * α = x + (j + 1) * α + 1 by ring, hp]

/-- If `v` is even, then the Weyl function for the frequency `-α` at the phase `-x` is the one for
the frequency `α` at the phase `x`. -/
theorem weylM_neg_neg (he : ∀ x, v (-x) = v x) (α x : ℝ) (z : ℂ) :
    weylM v (-α) (-x) z = weylM v α x z := by
  unfold weylM
  congr 1
  funext j
  simp only [weylCoeff]
  rw [show -x + ((j : ℝ) + 1) * -α = -(x + (j + 1) * α) by ring, he]

private theorem continuousOn_cfrac_weylCoeff (hv : Continuous v) (N : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℂ ↦ cfrac (weylCoeff v p.1 p.2.1 p.2.2) N)
      {p | 0 < p.2.2.im} := by
  induction N with
  | zero => exact continuousOn_const
  | succ N ih =>
    have h1 : (fun p : ℝ × ℝ × ℂ ↦ cfrac (weylCoeff v p.1 p.2.1 p.2.2) (N + 1)) =
        fun p ↦ -1 / (p.2.2 - v (p.2.1 + p.1) +
          cfrac (weylCoeff v p.1 (p.2.1 + p.1) p.2.2) N) := by
      funext p
      rw [cfrac, weylCoeff_succ]
      simp [weylCoeff]
    rw [h1]
    have h2 : ContinuousOn (fun p : ℝ × ℝ × ℂ ↦
        cfrac (weylCoeff v p.1 (p.2.1 + p.1) p.2.2) N) {p | 0 < p.2.2.im} :=
      ih.comp (f := fun p : ℝ × ℝ × ℂ ↦ (p.1, p.2.1 + p.1, p.2.2)) (by fun_prop)
        (fun p hp ↦ hp)
    have h6 : Continuous (fun p : ℝ × ℝ × ℂ ↦ p.2.2 - (v (p.2.1 + p.1) : ℂ)) := by fun_prop
    refine continuousOn_const.div (h6.continuousOn.add h2) ?_
    intro p hp h0
    have h3 : 0 < (cfrac (weylCoeff v p.1 (p.2.1 + p.1) p.2.2) N).im :=
      cfrac_im_pos N fun j ↦ by rw [weylCoeff_im]; exact hp
    have h4 := congrArg Complex.im h0
    simp at h4
    have h5 : 0 < p.2.2.im := hp
    linarith

private theorem differentiableOn_cfrac_weylCoeff (N : ℕ) : ∀ α x : ℝ,
    DifferentiableOn ℂ (fun z ↦ cfrac (weylCoeff v α x z) N) {z | 0 < z.im} := by
  induction N with
  | zero => intro α x; exact differentiableOn_const _
  | succ N ih =>
    intro α x
    have h1 : (fun z : ℂ ↦ cfrac (weylCoeff v α x z) (N + 1)) =
        fun z ↦ -1 / (z - v (x + α) + cfrac (weylCoeff v α (x + α) z) N) := by
      funext z
      rw [cfrac, weylCoeff_succ]
      simp [weylCoeff]
    rw [h1]
    have h6 : Differentiable ℂ (fun z : ℂ ↦ z - (v (x + α) : ℂ)) := by fun_prop
    refine (differentiableOn_const _).div (h6.differentiableOn.add (ih α (x + α))) ?_
    intro z hz h0
    have h3 : 0 < (cfrac (weylCoeff v α (x + α) z) N).im :=
      cfrac_im_pos N fun j ↦ by rw [weylCoeff_im]; exact hz
    have h4 := congrArg Complex.im h0
    simp at h4
    have h5 : 0 < z.im := hz
    linarith

/- The finite continued fractions converge to the Weyl function locally uniformly in all
variables. -/
private theorem tendstoLocallyUniformlyOn_cfrac_weylCoeff (hB : ∀ x, |v x| ≤ B) :
    TendstoLocallyUniformlyOn (fun N (p : ℝ × ℝ × ℂ) ↦ cfrac (weylCoeff v p.1 p.2.1 p.2.2) N)
      (fun p ↦ weylM v p.1 p.2.1 p.2.2) atTop {p | 0 < p.2.2.im} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη p hp
  have hp' : 0 < p.2.2.im := hp
  set ε := min (p.2.2.im / 2) 1 with hεdef
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have ho : IsOpen {q : ℝ × ℝ × ℂ | ε < q.2.2.im ∧ ‖q.2.2‖ < ‖p.2.2‖ + 1} :=
    (isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_snd.comp continuous_snd))).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const)
  have hεlt : ε < p.2.2.im := by
    calc ε ≤ p.2.2.im / 2 := min_le_left _ _
      _ < p.2.2.im := by linarith
  refine ⟨{q | ε < q.2.2.im ∧ ‖q.2.2‖ < ‖p.2.2‖ + 1},
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hεlt, by linarith⟩), ?_⟩
  · have h1 := (tendsto_geometric_bound hε (1 / (ε * imLower ε (‖p.2.2‖ + 1 + B)))).eventually
      (gt_mem_nhds hη)
    filter_upwards [h1] with N hN q hq
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_cfracLim_sub_cfrac_le hε (min_le_right _ _) ?_ ?_ N) hN
    · intro j; rw [weylCoeff_im]; exact hq.1.le
    · intro j
      exact (norm_weylCoeff_le hB _ _ _ j).trans (by gcongr; exact hq.2.le)

/-- If `v` is continuous and bounded, then the Weyl function is jointly continuous in the frequency
and the phase in `ℝ` and the energy in the upper half-plane. -/
theorem continuousOn_weylM (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) :
    ContinuousOn (fun p : ℝ × ℝ × ℂ ↦ weylM v p.1 p.2.1 p.2.2) {p | 0 < p.2.2.im} :=
  (tendstoLocallyUniformlyOn_cfrac_weylCoeff hB).continuousOn
    (Eventually.of_forall fun N ↦ continuousOn_cfrac_weylCoeff hv N).frequently

/-- If `v` is bounded, then the Weyl function is holomorphic in the energy in the upper
half-plane. -/
theorem differentiableOn_weylM (hB : ∀ x, |v x| ≤ B) (α x : ℝ) :
    DifferentiableOn ℂ (weylM v α x) {z | 0 < z.im} := by
  have h1 : TendstoLocallyUniformlyOn (fun N (z : ℂ) ↦ cfrac (weylCoeff v α x z) N)
      (weylM v α x) atTop {z | 0 < z.im} :=
    (tendstoLocallyUniformlyOn_cfrac_weylCoeff hB).comp (fun z : ℂ ↦ (α, x, z))
      (fun z hz ↦ hz) (by fun_prop)
  exact h1.differentiableOn (Eventually.of_forall fun N ↦ differentiableOn_cfrac_weylCoeff N α x)
    (isOpen_lt continuous_const Complex.continuous_im)

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
