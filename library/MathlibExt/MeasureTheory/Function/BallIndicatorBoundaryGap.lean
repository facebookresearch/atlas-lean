/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundary gap for centered maximal averages of a ball indicator

For any `n : ℕ` and `R : ℝ`, `centeredMaximalBallIndicator n R x` is defined on `ℝⁿ` as
`sup_{r > 0} |B(x, r) ∩ B(0, R)| / |B(x, r)|`, the centered Hardy-Littlewood maximal function of
the open-ball indicator `1_{B(0, R)}` (when `R ≤ 0`, `B(0, R)` is empty and every average is `0`).
Positive dimension `n ≥ 1` and positive radius `R > 0` are the setting of the theorem
`ballIndicator_boundaryGap`.

## Main results

* `WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted.centeredMaximalBallIndicator`:
  the centered Hardy-Littlewood maximal function `Mf` of `1_{B(0, R)}` on `ℝⁿ`. Made public
  (rather than `private` as in the former `WantedExt` stub) so the public theorem signature
  below can reference it under Lean's module system.
* `WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted.ballIndicator_boundaryGap`:
  shows that `Mf(x) = 1` on `B(0, R)`, every average at `x ∈ sphere 0 R` is at most
  `1 - 2^(-n)`, hence `Mf(x) ≤ 1 - 2^(-n)` on the sphere, and `Mf` is discontinuous at every
  point of the sphere. The binder `_hn : 1 ≤ n` records the source's setting and is not used
  by the specification or proof (for `n = 0` and `R > 0`, the sphere is empty).

## References

* [J. Kinnunen, *Real Analysis* (§2.1, Example 2.6, p. 36; proof of the uniform boundary gap,
  p. 37)][kinnunen2026real] (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

namespace WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted

/-- **Centered maximal function of a ball indicator.** For any $n \in \mathbb{N}$ and
$R \in \mathbb{R}$, the centered Hardy-Littlewood maximal function of the indicator
$f = \mathbf{1}_{B(0, R)}$ of the open ball of radius $R$ about the origin in Euclidean
$\mathbb{R}^n$ is
$$Mf(x) = \sup_{r > 0} \frac{|B(x, r) \cap B(0, R)|}{|B(x, r)|},$$
where $B(x, r)$ is the open ball and $|A|$ is real Lebesgue volume. When $R \le 0$, the ball
$B(0, R)$ is empty, so every average and hence the supremum is $0$. Positive dimension ($n \ge 1$)
and positive radius ($R > 0$) are the setting of `ballIndicator_boundaryGap`. -/
noncomputable def centeredMaximalBallIndicator (n : ℕ) (R : ℝ) (x : Rn n) : ℝ :=
  sSup {a : ℝ | ∃ r : ℝ, 0 < r ∧
    volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
      volume.real (Metric.ball x r) = a}

-- Helper: positive real Lebesgue volume of any open ball of positive radius in `Rn n`.
private lemma ball_volumeReal_pos {n : ℕ} (x : Rn n) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

-- Helper: every centered ball-indicator average is at most `1`.
private lemma avg_le_one {n : ℕ} (R : ℝ) (x : Rn n) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
      volume.real (Metric.ball x r) ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne)
    (ball_volumeReal_pos x hr).le

-- Helper: the set of centered averages is nonempty.
private lemma avgSet_nonempty {n : ℕ} (R : ℝ) (x : Rn n) :
    {a : ℝ | ∃ r : ℝ, 0 < r ∧
      volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
        volume.real (Metric.ball x r) = a}.Nonempty :=
  ⟨_, 1, one_pos, rfl⟩

-- Helper: the set of centered averages is bounded above by `1`.
private lemma avgSet_bddAbove {n : ℕ} (R : ℝ) (x : Rn n) :
    BddAbove {a : ℝ | ∃ r : ℝ, 0 < r ∧
      volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
        volume.real (Metric.ball x r) = a} :=
  ⟨1, fun _ ⟨_, hr, ha⟩ => ha ▸ avg_le_one R x hr⟩

/-- **Boundary gap for centered maximal averages of a ball indicator.** Let $n \ge 1$, $R > 0$,
and $f = \mathbf{1}_{B(0, R)}$ on Euclidean $\mathbb{R}^n$, with $B(x, r)$ the open ball and
$|A|$ Lebesgue volume. Its centered Hardy-Littlewood maximal function
$Mf(x) = \sup_{r > 0} |B(x, r) \cap B(0, R)| / |B(x, r)|$ equals $1$ at every
$x \in B(0, R)$. At every $x$ on the sphere of radius $R$ about the origin, every radius
$r > 0$ satisfies $|B(x, r) \cap B(0, R)| / |B(x, r)| \le 1 - 2^{-n}$, hence
$Mf(x) \le 1 - 2^{-n}$ on the sphere, and $Mf$ is discontinuous at each boundary point. The
binder `_hn` ($n \ge 1$) records the source's setting and is not used by the specification or
proof (for $n = 0$ and $R > 0$ the sphere is empty).

Source: [J. Kinnunen, *Real Analysis* (§2.1, Example 2.6, p. 36; proof of the uniform boundary
gap, p. 37)][kinnunen2026real] (not read; unverified). -/
theorem ballIndicator_boundaryGap {n : ℕ} (_hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∀ x ∈ Metric.ball (0 : Rn n) R, centeredMaximalBallIndicator n R x = 1) ∧
    (∀ x ∈ Metric.sphere (0 : Rn n) R, ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
        volume.real (Metric.ball x r) ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) ∧
    (∀ x ∈ Metric.sphere (0 : Rn n) R,
      centeredMaximalBallIndicator n R x ≤ 1 - (2 : ℝ) ^ (-(n : ℤ))) ∧
    ∀ x ∈ Metric.sphere (0 : Rn n) R, ¬ ContinuousAt (centeredMaximalBallIndicator n R) x := by
  have hint : ∀ x ∈ Metric.ball (0 : Rn n) R, centeredMaximalBallIndicator n R x = 1 := by
    intro x hx
    have hnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    refine le_antisymm ?_ ?_
    · exact csSup_le (avgSet_nonempty R x) fun _ ⟨_, hr, ha⟩ => ha ▸ avg_le_one R x hr
    · have hr : 0 < R - ‖x‖ := sub_pos.mpr hnorm
      have hsub : Metric.ball x (R - ‖x‖) ⊆ Metric.ball (0 : Rn n) R := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right]
        have hzx : ‖z - x‖ < R - ‖x‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ < (R - ‖x‖) + ‖x‖ := by linarith
          _ = R := by ring
      have hmem : (1 : ℝ) ∈ {a : ℝ | ∃ r : ℝ, 0 < r ∧
          volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
            volume.real (Metric.ball x r) = a} := by
        refine ⟨R - ‖x‖, hr, ?_⟩
        rw [Set.inter_eq_left.mpr hsub, div_self (ball_volumeReal_pos x hr).ne']
      exact le_csSup (avgSet_bddAbove R x) hmem
  have havg : ∀ x ∈ Metric.sphere (0 : Rn n) R, ∀ r : ℝ, 0 < r →
      volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) /
        volume.real (Metric.ball x r) ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
    intro x hx r hr
    have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    let y : Rn n := (1 + r / (2 * R)) • x
    have hcoef_pos : 0 < 1 + r / (2 * R) := by positivity
    have hny : ‖y‖ = R + r / 2 := by
      simp only [y, norm_smul, Real.norm_of_nonneg hcoef_pos.le, hnx]
      field_simp
    have hnyx : ‖y - x‖ = r / 2 := by
      have : y - x = (r / (2 * R)) • x := by
        simp only [y, add_smul, one_smul, add_sub_cancel_left]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), hnx]
      field_simp
    have hsub : Metric.ball y (r / 2) ⊆ Metric.ball x r := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm]
      have hzy : ‖z - y‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := by linarith
        _ = r := by ring
    have hdisj : Disjoint (Metric.ball x r ∩ Metric.ball (0 : Rn n) R)
        (Metric.ball y (r / 2)) := by
      refine Set.disjoint_left.mpr fun z hzi hzy => ?_
      have hzn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzi.2
      have hyz : ‖y - z‖ < r / 2 := by
        rw [norm_sub_rev]
        simpa [Metric.mem_ball, dist_eq_norm] using hzy
      have : R + r / 2 < R + r / 2 := by
        calc R + r / 2 = ‖y‖ := hny.symm
          _ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ < r / 2 + R := by linarith
          _ = R + r / 2 := by ring
      exact lt_irrefl _ this
    have hunion_sub : (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) ∪
        Metric.ball y (r / 2) ⊆ Metric.ball x r :=
      Set.union_subset Set.inter_subset_left hsub
    have hfin1 : volume (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hsum : volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) +
        volume.real (Metric.ball y (r / 2)) ≤ volume.real (Metric.ball x r) := by
      rw [← measureReal_union hdisj measurableSet_ball hfin1 measure_ball_lt_top.ne]
      exact measureReal_mono hunion_sub measure_ball_lt_top.ne
    have hvol_half : volume.real (Metric.ball y (r / 2)) =
        (2 : ℝ) ^ (-(n : ℤ)) * volume.real (Metric.ball x r) := by
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnx
        linarith
      have : Nontrivial (Rn n) := ⟨⟨x, 0, hx_ne⟩⟩
      have h1 := volume.addHaar_ball y (half_pos hr).le
      have h2 := volume.addHaar_ball x hr.le
      have hdim : Module.finrank ℝ (Rn n) = n := finrank_euclideanSpace_fin
      rw [hdim] at h1 h2
      have hmul : (r / 2) ^ n = (2 : ℝ) ^ (-(n : ℤ)) * r ^ n := by
        rw [div_eq_inv_mul, mul_pow, zpow_neg, zpow_natCast, inv_pow]
      simp only [measureReal_def, h1, h2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le n),
        ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
      rw [hmul, mul_assoc]
    have hpos : 0 < volume.real (Metric.ball x r) := ball_volumeReal_pos x hr
    have hdiv : (volume.real (Metric.ball x r ∩ Metric.ball (0 : Rn n) R) +
        (2 : ℝ) ^ (-(n : ℤ)) * volume.real (Metric.ball x r)) /
        volume.real (Metric.ball x r) ≤ 1 := by
      rw [← hvol_half]
      exact (div_le_one hpos).mpr hsum
    rw [add_div, mul_div_cancel_right₀ _ hpos.ne'] at hdiv
    linarith
  have hsup : ∀ x ∈ Metric.sphere (0 : Rn n) R,
      centeredMaximalBallIndicator n R x ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) :=
    fun x hx => csSup_le (avgSet_nonempty R x) fun _ ⟨r, hr, ha⟩ => ha ▸ havg x hx r hr
  refine ⟨hint, havg, hsup, ?_⟩
  intro x hx hcont
  have hnx : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  let c : ℕ → ℝ := fun k => 1 - ((k : ℝ) + 2)⁻¹
  let u : ℕ → Rn n := fun k => c k • x
  have hu_mem : ∀ k, u k ∈ Metric.ball (0 : Rn n) R := by
    intro k
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hinv_pos : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (zero_lt_one.trans hk2)
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk2
    have hck_pos : 0 < c k := sub_pos.mpr hinv_lt
    have hck_lt : c k < 1 := by linarith
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hck_pos.le, hnx]
    exact mul_lt_of_lt_one_left hR hck_lt
  have hinv_tendsto : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hc_tendsto : Tendsto c atTop (𝓝 (1 : ℝ)) := by
    simpa [c] using tendsto_const_nhds.sub hinv_tendsto
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    simpa [u] using hc_tendsto.smul_const x
  have hval_tendsto : Tendsto (fun k => centeredMaximalBallIndicator n R (u k))
      atTop (𝓝 (centeredMaximalBallIndicator n R x)) :=
    hcont.tendsto.comp hu_tendsto
  have hconst_tendsto : Tendsto (fun k => centeredMaximalBallIndicator n R (u k))
      atTop (𝓝 (1 : ℝ)) := by
    have : (fun k => centeredMaximalBallIndicator n R (u k)) = fun _ => (1 : ℝ) :=
      funext fun k => hint (u k) (hu_mem k)
    rw [this]
    exact tendsto_const_nhds
  have heq : centeredMaximalBallIndicator n R x = 1 :=
    tendsto_nhds_unique hval_tendsto hconst_tendsto
  have hgap : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
  linarith [hsup x hx]

end WantedExt.MeasureTheory.BallIndicatorBoundaryGapWanted
