/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A staircase with jumps on a dense set

Each step takes its middle value at the jump itself. This leaves a gap on each side of that
value, so restricting to a closed interval does not hide a jump at either endpoint.
-/

public section

open Set Filter Topology

namespace Real

/-- **Weighted staircase with centered jumps.**
For a family of real thresholds $t_i$ and real weights $w_i$, define a function by summing
a contribution of $0$ below $t_i$, $w_i$ at $t_i$, and $2w_i$ above $t_i$ for each index $i$.
The sum is the unordered real sum; when the terms are not summable its value is zero by
convention.

Source: Constructing an increasing function on $[0,1]$ with discontinuities at all rational
points is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.11,
p. 154, https://www.jirka.org/ra/. Lebl's hint proposes a series indexed by an enumeration
of the rationals. The arbitrary index family, the choice of weights, and the midpoint value
at each threshold are supplied here. -/
@[expose] noncomputable def centeredJumpSum {ι : Type*} (t w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑' i, if x < t i then 0 else if t i < x then 2 * w i else w i

private noncomputable def step (t w x : ℝ) : ℝ :=
  if x < t then 0 else if t < x then 2 * w else w

private theorem step_bounds (t x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ step t w x ∧ step t w x ≤ 2 * w := by
  unfold step
  split_ifs <;> constructor <;> linarith

private theorem step_mono (t : ℝ) {w : ℝ} (hw : 0 ≤ w) : Monotone (step t w) := by
  intro x y h
  unfold step
  split_ifs <;> linarith

private theorem step_summable {ι : Type*} {t w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (x : ℝ) : Summable (fun i ↦ step (t i) (w i) x) :=
  Summable.of_nonneg_of_le (fun i ↦ (step_bounds _ _ (hw i)).1)
    (fun i ↦ (step_bounds _ _ (hw i)).2) (hs.mul_left 2)

private theorem jump_le_diff {ι : Type*} {t w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (i : ι) {x y : ℝ} (hxy : x < y) (hl : x ≤ t i) (hr : t i ≤ y) :
    w i ≤ centeredJumpSum t w y - centeredJumpSum t w x := by
  have hsy := step_summable (t := t) hw hs y
  have hsx := step_summable (t := t) hw hs x
  have h := (hsy.sub hsx).le_tsum i (fun j _ ↦ sub_nonneg.mpr (step_mono _ (hw j) hxy.le))
  rw [hsy.tsum_sub hsx] at h
  apply le_trans _ h
  unfold step
  split_ifs <;> linarith [hw i]

/-- **Continuity of a weighted staircase at accumulation points.**
Let $t_i$ be real thresholds with strictly positive summable weights $w_i$. If $x$ is an
accumulation point of $S\subseteq\mathbb R$, the centered staircase restricted to $S$ is
continuous at $x$ (relative to $S$) if and only if $x$ is not any of the thresholds. Here
continuity relative to $S$ means convergence to the value at $x$ along $S$, even if $x\notin S$.

Source: The rational discontinuities on the unit interval are posed as an exercise in Jiří
Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.11, p. 154, https://www.jirka.org/ra/.
The criterion for arbitrary thresholds and accumulation points is derived here. -/
theorem continuousWithinAt_centeredJumpSum_iff {ι : Type*} {t w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hs : Summable w) {x : ℝ} {S : Set ℝ} (hx : AccPt x (𝓟 S)) :
    ContinuousWithinAt (centeredJumpSum t w) S x ↔ x ∉ range t := by
  constructor
  · rintro hc ⟨i, rfl⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hc (w i) (hw i)
    obtain ⟨y, ⟨hy, hS⟩, hne⟩ := accPt_iff_nhds.mp hx _ (Metric.ball_mem_nhds _ hδ)
    have h := hd hS (Metric.mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [jump_le_diff (fun j ↦ (hw j).le) hs i hlt hlt.le le_rfl, h.1]
    · linarith [jump_le_diff (fun j ↦ (hw j).le) hs i hgt le_rfl hgt.le, h.2]
  · intro hn
    apply ContinuousAt.continuousWithinAt
    apply tendsto_tsum_of_dominated_convergence (f := fun y i ↦ step (t i) (w i) y) (hs.mul_left 2)
    · intro i
      rcases lt_or_gt_of_ne (show x ≠ t i from fun h ↦ hn ⟨i, h.symm⟩) with h | h
      · apply (tendsto_const_nhds (x := step (t i) (w i) x)).congr'
        filter_upwards [eventually_lt_nhds h] with y hy
        simp [step, h, hy]
      · apply (tendsto_const_nhds (x := step (t i) (w i) x)).congr'
        filter_upwards [eventually_gt_nhds h] with y hy
        simp [step, h, hy, h.not_gt, hy.not_gt]
    · exact Eventually.of_forall fun y i ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (step_bounds _ _ (hw i).le).1] using
          (step_bounds (t i) y (hw i).le).2

/-- **Strict increase and gaps in the range of a dense-jump staircase.**
If the thresholds are dense in $\mathbb R$ and their weights are strictly positive and
summable, then the centered staircase is strictly increasing. Its range contains no open
interval $(a,b)$ with $a<b$.

Source: The range assertion for a rational-jump example on $[0,1]$ is posed as an exercise in
Jiří Lebl, *Basic Analysis I*, v6.3, §3.6, Exercise 3.6.11, p. 154, https://www.jirka.org/ra/.
The dense-threshold statement on the whole real line is derived here. -/
theorem strictMono_centeredJumpSum_and_gaps {ι : Type*} {t w : ι → ℝ} (ht : DenseRange t)
    (hw : ∀ i, 0 < w i) (hs : Summable w) : StrictMono (centeredJumpSum t w) ∧
      ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ range (centeredJumpSum t w) := by
  let F := centeredJumpSum t w
  have hj := jump_le_diff (t := t) (fun i ↦ (hw i).le) hs
  have hm : StrictMono F := by
    intro x y hxy
    obtain ⟨_, ⟨i, rfl⟩, hl, hr⟩ := (show Dense (range t) from ht).exists_between hxy
    have := hj i hxy hl.le hr.le
    linarith [hw i]
  refine ⟨hm, ?_⟩
  intro a b hab hsub
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  obtain ⟨x, hx⟩ := hsub ⟨hau, hub⟩
  obtain ⟨y, hy⟩ := hsub ⟨hau.trans huv, hvb⟩
  change F x = u at hx
  change F y = v at hy
  have hxy : x < y := hm.lt_iff_lt.mp (by rwa [hx, hy])
  obtain ⟨_, ⟨i, rfl⟩, hl, hr⟩ := (show Dense (range t) from ht).exists_between hxy
  have hlo : a < F (t i) := (show a < F x from hx ▸ hau).trans (hm hl)
  have hhi : F (t i) + w i ≤ F y := by linarith [hj i hr le_rfl hr.le]
  have hmid : F (t i) + w i / 2 ∈ Ioo a b := by
    constructor <;> linarith [hw i, show F y < b from hy ▸ hvb]
  obtain ⟨z, hz⟩ := hsub hmid
  change F z = _ at hz
  rcases le_or_gt z (t i) with h | h
  · linarith [hm.monotone h, hw i]
  · linarith [show w i ≤ F z - F (t i) from hj i h le_rfl h.le, hw i]

private theorem accPt_unitInterval {x : ℝ} (hx : x ∈ Icc 0 1) : AccPt x (𝓟 (Icc 0 1)) := by
  apply accPt_iff_nhds.mpr
  intro U hU
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · have hcl : x ∈ closure (Ioo x 1) := by rw [closure_Ioo h.ne]; exact left_mem_Icc.mpr h.le
    obtain ⟨y, hyU, hxy, hy⟩ := mem_closure_iff_nhds.mp hcl U hU
    exact ⟨y, ⟨hyU, hx.1.trans hxy.le, hy.le⟩, hxy.ne'⟩
  · have hcl : (1 : ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num)]; norm_num
    obtain ⟨y, hyU, hy₀, hy₁⟩ := mem_closure_iff_nhds.mp hcl U hU
    exact ⟨y, ⟨hyU, hy₀.le, hy₁.le⟩, hy₁.ne⟩

/-- **An increasing function with rational discontinuities and gaps in its image.**
There exists a nondecreasing real function on $[0,1]$ that is discontinuous relative to $[0,1]$
at every rational point of the interval, including $0$ and $1$. Its image contains no open
interval $(a,b)$ with $a<b$.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.6,
Exercise 3.6.11, p. 154, https://www.jirka.org/ra/. Lebl suggests using a series after
enumerating the rationals. The geometric weights and the centered jumps of this witness are
choices made here. The gaps in the image follow the argument in the proof of Corollary 3.6.3
(p. 150), applied at a rational jump between two attained values. -/
theorem exists_monotoneOn_rational_jumps_and_gaps :
    ∃ F : ℝ → ℝ, MonotoneOn F (Icc 0 1) ∧
      (∀ q : ℚ, (q : ℝ) ∈ Icc 0 1 → ¬ ContinuousWithinAt F (Icc 0 1) (q : ℝ)) ∧
      ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ F '' Icc 0 1 := by
  let w (q : ℚ) : ℝ := (1 / 2 : ℝ) ^ Encodable.encode q
  have hw (q : ℚ) : 0 < w q := by dsimp [w]; positivity
  have hs : Summable w := summable_geometric_two_encode
  obtain ⟨hm, hgap⟩ := strictMono_centeredJumpSum_and_gaps (t := (Rat.cast : ℚ → ℝ))
    Rat.denseRange_cast hw hs
  refine ⟨_, hm.monotone.monotoneOn _, ?_,
    fun a b hab h ↦ hgap a b hab (h.trans (image_subset_range _ _))⟩
  intro q hq hc
  exact (continuousWithinAt_centeredJumpSum_iff hw hs (accPt_unitInterval hq)).mp hc
    (mem_range_self q)

end Real
