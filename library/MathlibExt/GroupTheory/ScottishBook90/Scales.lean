/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ScottishBook90.Approximants
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Closing a maximal gap in a shrinking chart ball

Let `K` be a nondense subgroup of a connected finite-dimensional real analytic Lie group `G`.
In every closed ball of positive radius about zero in the model space `E`, there is a vector
whose distance from `{x | point G x ∈ K}` is maximal and strictly positive.

Suppose the positive iterates of `ad u` applied to `v` and their pairwise brackets span the
Lie algebra of `G`. For all sufficiently small positive `t`, the chart points with coordinates
`t • tangentCoord E G u` and `t • tangentCoord E G v` generate a dense subgroup. We rule out
large gaps using powers of the generators and small gaps using commutators at the square root
of the gap.
-/

noncomputable section

open Filter Topology Metric Set LieAlgebra
open scoped Manifold

namespace LieGroup.IdentityChart

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

variable (E) in
private structure Gap (K : Subgroup G) (R : ℝ) where
  r : ℝ
  pos : 0 < r
  le : r ≤ R
  z : E
  z_le : ‖z‖ ≤ R
  x : E
  mem : point G x ∈ K
  near : ‖z - x‖ ≤ 2 * r
  lower : ∀ y : E, point G y ∈ K → r ≤ ‖z - y‖
  cover : ∀ w : E, ‖w‖ ≤ R → ∃ y : E, point G y ∈ K ∧ ‖w - y‖ ≤ 2 * r

variable [LieGroup 𝓘(ℝ, E) ⊤ G]

private lemma dense_of_chart [ConnectedSpace G] {K : Subgroup G} {R : ℝ} (hR : 0 < R)
    (h : closedBall (0 : E) R ⊆ closure {x : E | point G x ∈ K}) : Dense (K : Set G) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ⊤
  have hc : ∀ᶠ x : E in 𝓝 0, ContinuousAt (point G) x := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (smooth_point E G)]
      with x hx using hx.continuousAt
  have hn : (K.topologicalClosure : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [point_coord E G, (tendsto_coord E G).eventually hc,
      tendsto_coord E G (closedBall_mem_nhds (0 : E) hR)] with g hg hcg hbg
    change g ∈ closure (K : Set G)
    rw [← hg]
    refine closure_mono ?_ (mem_closure_image hcg (h hbg))
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have ho := K.topologicalClosure.isOpen_of_mem_nhds hn
  exact dense_iff_closure_eq.mpr (IsClopen.eq_univ
    ⟨K.topologicalClosure.isClosed_of_isOpen ho, ho⟩ ⟨1, K.topologicalClosure.one_mem⟩)

variable (E) in
private lemma exists_gap [FiniteDimensional ℝ E] [ConnectedSpace G] (K : Subgroup G)
    {R : ℝ} (hR : 0 < R) (hK : ¬ Dense (K : Set G)) : Nonempty (Gap E K R) := by
  let S := {x : E | point G x ∈ K}
  have h0 : (0 : E) ∈ S := by simp [S]
  have hs : S.Nonempty := ⟨0, h0⟩
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ (continuous_infDist_pt (s := S)).continuousOn
  let r := infDist z S
  have hr : 0 < r := by
    by_contra! hr
    apply hK
    exact dense_of_chart hR fun _ hw => (mem_closure_iff_infDist_zero hs).mpr
      (le_antisymm ((hm hw).trans hr) infDist_nonneg)
  have cover (w : E) (hw : ‖w‖ ≤ R) : ∃ y : E, point G y ∈ K ∧ ‖w - y‖ ≤ 2 * r := by
    have hl : infDist w S ≤ r := hm (mem_closedBall_zero_iff.mpr hw)
    obtain ⟨y, hy, hwy⟩ := (infDist_lt_iff hs).mp (show infDist w S < 2 * r by linarith)
    exact ⟨y, hy, by rw [← dist_eq_norm]; exact hwy.le⟩
  have hz' := mem_closedBall_zero_iff.mp hz
  obtain ⟨x, hx, hzx⟩ := cover z hz'
  refine ⟨⟨r, hr, (infDist_le_dist_of_mem h0).trans (mem_closedBall.mp hz),
    z, hz', x, hx, hzx, ?_, cover⟩⟩
  intro y hy
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem hy

variable {K : ℕ → Subgroup G} {R : ℕ → ℝ}

omit [LieGroup 𝓘(ℝ, E) ⊤ G] in
private lemma gap_tendsto (d : ∀ n, Gap E (K n) (R n)) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n => (d n).r) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
    (fun n => (d n).pos.le) (fun n => (d n).le)

private lemma no_correction (d : ∀ n, Gap E (K n) (R n)) (hR : Tendsto R atTop (𝓝 0))
    {a : E} (ha : Tendsto (fun n => (d n).r⁻¹ • ((d n).z - (d n).x)) atTop (𝓝 a)) :
    ¬ Approximates K (fun n => (d n).r) a := by
  rintro ⟨y, hy, hy'⟩
  have hr := gap_tendsto d hR
  have hp (n) := (d n).pos
  have hz : Tendsto (fun n => (d n).z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
      (fun n => norm_nonneg _) (fun n => (d n).z_le)
  have hx : Tendsto (fun n => (d n).x) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using
      hz.sub (tendsto_of_scaled (x := fun n => (d n).z - (d n).x) hp hr ha)
  have ht := ha.sub (scaled_increment G hp hr hx hy')
  simp only [← smul_sub, sub_sub_sub_cancel_right, sub_self] at ht
  have hsmall := ht.norm.eventually_lt_const (show ‖(0 : E)‖ < 1 by simp)
  have hym := tendsto_of_scaled hp hr hy'
  obtain ⟨n, hn, hn', he⟩ := (hsmall.and
    (hy.and ((hx.prodMk_nhds hym).eventually (point_product E G)))).exists
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hp n).le, inv_mul_lt_iff₀ (hp n), mul_one] at hn
  apply (not_lt_of_ge ((d n).lower _ _)) hn
  rw [he]
  exact (K n).mul_mem (d n).mem hn'

omit [LieGroup 𝓘(ℝ, E) ⊤ G] in
private lemma approx_sqrt (d : ∀ n, Gap E (K n) (R n)) (hR : Tendsto R atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, (d n).r ≤ R n ^ 3) (w : E) :
    Approximates K (fun n => √(d n).r) w := by
  let s n := √(d n).r
  have hs (n) : 0 < s n := Real.sqrt_pos_of_pos (d n).pos
  have hs₀ : Tendsto s atTop (𝓝 0) := by simpa [s] using (gap_tendsto d hR).sqrt
  have hw : ∀ᶠ n in atTop, ‖s n • w‖ ≤ R n := by
    have h : Tendsto (fun n => √(R n) * ‖w‖) atTop (𝓝 0) := by
      simpa using hR.sqrt.mul_const ‖w‖
    filter_upwards [hsmall, h.eventually_lt_const zero_lt_one] with n hn hlt
    have hpos := (d n).pos.trans_le (d n).le
    have hle : s n ≤ R n * √(R n) := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      rw [mul_pow, Real.sq_sqrt hpos.le, ← pow_succ]
      exact hn
    rw [norm_smul, Real.norm_of_nonneg (hs n).le]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hpos.le hlt.le)
  have hchoose (n : ℕ) : ∃ y : E, point G y ∈ K n ∧
      (‖s n • w‖ ≤ R n → ‖s n • w - y‖ ≤ 2 * (d n).r) := by
    by_cases hn : ‖s n • w‖ ≤ R n
    · obtain ⟨y, hy, hy'⟩ := (d n).cover _ hn
      exact ⟨y, hy, fun _ => hy'⟩
    · exact ⟨0, by simp, fun h => (hn h).elim⟩
  choose y hy hy' using hchoose
  refine ⟨y, Eventually.of_forall hy, ?_⟩
  change Tendsto (fun n => (s n)⁻¹ • y n) atTop (𝓝 w)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => 2 * s n) atTop (𝓝 0) := by simpa using hs₀.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hw] with n hn
  rw [norm_sub_rev, ← inv_smul_smul₀ (hs n).ne' w, ← smul_sub, norm_smul,
    norm_inv, Real.norm_of_nonneg (hs n).le, inv_mul_le_iff₀ (hs n), mul_left_comm,
    show s n * s n = (d n).r from Real.mul_self_sqrt (d n).pos.le]
  exact hy' n hn

variable {u v : GroupLieAlgebra 𝓘(ℝ, E) G}

private lemma gap_contradiction [CompleteSpace E]
    (h : Submodule.span ℝ (range (adBracketFamily u v)) = ⊤)
    (d : ∀ n, Gap E (K n) (R n)) (hR : Tendsto R atTop (𝓝 0))
    (hu : ∀ n, point G (R n ^ 4 • tangentCoord E G u) ∈ K n)
    (hv : ∀ n, point G (R n ^ 4 • tangentCoord E G v) ∈ K n)
    {a : E} (ha : Tendsto (fun n => (d n).r⁻¹ • ((d n).z - (d n).x)) atTop (𝓝 a)) :
    False := by
  by_cases hs : ∀ᶠ n in atTop, (d n).r ≤ R n ^ 3
  · exact no_correction d hR ha (approximates_of_sqrt (fun n => (d n).pos)
      (gap_tendsto d hR) h (approx_sqrt d hR hs) a)
  obtain ⟨φ, hφ, hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hs)
  have hp (n) := (d (φ n)).pos.trans_le (d (φ n)).le
  have ht (n) : 0 < R (φ n) ^ 4 := pow_pos (hp n) _
  have hl : Tendsto (fun n => R (φ n) ^ 4 / (d (φ n)).r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR.comp hφ)
      (fun n => (div_pos (ht n) (d (φ n)).pos).le) ?_
    intro n
    rw [div_le_iff₀ (d (φ n)).pos, pow_succ', Function.comp_apply]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (hlarge n)) (hp n).le
  have hR' := hR.comp hφ
  let d' : ∀ n, Gap E ((K ∘ φ) n) ((R ∘ φ) n) := fun n => d (φ n)
  apply no_correction d' hR' (ha.comp hφ)
  exact approximates_of_generators ht (Eventually.of_forall fun n => hu (φ n))
    (Eventually.of_forall fun n => hv (φ n)) h (fun n => (d' n).pos) (gap_tendsto d' hR') hl a

/-- In a connected finite-dimensional real analytic Lie group, if the positive adjoint
iterates and their pairwise brackets span the Lie algebra, then all sufficiently small
positive multiples of the two input vectors in the identity chart generate dense subgroups. -/
public theorem eventually_dense_of_span [FiniteDimensional ℝ E] [ConnectedSpace G]
    (h : Submodule.span ℝ (range (adBracketFamily u v)) = ⊤) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Dense (Subgroup.closure
      {point G (t • tangentCoord E G u), point G (t • tangentCoord E G v)} : Set G) := by
  by_contra hn
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hbad⟩ := frequently_iff_seq_forall.mp ((not_eventually.mp hn).and_eventually hp)
  let K n := Subgroup.closure
    {point G (t n • tangentCoord E G u), point G (t n • tangentCoord E G v)}
  let R n := √(√(t n))
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (tendsto_nhdsWithin_iff.mp ht).1.sqrt.sqrt
  have hpos (n) : 0 < R n := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (hbad n).2)
  have he (n) : R n ^ 4 = t n := by
    unfold R
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hbad n).2.le]
  let d n := (exists_gap E (K n) (hpos n) (hbad n).1).some
  have hb (n) : (d n).r⁻¹ • ((d n).z - (d n).x) ∈ closedBall (0 : E) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (d n).pos.le,
      inv_mul_le_iff₀ (d n).pos, mul_comm]
    exact (d n).near
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_closedBall (0 : E) 2).tendsto_subseq hb
  refine gap_contradiction h (K := K ∘ φ) (R := R ∘ φ) (fun n => d (φ n))
    (hR.comp hφ.tendsto_atTop) ?_ ?_ (a := a) ha
  · intro n
    simp only [Function.comp_apply, he]
    exact Subgroup.subset_closure (by simp)
  · intro n
    simp only [Function.comp_apply, he]
    exact Subgroup.subset_closure (by simp)

end LieGroup.IdentityChart
