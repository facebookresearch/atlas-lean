/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite covers by pieces of uniform continuity

At a single missing point, each uniformly continuous restriction can contribute at most one
cluster value. For a continuous map on the complement of a point in a compact metric space,
closed nearest-center regions in the target give a converse when the target is compact.
-/

public section

open Set Filter Topology Metric

namespace Metric

variable {X Y ι : Type*}

section LowerBound

variable [PseudoMetricSpace X] [MetricSpace Y]

private theorem one_value {f : X → Y} {T : Set X} (hu : UniformContinuousOn f T) (c : X) :
    {y | MapClusterPt y (𝓝[T] c) f}.Subsingleton := by
  intro y hy z hz
  by_contra hne
  let e := dist y z / 3
  have he : 0 < e := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨d, hd, hclose⟩ := uniformContinuousOn_iff.mp hu e he
  have pick {b : Y} (hb : MapClusterPt b (𝓝[T] c) f) :
      ∃ x ∈ T, dist x c < d / 2 ∧ dist (f x) b < e := by
    have h₁ := hb.frequently (ball_mem_nhds b he)
    have h₂ : ∀ᶠ x in 𝓝[T] c, x ∈ ball c (d / 2) ∧ x ∈ T := inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (by positivity))) self_mem_nhdsWithin
    obtain ⟨x, hxb, hx, hxt⟩ := (h₁.and_eventually h₂).exists
    exact ⟨x, hxt, hx, hxb⟩
  obtain ⟨a, ha, hac, hay⟩ := pick hy
  obtain ⟨b, hb, hbc, hbz⟩ := pick hz
  have hab := hclose a ha b hb (show dist a b < d by linarith [dist_triangle_right a b c])
  rw [dist_comm (f a) y] at hay
  dsimp [e] at hay hab hbz
  linarith [dist_triangle4 y (f a) (f b) z]

private theorem cluster_on_union {f : X → Y} (T : ι → Set X) (F : Finset ι) (c : X) (y : Y)
    (h : MapClusterPt y (𝓝[⋃ i ∈ F, T i] c) f) : ∃ i ∈ F, MapClusterPt y (𝓝[T i] c) f := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [MapClusterPt, ClusterPt, neBot_iff] at h
  | @insert i F _ ih =>
    rw [Finset.set_biUnion_insert, nhdsWithin_union, MapClusterPt, Filter.map_sup,
      clusterPt_sup] at h
    rcases h with h | h
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

/-- **A finite uniform-continuity cover bounds the number of cluster values at each point.**
Let $f$ map a pseudometric space to a metric space. Suppose a finite family $T_i$ covers
$S$ and $f$ is uniformly continuous on each $T_i$. At any point $c$, all cluster values
of $f(x)$ as $x$ approaches $c$ within $S$ lie in the range of a family of values with the
same index set.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.8, p. 143,
https://www.jirka.org/ra/, asks about one oscillatory function on a ray, not the number of
pieces needed for a uniform-continuity cover. -/
theorem cluster_values_subset_range_of_uniform_cover [Finite ι] {f : X → Y} {S : Set X}
    (T : ι → Set X) (hS : S ⊆ ⋃ i, T i) (hu : ∀ i, UniformContinuousOn f (T i)) (c : X) :
    ∃ v : ι → Y, {y | MapClusterPt y (𝓝[S] c) f} ⊆ range v := by
  classical
  cases nonempty_fintype ι
  let v (i : ι) := if h : ∃ y, MapClusterPt y (𝓝[T i] c) f then h.choose else f c
  refine ⟨v, fun y hy ↦ ?_⟩
  have h := hy.mono (nhdsWithin_mono c hS)
  obtain ⟨i, _, hi⟩ := cluster_on_union T Finset.univ c y (by simpa using h)
  have hex : ∃ b, MapClusterPt b (𝓝[T i] c) f := ⟨y, hi⟩
  exact ⟨i, by simpa only [v, dite_eq_left hex] using (one_value (hu i) c hex.choose_spec hi)⟩

end LowerBound

variable [MetricSpace X] [MetricSpace Y]

private theorem uniform_piece [CompactSpace X] {f : X → Y} {c : X} {K : Set Y} {b : Y}
    (hf : ContinuousOn f {c}ᶜ) (hK : IsClosed K)
    (ht : Tendsto f (𝓝[{c}ᶜ ∩ f ⁻¹' K] c) (𝓝 b)) : UniformContinuousOn f ({c}ᶜ ∩ f ⁻¹' K) := by
  classical
  let W := {c}ᶜ ∩ f ⁻¹' K
  have hclosed : IsClosed (insert c W) := by
    apply isOpen_compl_iff.mp
    convert hf.isOpen_inter_preimage isOpen_compl_singleton hK.isOpen_compl using 1
    ext x; simp [W]; tauto
  let g := Function.update f c b
  have hsame : EqOn g f W := fun x hx ↦ Function.update_of_ne hx.1 _ _
  have hcont : ContinuousOn g (insert c W) := by
    intro x hx
    rcases eq_or_ne x c with rfl | hxc
    · apply ContinuousWithinAt.insert
      change Tendsto g (𝓝[W] x) (𝓝 (g x))
      rw [show g x = b from Function.update_self ..]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with a ha using (hsame ha).symm
    · exact ((continuousAt_update_of_ne hxc).mpr ((hf _ hxc).continuousAt
        (isOpen_compl_singleton.mem_nhds hxc))).continuousWithinAt
  exact ((hclosed.isCompact.uniformContinuousOn_of_continuous hcont).mono (subset_insert ..)).congr
    hsame

/-- **An exact finite-cover test at a single puncture of a compact metric space.**
Let $X,Y$ be compact metric spaces, $c\in X$, and $f:X\to Y$ continuous off $c$. Fix a
nonempty finite index set $I$. The punctured domain admits a cover indexed by $I$ on each
piece of which $f$ is uniformly continuous exactly when the cluster values at $c$ from the
punctured domain are contained in the range of some map $I\to Y$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.8, p. 143,
https://www.jirka.org/ra/, poses failure of uniform continuity for the reciprocal sine, not
a compact-space covering criterion. -/
theorem exists_uniform_cover_puncture_iff [CompactSpace X] [CompactSpace Y] [Finite ι] [Nonempty ι]
    {f : X → Y} (c : X) (hf : ContinuousOn f {c}ᶜ) :
    (∃ T : ι → Set X, (⋃ i, T i) = {c}ᶜ ∧ ∀ i, UniformContinuousOn f (T i)) ↔
      ∃ v : ι → Y, {y | MapClusterPt y (𝓝[≠] c) f} ⊆ range v := by
  classical
  constructor
  · rintro ⟨T, hT, hu⟩
    exact cluster_values_subset_range_of_uniform_cover T hT.ge hu c
  · rintro ⟨v, hv⟩
    let K (i : ι) := ⋂ j : ι, {y : Y | dist y (v i) ≤ dist y (v j)}
    have hc (i : ι) : IsClosed (K i) := isClosed_iInter fun _ ↦
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    let T (i : ι) := {c}ᶜ ∩ f ⁻¹' K i
    refine ⟨T, ?_, fun i ↦ uniform_piece (b := v i) hf (hc i) ?_⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hx⟩; exact hx.1
      · intro hx
        obtain ⟨i, hi⟩ := Finite.exists_min (fun j ↦ dist (f x) (v j))
        exact mem_iUnion.mpr ⟨i, hx, mem_iInter.mpr hi⟩
    · apply tendsto_nhds_of_unique_mapClusterPt (y := v i)
      intro y hy
      have hy' := hy.mono (nhdsWithin_mono c (inter_subset_left (s := {c}ᶜ) (t := f ⁻¹' K i)))
      obtain ⟨j, rfl⟩ := hv hy'
      have hj : v j ∈ K i := (hc i).mem_of_mapClusterPt hy (by
        filter_upwards [self_mem_nhdsWithin] with a ha using ha.2)
      have h := mem_iInter.mp hj j
      simpa using h

/-- **Finite uniform-continuity covers of periodic functions of the reciprocal.**
Let $g:\mathbb R\to Y$ have a positive period, with $Y$ a metric space. For a finite index
set $I$, the ray $(0,\infty)$ can be covered by $I$ pieces on each of which $g(1/x)$ is
uniformly continuous exactly when the values of $g$ lie in the range of a map $I\to Y$.
No continuity is assumed for $g$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercise 3.4.8, p. 143,
https://www.jirka.org/ra/, asks for failure of uniform continuity for $\sin(1/x)$ on the
positive ray, not the classification of finite covers for periodic observables. -/
theorem periodic_inv_uniform_cover_iff [Finite ι] {g : ℝ → Y} {P : ℝ} (hp : 0 < P)
    (hg : Function.Periodic g P) :
    (∃ T : ι → Set ℝ, (⋃ i, T i) = Ioi 0 ∧ ∀ i, UniformContinuousOn (fun x ↦ g x⁻¹) (T i)) ↔
      ∃ v : ι → Y, range g ⊆ range v := by
  constructor
  · rintro ⟨T, hT, hu⟩
    obtain ⟨v, hv⟩ := cluster_values_subset_range_of_uniform_cover T hT.ge hu 0
    refine ⟨v, fun _ ⟨z, hz⟩ ↦ hz ▸ hv ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ z + n * P) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
    have h := (tendsto_inv_atTop_nhdsGT_zero.comp hlim)
    apply MapClusterPt.of_comp h
    apply Tendsto.mapClusterPt
    exact tendsto_const_nhds.congr' (.of_forall fun n ↦ by
      simp only [Function.comp_apply, inv_inv, hg.nat_mul n z])
  · rintro ⟨v, hv⟩
    let T (i : ι) := {x : ℝ | 0 < x ∧ g x⁻¹ = v i}
    have hc (i : ι) : UniformContinuous (fun _ : ℝ ↦ v i) := uniformContinuous_const
    refine ⟨T, ?_, fun i ↦ (hc i).uniformContinuousOn.congr ?_⟩
    · ext x; simp only [mem_iUnion, mem_Ioi]
      exact ⟨fun ⟨_, hi⟩ ↦ hi.1, fun hx ↦ by
        obtain ⟨i, hi⟩ := hv (mem_range_self x⁻¹); exact ⟨i, hx, hi.symm⟩⟩
    · exact fun _ hx ↦ hx.2.symm

end Metric
