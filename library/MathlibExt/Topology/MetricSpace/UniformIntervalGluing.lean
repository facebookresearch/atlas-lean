/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Uniformly continuous gluing on overlapping real intervals

Between a point of the first interval and a point of the second lies a point of their
intersection. Comparing both functions with their common value there handles pairs of
points that do not lie in the same interval.
-/

public section

open Set Metric Filter Topology

namespace Real

private lemma exists_in_overlap_between_of_le {S T : Set ℝ} (hS : S.OrdConnected)
    (hT : T.OrdConnected) (hI : (S ∩ T).Nonempty) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ T)
    (hxy : x ≤ y) : ∃ z ∈ S ∩ T, z ∈ Icc x y := by
  obtain ⟨p, hp, hp'⟩ := hI
  by_cases hpx : p ≤ x
  · exact ⟨x, ⟨hx, hT.out hp' hy ⟨hpx, hxy⟩⟩, le_rfl, hxy⟩
  by_cases hyp : y ≤ p
  · exact ⟨y, ⟨hS.out hx hp ⟨hxy, hyp⟩, hy⟩, hxy, le_rfl⟩
  exact ⟨p, ⟨hp, hp'⟩, le_of_not_ge hpx, le_of_not_ge hyp⟩

private lemma exists_in_overlap_between {S T : Set ℝ} (hS : S.OrdConnected) (hT : T.OrdConnected)
    (hI : (S ∩ T).Nonempty) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ T) :
    ∃ z ∈ S ∩ T, z ∈ uIcc x y := by
  rcases le_total x y with h | h
  · obtain ⟨z, hz, hxy⟩ := exists_in_overlap_between_of_le hS hT hI hx hy h
    exact ⟨z, hz, Icc_subset_uIcc hxy⟩
  · obtain ⟨z, hz, hxy⟩ := exists_in_overlap_between_of_le hT hS (inter_comm S T ▸ hI) hy hx h
    exact ⟨z, ⟨hz.2, hz.1⟩, mem_uIcc.mpr (.inr hxy)⟩

/-- **A two-interval estimate for functions agreeing on the overlap.**
Let $S,T$ be order-connected subsets of the real line with nonempty intersection, and let
$f,g$ take values in a pseudometric space with distance $d$. Assume they agree on
$S\cap T$. For real $r,s,e,h$, suppose pairs of points of $S$ less than $r$ apart have
$f$-values less than $e$ apart, and pairs of points of $T$ less than $s$ apart have
$g$-values less than $h$ apart. If $x\in S$, $y\in T$, and $|x-y|<\min(r,s)$,
then $d(f(x),g(y))<e+h$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.4, Exercise 3.4.5(a), p. 143, https://www.jirka.org/ra/. This quantitative estimate with
separate tolerances and a pseudometric target is derived here from the gluing problem. -/
theorem dist_lt_add_across_overlapping_intervals {Y : Type*} [PseudoMetricSpace Y]
    {S T : Set ℝ} (hS : S.OrdConnected) (hT : T.OrdConnected) (hI : (S ∩ T).Nonempty)
    {f g : ℝ → Y} (he : EqOn f g (S ∩ T)) {r s e h : ℝ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, dist x y < r → dist (f x) (f y) < e)
    (ht : ∀ x ∈ T, ∀ y ∈ T, dist x y < s → dist (g x) (g y) < h)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ T) (hd : dist x y < min r s) :
    dist (f x) (g y) < e + h := by
  obtain ⟨z, hz, hm⟩ := exists_in_overlap_between hS hT hI hx hy
  have h₁ := hs x hx z hz.1 ((Real.dist_left_le_of_mem_uIcc hm).trans_lt (lt_min_iff.mp hd).1)
  have h₂ := ht z hz.2 y hy ((Real.dist_right_le_of_mem_uIcc hm).trans_lt (lt_min_iff.mp hd).2)
  rw [he hz] at h₁
  exact (dist_triangle (f x) (g z) (g y)).trans_lt (add_lt_add h₁ h₂)

open Classical in
/-- **Uniformly continuous gluing on two overlapping intervals.**
Let $S,T\subseteq\mathbb R$ be order-connected and intersect. Let $f$ on $S$ and $g$
on $T$ be uniformly continuous maps into the same pseudometric space, agreeing at every
point of $S\cap T$. The function equal to $f$ on $S$ and $g$ on $T\setminus S$ is
uniformly continuous on $S\cup T$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.4, Exercise 3.4.5(a), p. 143, https://www.jirka.org/ra/. The exercise is for real-valued
functions on intervals; the pseudometric target and allowance for degenerate intervals are
derived here. -/
theorem uniformContinuousOn_piecewise_of_interval_overlap {Y : Type*} [PseudoMetricSpace Y]
    {S T : Set ℝ} (hS : S.OrdConnected) (hT : T.OrdConnected) (hI : (S ∩ T).Nonempty)
    {f g : ℝ → Y} (hf : UniformContinuousOn f S) (hg : UniformContinuousOn g T)
    (he : EqOn f g (S ∩ T)) : UniformContinuousOn (S.piecewise f g) (S ∪ T) := by
  let F := S.piecewise f g
  have hfs : UniformContinuousOn F S := hf.congr (S.piecewise_eqOn f g).symm
  have hft : UniformContinuousOn F T := by
    apply hg.congr
    intro y hy
    by_cases h : y ∈ S
    · exact (he ⟨h, hy⟩).symm.trans (S.piecewise_eq_of_mem f g h).symm
    · exact (S.piecewise_eq_of_notMem f g h).symm
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨a, ha, hs⟩ := Metric.uniformContinuousOn_iff.mp hfs (ε / 2) (half_pos hε)
  obtain ⟨b, hb, ht⟩ := Metric.uniformContinuousOn_iff.mp hft (ε / 2) (half_pos hε)
  have cross {x y : ℝ} (hx : x ∈ S) (hy : y ∈ T) (hd : dist x y < min a b) :
      dist (F x) (F y) < ε := by
    simpa only [add_halves] using dist_lt_add_across_overlapping_intervals hS hT hI
      (show EqOn F F (S ∩ T) from fun _ _ ↦ rfl) hs ht hx hy hd
  refine ⟨min a b, lt_min ha hb, ?_⟩
  rintro x (hx | hx) y (hy | hy) hd
  · exact (hs x hx y hy (lt_min_iff.mp hd).1).trans (half_lt_self hε)
  · exact cross hx hy hd
  · simpa only [dist_comm (F y) (F x)] using cross hy hx (dist_comm x y ▸ hd)
  · exact (ht x hx y hy (lt_min_iff.mp hd).2).trans (half_lt_self hε)

open Classical in
/-- **A discontinuous gluing of uniformly continuous functions on disjoint intervals.**
There exist disjoint nontrivial real intervals $S,T$ and real-valued functions $f,g$
uniformly continuous on $S,T$, respectively, for which the map equal to $f$ on $S$ and
$g$ on $T$ is not continuous on $S\cup T$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§3.4, Exercise 3.4.5(b), p. 143, https://www.jirka.org/ra/. The choice of two adjacent disjoint
half-lines and two different constants is derived here. -/
theorem exists_disjoint_intervals_discontinuous_gluing : ∃ (S T : Set ℝ) (f g : ℝ → ℝ),
    S.OrdConnected ∧ T.OrdConnected ∧ S.Nontrivial ∧ T.Nontrivial ∧ Disjoint S T ∧
    UniformContinuousOn f S ∧ UniformContinuousOn g T ∧
    ¬ ContinuousOn (S.piecewise f g) (S ∪ T) := by
  let S := Iic (0 : ℝ)
  let T := Ioi (0 : ℝ)
  let f : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun _ ↦ 1
  let F := S.piecewise f g
  refine ⟨S, T, f, g, ordConnected_Iic, ordConnected_Ioi, ?_, ?_, Iic_disjoint_Ioi le_rfl,
    uniformContinuous_const.uniformContinuousOn, uniformContinuous_const.uniformContinuousOn, ?_⟩
  · exact ⟨-1, by norm_num [S], 0, by simp [S], by norm_num⟩
  · exact ⟨1, by norm_num [T], 2, by norm_num [T], by norm_num⟩
  · change ¬ ContinuousOn F (Iic 0 ∪ Ioi 0)
    rw [Iic_union_Ioi, continuousOn_univ]
    intro hc
    have h₀ : F 0 = 0 := S.piecewise_eq_of_mem f g (by simp [S])
    have h₁ : EqOn g F T := fun x hx ↦ (S.piecewise_eq_of_notMem f g (not_le.mpr hx)).symm
    have hlim₀ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      simpa only [h₀] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlim₁ : Tendsto F (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset self_mem_nhdsWithin h₁)
    exact one_ne_zero (tendsto_nhds_unique hlim₁ hlim₀)

end Real
