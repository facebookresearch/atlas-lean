/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cluster values on one side of a puncture

Between distinct cluster values, the intermediate value property yields actual level hits,
not only approximations. A bounded continuous real function on a one-sided interval therefore
has a closed interval of cluster values. On a two-sided punctured interval the two sides must
be kept separate.
-/

public section

open Filter Set Topology

namespace Real

/-- **Levels strictly between two cluster values are attained on every filter set.**
Let $f:X\to\mathbb R$ and let $\mathcal F$ be a filter on $X$. Suppose each member $U$ of the
filter contains a member $V$ such that $f(V)$ is order-connected. If $a,b$ are cluster values
of $f$ along this filter and $a<y<b$, then every member of the filter contains a point
at which $f$ equals $y$.

Source: Proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Exercise 3.1.13, p. 121,
https://www.jirka.org/ra/, asks only for a convergent sequence of image values under a
boundedness assumption. -/
theorem frequently_eq_between_cluster_values {X : Type*} {F : Filter X} {f : X → ℝ}
    (hV : ∀ U ∈ F, ∃ V ∈ F, V ⊆ U ∧ (f '' V).OrdConnected) {a b y : ℝ}
    (ha : MapClusterPt a F f) (hb : MapClusterPt b F f) (hay : a < y) (hyb : y < b) :
    ∃ᶠ x in F, f x = y := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨V, hv, hVU, him⟩ := hV U hU
  obtain ⟨s, hs, hsy⟩ := frequently_iff.mp (ha.frequently (eventually_lt_nhds hay)) hv
  obtain ⟨t, ht, hyt⟩ := frequently_iff.mp (hb.frequently (eventually_gt_nhds hyb)) hv
  obtain ⟨x, hx, he⟩ := him.out (mem_image_of_mem f hs) (mem_image_of_mem f ht) ⟨hsy.le, hyt.le⟩
  exact ⟨x, hVU hx, he⟩

private theorem bounded_cluster_interval {X : Type*} {F : Filter X} [F.NeBot] {f : X → ℝ}
    (hV : ∀ U ∈ F, ∃ V ∈ F, V ⊆ U ∧ (f '' V).OrdConnected) {m M : ℝ}
    (hb : ∀ᶠ x in F, f x ∈ Icc m M) :
    {y | MapClusterPt y F f} = Icc (liminf f F) (limsup f F) ∧
      ∀ y ∈ Ioo (liminf f F) (limsup f F), ∃ᶠ x in F, f x = y := by
  have hmin := isBoundedUnder_of_eventually_ge (hb.mono fun _ h ↦ h.1)
  have hmax := isBoundedUnder_of_eventually_le (hb.mono fun _ h ↦ h.2)
  have hl := MapClusterPt.liminf hmax.isCoboundedUnder_ge hmin
  have hu := MapClusterPt.limsup hmin.isCoboundedUnder_le hmax
  have hits (y : ℝ) (hy : y ∈ Ioo (liminf f F) (limsup f F)) :=
    frequently_eq_between_cluster_values hV hl hu hy.1 hy.2
  refine ⟨Set.Subset.antisymm (fun _ h ↦ ⟨h.liminf_le hmin, h.le_limsup hmax⟩) ?_, hits⟩
  intro y hy
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hi
  · exact hl
  · exact hu
  · apply mapClusterPt_iff_frequently.mpr
    intro U hU
    exact (hits y hi).mono fun x hx ↦ hx ▸ mem_of_mem_nhds hU

private theorem right_basis_images {f : ℝ → ℝ} {c b : ℝ} (hcb : c < b)
    (hf : ContinuousOn f (Ioo c b)) (U : Set ℝ) (hU : U ∈ 𝓝[>] c) :
    ∃ V ∈ 𝓝[>] c, V ⊆ U ∧ (f '' V).OrdConnected := by
  obtain ⟨t, hct, ht⟩ := (nhdsGT_basis c).mem_iff.mp (inter_mem hU (Ioo_mem_nhdsGT hcb))
  exact ⟨Ioo c t, Ioo_mem_nhdsGT hct, ht.trans inter_subset_left,
    (isPreconnected_Ioo.image f (hf.mono (ht.trans inter_subset_right))).ordConnected⟩

/-- **The right-hand cluster interval and the levels attained arbitrarily close.**
Suppose $c<b$ and $f$ is continuous on $(c,b)$ with $m\le f(x)\le M$ throughout. Its cluster
values as $x$ tends to $c$ from above form exactly the closed interval between its right-hand
limit inferior and limit superior. Each value strictly between the two endpoints is taken by
$f$ arbitrarily close to $c$ on the right. No value or continuity of $f$ at $c$ is assumed.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Exercise 3.1.13, p. 121,
https://www.jirka.org/ra/, asks for existence of a convergent image sequence at a cluster
point of a bounded function's domain. The continuous one-sided interval and level-hitting
statements are derived here. -/
theorem right_cluster_interval_of_continuousOn {f : ℝ → ℝ} {c b m M : ℝ} (hcb : c < b)
    (hf : ContinuousOn f (Ioo c b)) (hb : MapsTo f (Ioo c b) (Icc m M)) :
    {y | MapClusterPt y (𝓝[>] c) f} = Icc (liminf f (𝓝[>] c)) (limsup f (𝓝[>] c)) ∧
      ∀ y ∈ Ioo (liminf f (𝓝[>] c)) (limsup f (𝓝[>] c)), ∃ᶠ x in 𝓝[>] c, f x = y := by
  apply bounded_cluster_interval (m := m) (M := M) (right_basis_images hcb hf)
  filter_upwards [Ioo_mem_nhdsGT hcb] with x hx
  exact hb hx

/-- **Two-sided cluster values form the union of the two one-sided intervals.**
Suppose $a<c<b$ and $f$ is continuous and bounded between $m$ and $M$ on $(a,b)\setminus\{c\}$.
The cluster values at the puncture form the union of two closed intervals: one from the
left-hand limit inferior to the left-hand limit superior, and one from the right-hand limit
inferior to the right-hand limit superior. These intervals need not meet.

Source: Proved here as a refinement for functions continuous on a punctured interval of the
cluster-point exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Exercise 3.1.13, p. 121,
https://www.jirka.org/ra/. -/
theorem punctured_cluster_intervals_of_continuousOn {f : ℝ → ℝ} {a c b m M : ℝ}
    (hac : a < c) (hcb : c < b) (hf : ContinuousOn f (Ioo a b \ {c}))
    (hb : MapsTo f (Ioo a b \ {c}) (Icc m M)) :
    {y | MapClusterPt y (𝓝[≠] c) f} = Icc (liminf f (𝓝[<] c)) (limsup f (𝓝[<] c)) ∪
      Icc (liminf f (𝓝[>] c)) (limsup f (𝓝[>] c)) := by
  have hs : Ioo a c ⊆ Ioo a b \ {c} := fun _ h ↦ ⟨⟨h.1, h.2.trans hcb⟩, h.2.ne⟩
  have ht : Ioo c b ⊆ Ioo a b \ {c} := fun _ h ↦ ⟨⟨hac.trans h.1, h.2⟩, h.1.ne'⟩
  have hV (U : Set ℝ) (hU : U ∈ 𝓝[<] c) : ∃ V ∈ 𝓝[<] c, V ⊆ U ∧ (f '' V).OrdConnected := by
    obtain ⟨t, htc, htU⟩ := (nhdsLT_basis c).mem_iff.mp (inter_mem hU (Ioo_mem_nhdsLT hac))
    exact ⟨Ioo t c, Ioo_mem_nhdsLT htc, htU.trans inter_subset_left,
      (isPreconnected_Ioo.image f (hf.mono ((htU.trans inter_subset_right).trans hs))).ordConnected⟩
  have hB : ∀ᶠ x in 𝓝[<] c, f x ∈ Icc m M :=
    mem_of_superset (Ioo_mem_nhdsLT hac) (fun _ hx ↦ hb (hs hx))
  have hL := (bounded_cluster_interval hV hB).1
  have hR := (right_cluster_interval_of_continuousOn hcb (hf.mono ht) (hb.mono ht Subset.rfl)).1
  rw [← hL, ← hR]
  ext y
  simp only [mem_ofPred_eq, mem_union, MapClusterPt, ← nhdsLT_sup_nhdsGT c, Filter.map_sup,
    clusterPt_sup]

end Real
