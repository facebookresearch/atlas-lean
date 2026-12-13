/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero sets under uniform perturbations

Suppose the domain is perfectly normal and locally path-connected, for instance a locally
path-connected metric space. For a continuous real function, prescribing a closed zero set
imposes two constraints on a positive uniform error budget. The function must be small enough
on the prescribed set, and the set must cut every path between opposite extreme values.
Equality at a threshold matters for attaining the budget, but not for approaching it.
At zero budget the same path test classifies limits of moving zero sets: every open set meeting
the limit must eventually contain a zero, and compact sets disjoint from it must eventually be
free of zeros. Whenever this is possible, the approximating zero sets can even be held fixed.
-/

public section

open Metric Set Filter
open scoped Topology

namespace MathlibExt.PrescribedZeros

variable {X : Type*} [TopologicalSpace X]

private lemma open_weight [PerfectlyNormalSpace X] {U : Set X} (hU : IsOpen U) :
    ∃ b : X → ℝ, Continuous b ∧ (∀ x ∈ U, 0 < b x) ∧ ∀ x ∉ U, b x = 0 := by
  obtain ⟨b, hb, hr⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp
    (inferInstance : PerfectlyNormalSpace X) Uᶜ hU.isClosed_compl
  have h x : x ∉ U ↔ b x = 0 := show x ∈ Uᶜ ↔ b x = 0 from by rw [hb]; rfl
  exact ⟨b, b.continuous, fun x hx ↦ lt_of_le_of_ne (hr x).1
    (fun he ↦ (h x).mpr he.symm hx), fun x ↦ (h x).mp⟩

private lemma path_zero {x y : X} (p : Path x y) {g : X → ℝ} (hg : Continuous g)
    (hx : g x < 0) (hy : 0 < g y) : ∃ t, g (p t) = 0 := by
  apply intermediate_value_univ 0 1 (hg.comp p.continuous)
  simpa using And.intro hx.le hy.le

variable [PerfectlyNormalSpace X] [LocallyPathConnectedSpace X] {f : X → ℝ} {K : Set X}

/-- **Attaining a positive error budget with a prescribed zero set.**
Let $f$ be continuous and real-valued on a perfectly normal, locally path-connected space, let
$K$ be closed, and let $r>0$. A continuous $g$ with zeros exactly $K$ and $|g-f|\le r$ exists if
and only if $|f|\le r$ on $K$ and no path outside $K$ joins a point with $f\le-r$ to one
with $f\ge r$. Both endpoint comparisons include equality. No compactness is assumed.

Source: proved here. -/
theorem exact_iff (hf : Continuous f) (hK : IsClosed K) {r : ℝ} (hr : 0 < r) :
    (∃ g : X → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ K) ∧ ∀ x, |g x - f x| ≤ r) ↔
      (∀ x ∈ K, |f x| ≤ r) ∧ ∀ x y, f x ≤ -r → r ≤ f y → ¬ JoinedIn Kᶜ x y := by
  constructor
  · rintro ⟨g, hg, hz, he⟩; constructor
    · intro x hx; simpa [(hz x).mpr hx] using he x
    · intro x y hx hy hp
      have nx : g x ≠ 0 := fun h ↦ hp.source_mem ((hz x).mp h)
      have ny : g y ≠ 0 := fun h ↦ hp.target_mem ((hz y).mp h)
      have low : g x < 0 := lt_of_le_of_ne (by linarith [(abs_le.mp (he x)).2]) nx
      have high : 0 < g y := lt_of_le_of_ne (by linarith [(abs_le.mp (he y)).1]) ny.symm
      obtain ⟨t, ht⟩ := path_zero hp.somePath hg low high
      exact hp.somePath_mem t ((hz _).mp ht)
  · rintro ⟨hk, cut⟩
    let U : Set X := {x | ∃ y, r ≤ f y ∧ JoinedIn Kᶜ y x}
    let V := Kᶜ \ U
    have opU : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr; rintro x ⟨y, hy, hp⟩
      apply Filter.mem_of_superset ((hK.isOpen_compl.pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self hp.target_mem)); intro w hw; exact ⟨y, hy, hp.trans hw⟩
    have opV : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr; rintro x ⟨hx, hxu⟩
      apply Filter.mem_of_superset ((hK.isOpen_compl.pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self hx)); intro w hw
      exact ⟨pathComponentIn_subset hw, fun ⟨y, hy, hp⟩ ↦ hxu ⟨y, hy, hp.trans hw.symm⟩⟩
    obtain ⟨b, hb, bp, bz⟩ := open_weight opU
    obtain ⟨d, hd, dp, dz⟩ := open_weight opV
    let g x := max (f x - r) (min (f x + r) (b x - d x))
    refine ⟨g, (hf.sub continuous_const).max ((hf.add continuous_const).min (hb.sub hd)), ?_, ?_⟩
    · intro x; by_cases hx : x ∈ K
      · have nu : x ∉ U := fun ⟨_, _, hp⟩ ↦ hp.target_mem hx
        have nv : x ∉ V := fun h ↦ h.1 hx
        have h := abs_le.mp (hk x hx)
        simp [g, bz x nu, dz x nv, hx, min_eq_right (by linarith : 0 ≤ f x + r),
          max_eq_right (by linarith : f x - r ≤ 0)]
      · suffices g x ≠ 0 by simp [this, hx]
        by_cases hu : x ∈ U
        · obtain ⟨y, hy, hp⟩ := hu
          have lo : -r < f x := lt_of_not_ge fun hx' ↦ cut x y hx' hy hp.symm
          have nv : x ∉ V := fun h ↦ h.2 ⟨y, hy, hp⟩
          apply ne_of_gt; apply lt_of_lt_of_le _ (le_max_right ..)
          exact lt_min (by linarith) (by simpa [dz x nv] using bp x ⟨y, hy, hp⟩)
        · have hi : f x < r := lt_of_not_ge fun h ↦ hu ⟨x, h, JoinedIn.refl hx⟩
          apply ne_of_lt; apply max_lt (by linarith)
          apply lt_of_le_of_lt (min_le_right ..); rw [bz x hu]; linarith [dp x ⟨hx, hu⟩]
    · intro x; apply abs_le.mpr
      have lo : f x - r ≤ g x := le_max_left ..
      have hi : g x ≤ f x + r := max_le (by linarith) (min_le_left ..)
      exact ⟨by linarith, by linarith⟩

/-- **Approaching an error threshold uses strict signs at the endpoints of a path.**
Let $K$ be closed in a perfectly normal, locally path-connected space and let $f$ be continuous
and real-valued. For $r\ge0$, approximants with zero set exactly $K$ can stay within $r+\varepsilon$
of $f$ uniformly for every $\varepsilon>0$ precisely when $|f|\le r$ on $K$ and every path
from $f<-r$ to $f>r$ meets $K$. This does not assert attainment at error $r$.

Source: proved here. -/
theorem threshold_iff (hf : Continuous f) (hK : IsClosed K) {r : ℝ} (hr : 0 ≤ r) :
    (∀ ε > 0, ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x = 0 ↔ x ∈ K) ∧
      ∀ x, |g x - f x| ≤ r + ε) ↔
      (∀ x ∈ K, |f x| ≤ r) ∧ ∀ x y, f x < -r → r < f y → ¬ JoinedIn Kᶜ x y := by
  constructor
  · intro H
    have R ε (hε : 0 < ε) := (exact_iff hf hK (add_pos_of_nonneg_of_pos hr hε)).mp (H ε hε)
    refine ⟨fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ (R ε hε).1 x hx, ?_⟩
    intro x y hx hy; let ε := min (-r - f x) (f y - r)
    have he : 0 < ε := lt_min (by linarith) (by linarith)
    exact (R ε he).2 x y (by linarith [show ε ≤ -r - f x from min_le_left ..])
      (by linarith [show ε ≤ f y - r from min_le_right ..])
  · rintro ⟨hk, cut⟩ ε he; apply (exact_iff hf hK (add_pos_of_nonneg_of_pos hr he)).mpr
    exact ⟨fun x hx ↦ (hk x hx).trans (by linarith), fun x y hx hy ↦
      cut x y (by linarith) (by linarith)⟩

/-- **Moving zero sets have the same possible limits as fixed zero sets.**
For a continuous real function $f$ on a perfectly normal, locally path-connected space, a closed
set $K$ can be the limit of zero sets of continuous functions converging uniformly to $f$ exactly
when $K$ consists of zeros of $f$ and cuts every path between a negative and a positive value.
Here convergence of sets means eventually meeting each open set that meets $K$ and eventually
missing each compact set disjoint from $K$. This includes the empty set.

Source: proved here. -/
theorem moving_zeros_iff (hf : Continuous f) (hK : IsClosed K) :
    (∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ TendstoUniformly g f atTop ∧
      (∀ U : Set X, IsOpen U → (U ∩ K).Nonempty → ∀ᶠ n in atTop, ∃ x ∈ U, g n x = 0) ∧
      ∀ C : Set X, IsCompact C → Disjoint C K → ∀ᶠ n in atTop, ∀ x ∈ C, g n x ≠ 0) ↔
      (∀ x ∈ K, f x = 0) ∧ ∀ x y, f x < 0 → 0 < f y → ¬ JoinedIn Kᶜ x y := by
  constructor
  · rintro ⟨g, hg, conv, hit, miss⟩; constructor
    · intro x hx; by_contra h
      let ε := |f x| / 2
      have he : 0 < ε := half_pos (abs_pos.mpr h)
      have H := hit {y | ε < |f y|} (isOpen_lt continuous_const hf.abs)
        ⟨x, (show ε < |f x| from half_lt_self (abs_pos.mpr h)), hx⟩
      obtain ⟨n, hn, y, hy, hzy⟩ := ((Metric.tendstoUniformly_iff.mp conv ε he).and H).exists
      have hnear := hn y; rw [Real.dist_eq, hzy, sub_zero] at hnear
      exact (not_lt_of_ge hy.le) hnear
    · intro x y hx hy hp; let p := hp.somePath
      have hc := miss (range p) (isCompact_range p.continuous)
        (Set.disjoint_left.mpr fun w ⟨t, he⟩ ↦ he ▸ hp.somePath_mem t)
      have low := (conv.tendsto_at x).eventually (eventually_lt_nhds hx)
      have high := (conv.tendsto_at y).eventually (eventually_gt_nhds hy)
      obtain ⟨n, hn, hl, hh⟩ := (hc.and (low.and high)).exists
      obtain ⟨t, ht⟩ := path_zero p (hg n) hl hh
      exact hn (p t) (mem_range_self t) ht
  · rintro ⟨hk, cut⟩
    have H := (threshold_iff hf hK (r := 0) le_rfl).mpr
      ⟨fun x hx ↦ by simp [hk x hx], by simpa using cut⟩
    choose g hg hz he using fun n : ℕ ↦ H (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨g, hg, Metric.tendstoUniformly_iff.mpr ?_, ?_, ?_⟩
    · intro ε hε; have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [lim.eventually (eventually_lt_nhds hε)] with n hn x
      rw [Real.dist_eq, abs_sub_comm]; exact (he n x).trans_lt (by simpa using hn)
    · rintro U _ ⟨x, hx, hKx⟩; exact .of_forall fun n ↦ ⟨x, hx, (hz n x).mpr hKx⟩
    · intro C _ hd; exact .of_forall fun n x hx h ↦ Set.disjoint_left.mp hd hx ((hz n x).mp h)

end MathlibExt.PrescribedZeros
