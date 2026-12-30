/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import MathlibExt.Topology.MetricSpace.LengthSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shortest paths and compact balls in length spaces

A metric space `X` is a length space (`Metric.IsLengthSpace X`) when the distance between two
points is the infimum of the lengths of the paths joining them. This file proves the part of the
Hopf–Rinow–Cohn-Vossen theorem that obtains compact balls from the extension of shortest paths: in
a length space whose points have compact neighborhoods, if the shortest paths issuing from a point
`p` have a limit at every finite endpoint of their interval of definition, then all closed balls
around `p` are compact.

## Main results

* `Metric.IsLengthSpace.exists_lipschitzOnWith`: in a length space, two points at distance less
  than `r` are joined by a path that is `r`-Lipschitz on `[0, 1]`.
* `Metric.IsLengthSpace.exists_isGeodesicSegment`: in a length space, the center of a compact closed
  ball is joined to each point at distance less than the radius by a geodesic segment.
* `Metric.IsLengthSpace.isCompact_closedBall`: all closed balls around `p` are compact if the
  shortest paths issuing from `p` have a limit at every finite endpoint.

The case of complete geodesic spaces is `Metric.IsGeodesicSpace.properSpace`, in
`MathlibExt.Topology.MetricSpace.ProperOfGeodesic`.

## References

* [D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry* (§2.5.2)][burago2001course]
  (not read; unverified).
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal ENNReal

namespace Metric

namespace IsLengthSpace

section Lipschitz

variable {X : Type*} [PseudoEMetricSpace X]

/-- The variation of a continuous path of bounded variation is a continuous function of its
endpoint. -/
private theorem continuous_eVariationOn_Icc {x y : X} (γ : Path x y)
    (h : BoundedVariationOn γ univ) :
    Continuous fun t : unitInterval ↦ eVariationOn γ (univ ∩ Icc 0 t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hfin : eVariationOn γ (univ ∩ Icc 0 t₀) ≠ ⊤ :=
    ((eVariationOn.mono γ inter_subset_left).trans_lt (lt_top_iff_ne_top.2 h)).ne
  have hl := h.tendsto_eVariationOn_Icc_zero_left (x := t₀) γ.continuous.continuousWithinAt
  have hr := h.tendsto_eVariationOn_Icc_zero_right (x := t₀) γ.continuous.continuousWithinAt
  rw [nhdsWithin_univ] at hl hr
  refine (ENNReal.tendsto_nhds hfin).2 fun ε hε ↦ ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hl ε hε, ENNReal.tendsto_nhds_zero.1 hr ε hε]
    with t htl htr
  rcases le_total t₀ t with ht | ht
  · have e := eVariationOn.Icc_add_Icc γ (s := univ) (unitInterval.nonneg' (t := t₀)) ht
      (mem_univ t₀)
    refine ⟨?_, ?_⟩
    · rw [tsub_le_iff_right, ← e]
      exact le_self_add.trans le_self_add
    · rw [← e]
      gcongr
  · have e := eVariationOn.Icc_add_Icc γ (s := univ) (unitInterval.nonneg' (t := t)) ht
      (mem_univ t)
    refine ⟨?_, ?_⟩
    · rw [tsub_le_iff_right, ← e]
      gcongr
    · rw [← e]
      exact le_self_add.trans le_self_add

/-- **Lipschitz paths of almost minimal length.** Let $X$ be a pseudo-extended metric length space,
let $x, y \in X$ and let $r \ge 0$ be a real number with $d(x, y) < r$. Then there is a map
$f : \mathbb{R} \to X$ with $f(0) = x$ and $f(1) = y$ such that $d(f(s), f(t)) \le r\,|s - t|$ for
all $s, t \in [0, 1]$. -/
theorem exists_lipschitzOnWith (hX : IsLengthSpace X) {x y : X} {r : ℝ≥0} (h : edist x y < r) :
    ∃ f : ℝ → X, f 0 = x ∧ f 1 = y ∧ LipschitzOnWith r f (Icc 0 1) := by
  classical
  rw [← hX x y, inducedLengthEdist, iInf_lt_iff] at h
  obtain ⟨γ, hγ⟩ := h
  set L := eVariationOn γ univ with hL
  have hfin : L ≠ ⊤ := hγ.ne_top
  let ℓ : unitInterval → ℝ≥0∞ := fun t ↦ eVariationOn γ (univ ∩ Icc 0 t)
  have hℓ0 : ℓ 0 = 0 := eVariationOn.subsingleton _ (by simp)
  have hℓ1 : ℓ 1 = L := by
    have : univ ∩ Icc (0 : unitInterval) 1 = univ := by
      ext t
      simp [unitInterval.le_one']
    simp only [ℓ, this, hL]
  have hsurj : ∀ u ∈ Icc (0 : ℝ) 1, ∃ t : unitInterval, ℓ t = ENNReal.ofReal u * L := by
    intro u hu
    refine intermediate_value_univ 0 1 (continuous_eVariationOn_Icc γ hfin) ⟨?_, ?_⟩
    · exact hℓ0.le.trans bot_le
    · calc ENNReal.ofReal u * L ≤ 1 * L := by
            gcongr
            exact ENNReal.ofReal_le_one.2 hu.2
        _ = ℓ 1 := by rw [one_mul, hℓ1]
  -- an arclength parametrization with prescribed endpoints
  obtain ⟨τ, hτ0, hτ1, hτ⟩ : ∃ τ : ℝ → unitInterval, τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ℓ (τ u) = ENNReal.ofReal u * L := by
    choose! τ₀ hτ₀ using hsurj
    refine ⟨fun u ↦ if u = 0 then 0 else if u = 1 then 1 else τ₀ u, by simp, by simp,
      fun u hu ↦ ?_⟩
    by_cases h0 : u = 0
    · simp [h0, hℓ0]
    by_cases h1 : u = 1
    · simp [h1, hℓ1]
    · simp [h0, h1, hτ₀ u hu]
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, τ u ≤ τ v →
      edist (γ (τ u)) (γ (τ v)) ≤ r * edist u v := by
    intro u hu v hv huv
    have e := eVariationOn.Icc_add_Icc γ (s := univ) (unitInterval.nonneg' (t := τ u)) huv
      (mem_univ _)
    have h₁ : edist (γ (τ u)) (γ (τ v)) ≤ eVariationOn γ (univ ∩ Icc (τ u) (τ v)) :=
      eVariationOn.edist_le γ ⟨mem_univ _, left_mem_Icc.2 huv⟩ ⟨mem_univ _, right_mem_Icc.2 huv⟩
    have h₂ : ENNReal.ofReal v ≤ ENNReal.ofReal u + edist u v := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add hu.1 (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (u - v)])
    have h₃ : eVariationOn γ (univ ∩ Icc (τ u) (τ v)) ≤ edist u v * L := by
      refine (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal u * L)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1 ?_
      calc ENNReal.ofReal u * L + eVariationOn γ (univ ∩ Icc (τ u) (τ v))
          = ENNReal.ofReal v * L := by rw [← hτ u hu, ← hτ v hv]; exact e
        _ ≤ ENNReal.ofReal u * L + edist u v * L := by rw [← add_mul]; gcongr
    calc edist (γ (τ u)) (γ (τ v)) ≤ edist u v * L := h₁.trans h₃
      _ ≤ edist u v * r := by gcongr
      _ = r * edist u v := mul_comm _ _
  refine ⟨fun u ↦ γ (τ u), by simp [hτ0], by simp [hτ1], fun u hu v hv ↦ ?_⟩
  rcases le_total (τ u) (τ v) with h | h
  · exact key u hu v hv h
  · have := key v hv u hu h
    rwa [edist_comm, edist_comm v u] at this

end Lipschitz

variable {X : Type*} [MetricSpace X]

/-- The real-valued form of `exists_lipschitzOnWith`. -/
private theorem exists_path (hX : IsLengthSpace X) {x y : X} {r : ℝ} (h : dist x y < r) :
    ∃ f : ℝ → X, f 0 = x ∧ f 1 = y ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, dist (f u) (f v) ≤ r * |u - v| := by
  lift r to ℝ≥0 using dist_nonneg.trans h.le
  obtain ⟨f, f0, f1, hf⟩ := hX.exists_lipschitzOnWith (x := x) (y := y) (r := r) (by
    rw [edist_nndist]; exact_mod_cast h)
  exact ⟨f, f0, f1, fun u hu v hv ↦ hf.dist_le_mul u hu v hv⟩

/-- **Shortest paths in compact balls.** Let $X$ be a metric space which is a length space, and let
$x, y \in X$ and $R \in \mathbb{R}$ be such that $d(x, y) < R$ and the closed ball of radius $R$
around $x$ is compact. Then there is a geodesic segment from $x$ to $y$, that is, a map
$\gamma : \mathbb{R} \to X$ with $\gamma(0) = x$, $\gamma(d(x, y)) = y$ and
$d(\gamma(s), \gamma(t)) = |s - t|$ for all $s, t \in [0, d(x, y)]$. -/
theorem exists_isGeodesicSegment (hX : IsLengthSpace X) {x y : X} {R : ℝ}
    (hR : dist x y < R) (hK : IsCompact (closedBall x R)) : ∃ γ, IsGeodesicSegment γ x y := by
  set D := dist x y with hD
  have hD0 : 0 ≤ D := dist_nonneg
  let r : ℕ → ℝ := fun n ↦ D + (R - D) / (n + 1)
  have hr : ∀ n, D < r n := fun n ↦ by
    have : 0 < (R - D) / (n + 1) := div_pos (sub_pos.2 hR) (by positivity)
    simp only [r]
    linarith
  have hrR : ∀ n, r n ≤ R := fun n ↦ by
    have : (R - D) / (n + 1) ≤ R - D := div_le_self (sub_pos.2 hR).le (by simp)
    simp only [r]
    linarith
  have hr' : ∀ n, r (n + 1) ≤ r n := fun n ↦ by
    simp only [r]
    have := (sub_pos.2 hR).le
    gcongr
    norm_num
  -- the `r n`-Lipschitz paths from `x` to `y`, as a compact set of functions
  let A : ℕ → Set (unitInterval → X) := fun n ↦
    (univ.pi fun _ ↦ closedBall x R) ∩ ({f | f 0 = x} ∩ {f | f 1 = y} ∩
      ⋂ u, ⋂ v, {f | dist (f u) (f v) ≤ r n * |(u : ℝ) - v|})
  have hcl : ∀ n, IsClosed (A n) := by
    intro n
    refine (isClosed_set_pi fun _ _ ↦ isClosed_closedBall).inter (((isClosed_eq (by fun_prop)
      (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))).inter ?_)
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_le (by fun_prop) (by fun_prop)
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    obtain ⟨f, f0, f1, hf⟩ := hX.exists_path (hr n)
    refine ⟨fun u ↦ f u, fun u _ ↦ ?_, ⟨by simpa using f0, by simpa using f1⟩,
      mem_iInter₂.2 fun u v ↦ hf u u.2 v v.2⟩
    rw [mem_closedBall, dist_comm]
    have := hf 0 ⟨le_rfl, zero_le_one⟩ u u.2
    rw [f0, zero_sub, abs_neg, abs_of_nonneg u.2.1] at this
    refine this.trans ?_
    calc r n * u ≤ r n * 1 := by
          have := hD0.trans (hr n).le
          gcongr
          exact u.2.2
      _ ≤ R := by rw [mul_one]; exact hrR n
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n ↦ inter_subset_inter_right _ (inter_subset_inter_right _
      (iInter₂_mono fun u v f (hf : dist (f u) (f v) ≤ _) ↦ hf.trans (by gcongr; exact hr' n))))
    hne ((isCompact_univ_pi fun _ ↦ hK).of_isClosed_subset (hcl 0) inter_subset_left) hcl
  have hf' := mem_iInter.1 hf
  have f0 : f 0 = x := (hf' 0).2.1.1
  have f1 : f 1 = y := (hf' 0).2.1.2
  have hfd : ∀ u v : unitInterval, dist (f u) (f v) ≤ D * |(u : ℝ) - v| := by
    intro u v
    have lim : Tendsto (fun n : ℕ ↦ r n * |(u : ℝ) - v|) atTop
        (𝓝 ((D + 0) * |(u : ℝ) - v|)) := by
      refine Tendsto.mul_const _ (tendsto_const_nhds.add ?_)
      refine ((tendsto_const_div_atTop_nhds_zero_nat (R - D)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp
    rw [add_zero] at lim
    exact ge_of_tendsto' lim fun n ↦ mem_iInter₂.1 (hf' n).2.2 u v
  rcases hD0.eq_or_lt with h0 | hpos
  · have hxy : x = y := dist_eq_zero.1 (hD ▸ h0.symm)
    refine ⟨fun _ ↦ x, rfl, hxy, fun s hs t ht ↦ ?_⟩
    rw [← hD, ← h0] at hs ht
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_zero, abs_zero]
  -- reparametrize by the distance to `x`
  let σ : ℝ → X := fun s ↦ f (projIcc 0 1 zero_le_one (s / D))
  have hmem : ∀ s ∈ Icc 0 D, s / D ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨div_nonneg hs.1 hD0, by rw [div_le_one hpos]; exact hs.2⟩
  have hσ : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, dist (σ s) (σ t) ≤ |s - t| := by
    intro s hs t ht
    refine (hfd _ _).trans (le_of_eq ?_)
    rw [projIcc_of_mem _ (hmem s hs), projIcc_of_mem _ (hmem t ht)]
    simp only
    rw [← sub_div, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
  have σ0 : σ 0 = x := by
    simp only [σ]
    rw [zero_div, projIcc_left]
    exact f0
  have σ1 : σ D = y := by
    simp only [σ]
    rw [div_self hpos.ne', projIcc_right]
    exact f1
  have key : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 D, s ≤ t → t - s ≤ dist (σ s) (σ t) := by
    intro s hs t ht hst
    have h₁ := hσ 0 ⟨le_rfl, hD0⟩ s hs
    have h₂ := hσ t ht D ⟨hD0, le_rfl⟩
    rw [σ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h₁
    rw [σ1, abs_of_nonpos (by linarith [ht.2])] at h₂
    have := dist_triangle4 x (σ s) (σ t) y
    linarith
  refine ⟨σ, σ0, σ1, fun s hs t ht ↦ le_antisymm (hσ s hs t ht) ?_⟩
  rcases le_total s t with hst | hst
  · rw [abs_of_nonpos (by linarith)]
    linarith [key s hs t ht hst]
  · rw [abs_of_nonneg (by linarith), dist_comm]
    linarith [key t ht s hs hst]

/-- Points of a closed ball of positive radius are limits of points of the open ball. -/
private theorem exists_dist_lt_dist_lt (hX : IsLengthSpace X) {p y : X} {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) (hy : dist p y ≤ R) : ∃ z, dist p z < R ∧ dist y z < δ := by
  set δ₀ := min δ R with hδ₀
  have h0 : 0 < δ₀ := lt_min hδ hR
  have h1 : δ₀ ≤ δ := min_le_left _ _
  have h2 : δ₀ ≤ R := min_le_right _ _
  obtain ⟨f, f0, f1, hf⟩ := hX.exists_path (x := p) (y := y) (r := R + δ₀ / 2) (by linarith)
  have hr : 0 < R + δ₀ / 2 := by linarith
  set u := 1 - 3 * δ₀ / 4 / (R + δ₀ / 2) with hu
  have e : (R + δ₀ / 2) * u = R - δ₀ / 4 := by
    rw [hu]
    field_simp
    ring
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hr (not_le.1 hneg)
    linarith
  have hu1 : u ≤ 1 := by
    have : 0 ≤ 3 * δ₀ / 4 / (R + δ₀ / 2) := by positivity
    linarith
  have d₁ := hf 0 ⟨le_rfl, zero_le_one⟩ u ⟨hu0, hu1⟩
  have d₂ := hf 1 ⟨zero_le_one, le_rfl⟩ u ⟨hu0, hu1⟩
  rw [f0, zero_sub, abs_neg, abs_of_nonneg hu0, e] at d₁
  rw [f1, abs_of_nonneg (by linarith), mul_sub, e, mul_one] at d₂
  exact ⟨f u, by linarith, by linarith⟩

/-- If the closed balls of radius `r < R` around `p` are compact and the unit-speed shortest paths
issuing from `p` and defined on `[0, R)` have a limit at `R`, then the closed ball of radius `R`
around `p` is compact. -/
private theorem isCompact_closedBall_of_forall_lt (hX : IsLengthSpace X) {p : X} {R : ℝ}
    (hR : 0 < R) (h : ∀ r < R, IsCompact (closedBall p r))
    (hext : ∀ σ : ℝ → X, σ 0 = p → (∀ s ∈ Ico 0 R, ∀ t ∈ Ico 0 R, dist (σ s) (σ t) = |s - t|) →
      ∃ q, Tendsto σ (𝓝[<] R) (𝓝 q)) :
    IsCompact (closedBall p R) := by
  apply IsSeqCompact.isCompact
  intro y hy
  have hy' : ∀ n : ℕ, ∃ z, dist p z < R ∧ dist (y n) z < 1 / ((n : ℝ) + 1) := fun n ↦
    hX.exists_dist_lt_dist_lt hR (by positivity) (by rw [dist_comm]; exact hy n)
  choose z hzR hyz using hy'
  have hgeo : ∀ n, ∃ γ, IsGeodesicSegment γ p (z n) := fun n ↦
    hX.exists_isGeodesicSegment (R := (dist p (z n) + R) / 2) (by linarith [hzR n])
      (h _ (by linarith [hzR n]))
  choose γ hγ using hgeo
  -- the segments, made constant after they reach `z n`
  let τ : ℕ → ℝ → X := fun n t ↦ γ n (min t (dist p (z n)))
  have hτ : ∀ n, ∀ s ∈ Ico 0 R, ∀ t ∈ Ico 0 R,
      dist (τ n s) (τ n t) = |min s (dist p (z n)) - min t (dist p (z n))| := fun n s hs t ht ↦
    (hγ n).2.2 _ ⟨le_min hs.1 dist_nonneg, min_le_right _ _⟩ _
      ⟨le_min ht.1 dist_nonneg, min_le_right _ _⟩
  have hτ0 : ∀ n, τ n 0 = p := fun n ↦ by
    simp only [τ]
    rw [min_eq_left dist_nonneg]
    exact (hγ n).1
  have hτz : ∀ n, ∀ t ∈ Ico 0 R, dist (τ n t) (z n) = dist p (z n) - min t (dist p (z n)) :=
    fun n t ht ↦ (hγ n).dist_right (le_min ht.1 dist_nonneg) (min_le_right _ _)
  -- their limit along an ultrafilter
  set 𝓥 := hyperfilter ℕ
  have hzero : (0 : ℝ) ∈ Ico 0 R := ⟨le_rfl, hR⟩
  have hlim : ∀ t, ∃ q, t ∈ Ico 0 R → Tendsto (fun n ↦ τ n t) 𝓥 (𝓝 q) := by
    intro t
    by_cases ht : t ∈ Ico 0 R
    · obtain ⟨q, -, hq⟩ := (h t ht.2).ultrafilter_le_nhds (𝓥.map fun n ↦ τ n t) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        refine univ_mem' fun n ↦ ?_
        rw [mem_preimage, mem_closedBall, dist_comm, ← hτ0 n, hτ n 0 hzero t ht,
          min_eq_left dist_nonneg, zero_sub, abs_neg, abs_of_nonneg (le_min ht.1 dist_nonneg)]
        exact min_le_left _ _)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨p, fun h ↦ absurd h ht⟩
  choose σ hσ using hlim
  obtain ⟨L, hL, hLlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds
    (𝓥.map fun n ↦ dist p (z n)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n ↦ ⟨dist_nonneg, (hzR n).le⟩)
  have hLlim' : Tendsto (fun n ↦ dist p (z n)) 𝓥 (𝓝 L) := hLlim
  -- the endpoints converge along the ultrafilter
  have hz : ∃ q, Tendsto z 𝓥 (𝓝 q) := by
    rcases hL.2.lt_or_eq with hlt | heq
    · obtain ⟨q, -, hq⟩ := (h ((L + R) / 2) (by linarith)).ultrafilter_le_nhds (𝓥.map z) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [hLlim'.eventually (Iio_mem_nhds (show L < (L + R) / 2 by linarith))]
          with n hn
        rw [mem_preimage, mem_closedBall, dist_comm]
        exact hn.le)
      exact ⟨q, hq⟩
    · subst heq
      have hσd : ∀ s ∈ Ico 0 L, ∀ t ∈ Ico 0 L, dist (σ s) (σ t) = |s - t| := by
        intro s hs t ht
        have l₁ := (hσ s hs).dist (hσ t ht)
        have l₂ : Tendsto (fun n ↦ dist (τ n s) (τ n t)) 𝓥 (𝓝 |min s L - min t L|) := by
          refine Tendsto.congr (fun n ↦ (hτ n s hs t ht).symm) ?_
          exact ((tendsto_const_nhds.min hLlim').sub (tendsto_const_nhds.min hLlim')).abs
        rw [min_eq_left hs.2.le, min_eq_left ht.2.le] at l₂
        exact tendsto_nhds_unique l₁ l₂
      have hσ0 : σ 0 = p := tendsto_nhds_unique (hσ 0 hzero) (by
        simp only [hτ0]
        exact tendsto_const_nhds)
      obtain ⟨q, hq⟩ := hext σ hσ0 hσd
      refine ⟨q, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
      have e₁ : ∀ᶠ t in 𝓝[<] L, dist (σ t) q < ε / 4 := Metric.tendsto_nhds.1 hq _ (by positivity)
      have e₂ : ∀ᶠ t in 𝓝[<] L, L - ε / 4 < t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
      have e₃ : ∀ᶠ t in 𝓝[<] L, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds hR)
      obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (e₁.and (e₂.and (e₃.and self_mem_nhdsWithin))).exists
      have ht : t ∈ Ico 0 L := ⟨h₃.le, h₄⟩
      filter_upwards [Metric.tendsto_nhds.1 (hσ t ht) (ε / 4) (by positivity),
        hLlim'.eventually_const_lt ht.2,
        hLlim'.eventually_lt_const (show L < L + ε / 4 by linarith)] with n hn₁ hn₂ hn₃
      have := hτz n t ht
      rw [min_eq_left hn₂.le, dist_comm] at this
      have tri := dist_triangle4 (z n) (τ n t) (σ t) q
      linarith
  obtain ⟨q, hq⟩ := hz
  have hyq : Tendsto y 𝓥 (𝓝 q) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 𝓥 (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    have : Tendsto (fun n ↦ dist (z n) (y n)) 𝓥 (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by rw [dist_comm]; exact (hyz n).le) h0
    exact hq.congr_dist this
  have hcl : MapClusterPt q atTop y :=
    mapClusterPt_iff_ultrafilter.2 ⟨𝓥, Nat.hyperfilter_le_atTop, hyq⟩
  obtain ⟨φ, hφ, hφlim⟩ := hcl.tendsto_subseq
  exact ⟨q, isClosed_closedBall.mem_of_tendsto hyq (univ_mem' hy), φ, hφ, hφlim⟩

/-- If every point has a compact closed ball of positive radius, then a compact closed ball around
`p` is contained in a larger compact closed ball around `p`. -/
private theorem exists_isCompact_closedBall_add (hX : IsLengthSpace X)
    (hloc : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (p : X) {R : ℝ} (hR : 0 ≤ R)
    (hK : IsCompact (closedBall p R)) : ∃ δ, 0 < δ ∧ IsCompact (closedBall p (R + δ)) := by
  choose ρ hρ hρK using hloc
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (ρ y / 2))
    fun y _ ↦ ball_mem_nhds y (half_pos (hρ y))
  have hne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcover (mem_closedBall_self hR))
    exact ⟨y, hy⟩
  set δ := t.inf' hne fun y ↦ ρ y / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun y _ ↦ half_pos (hρ y)
  refine ⟨δ / 2, half_pos hδ, (t.isCompact_biUnion fun y _ ↦ hρK y).of_isClosed_subset
    isClosed_closedBall fun z hz ↦ ?_⟩
  rw [mem_closedBall, dist_comm] at hz
  -- a point of the ball of radius `R` within `δ` of `z`
  obtain ⟨w, hw, hzw⟩ : ∃ w ∈ closedBall p R, dist z w ≤ δ := by
    have hr : 0 < R + δ := by linarith
    obtain ⟨f, f0, f1, hf⟩ := hX.exists_path (x := p) (y := z) (r := R + δ) (by linarith)
    have hu : R / (R + δ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hr]; linarith⟩
    have d₁ := hf 0 ⟨le_rfl, zero_le_one⟩ _ hu
    have d₂ := hf 1 ⟨zero_le_one, le_rfl⟩ _ hu
    rw [f0, zero_sub, abs_neg, abs_of_nonneg hu.1, mul_div_cancel₀ _ hr.ne'] at d₁
    rw [f1, abs_of_nonneg (by linarith [hu.2]), mul_sub, mul_one, mul_div_cancel₀ _ hr.ne'] at d₂
    exact ⟨_, by rw [mem_closedBall, dist_comm]; exact d₁, by linarith⟩
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hcover hw)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [mem_ball] at hwy
  rw [mem_closedBall]
  have hδy : δ ≤ ρ y / 2 := Finset.inf'_le _ hy
  linarith [dist_triangle z w y]

/-- **Compact balls from the extension of shortest paths.** Let $X$ be a metric space which is a
length space, and suppose that every point of $X$ is the center of a compact closed ball of positive
radius. Let $p \in X$ be such that for every $R > 0$ and every map $\sigma : \mathbb{R} \to X$ with
$\sigma(0) = p$ and $d(\sigma(s), \sigma(t)) = |s - t|$ for all $s, t \in [0, R)$, the limit of
$\sigma(t)$ as $t$ tends to $R$ from the left exists in $X$. Then every closed ball around $p$ is
compact.

Source: [D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry* (§2.5.2,
Theorem 2.5.28)][burago2001course] (not read; unverified). -/
theorem isCompact_closedBall (hX : IsLengthSpace X)
    (hloc : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (p : X)
    (hext : ∀ R, 0 < R → ∀ σ : ℝ → X, σ 0 = p →
      (∀ s ∈ Ico 0 R, ∀ t ∈ Ico 0 R, dist (σ s) (σ t) = |s - t|) →
      ∃ q, Tendsto σ (𝓝[<] R) (𝓝 q)) (r : ℝ) :
    IsCompact (closedBall p r) := by
  set S := {s : ℝ | IsCompact (closedBall p s)}
  obtain ⟨r₀, hr₀, hr₀K⟩ := hloc p
  have hS : S.Nonempty := ⟨r₀, hr₀K⟩
  have hunb : ¬ BddAbove S := by
    intro hbdd
    set R := sSup S
    have hR : 0 < R := hr₀.trans_le (le_csSup hbdd hr₀K)
    have hlt (s : ℝ) (hsR : s < R) : IsCompact (closedBall p s) := by
      obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hS hsR
      exact hs'.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hss'.le)
    obtain ⟨δ, hδ, hδK⟩ := hX.exists_isCompact_closedBall_add hloc p hR.le
      (hX.isCompact_closedBall_of_forall_lt hR hlt (hext R hR))
    have := le_csSup hbdd hδK
    linarith
  obtain ⟨s, hs, hrs⟩ := not_bddAbove_iff.1 hunb r
  exact hs.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs.le)

end IsLengthSpace

end Metric
