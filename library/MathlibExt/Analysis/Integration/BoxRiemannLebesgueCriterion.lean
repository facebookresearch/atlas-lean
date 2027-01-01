/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.Oscillation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Algebra.Indicator

/-!
# Lebesgue's criterion for Riemann integrability on a box

For a box `I` in `ι → ℝ` and `f : (ι → ℝ) → ℝ`, Riemann integrability is
`BoxIntegral.Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume`: the integral sums
over tagged partitions of `I` with tags in the closed subboxes converge as the (constant) gauge
tends to zero. Mathlib proves that a function that is bounded and continuous
almost everywhere on `Box.Icc I` is integrable
(`BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt`). This file proves the converse and
its consequences, following Jiří Lebl, *Basic Analysis II*, version 6.3, §§10.4–10.5.

## Main results

* `BoxIntegral.exists_forall_abs_le_of_integrable_riemann`: a Riemann integrable function is
  bounded on `Box.Icc I`.
* `BoxIntegral.volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann`: a Riemann
  integrable function is continuous within `Box.Icc I` at almost every point of `Box.Icc I`.
* `BoxIntegral.integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero`: Lebesgue's
  criterion (Lebl, Theorem 10.4.3).
* `BoxIntegral.integrable_riemann_mul`, `BoxIntegral.integrable_riemann_max`,
  `BoxIntegral.integrable_riemann_min`, `BoxIntegral.integrable_riemann_abs`: closure properties
  (stated for Darboux integrals on closed rectangles in Lebl, Corollary 10.4.4(i)–(iii); the
  proofs are posed as exercises).
* `isClosed_setOf_le_oscillationWithin`: the points of a closed set where the oscillation is at
  least `ε` form a closed set (generalizing Lebl, Proposition 10.4.2).
* `BoxIntegral.exists_integrable_riemann_indicator_iff_volume_frontier_eq_zero`: a bounded set has
  a Riemann integrable indicator on some box exactly when its frontier is null (Lebl,
  Proposition 10.5.1).

## Implementation notes

Lebl's necessity proof uses the difference of upper and lower Darboux sums. The tagged Cauchy
argument is derived here: for a fixed `η > 0`, the Cauchy criterion gives a fine
partition on which the integral sums for two choices of tags differ by at most `ε`. Fix any
`0 < η' < η`. In each box whose interior meets `{x | η ≤ oscillationWithin f (Box.Icc I) x}`,
one can choose two tags at which the function values differ by more than `η'`. This bounds
the total volume of those boxes by `ε / η'`. The remaining points of the oscillation set lie
on the boundary of the original box or on the boundaries of partition cells; these boundaries
have measure zero.
-/

public section

open Set Filter Metric MeasureTheory Topology ENNReal

namespace BoxIntegral

variable {ι : Type*} [Fintype ι] {I : Box ι} {f g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- the closed box is contained in a union of the closed subboxes of a partition -/
private lemma exists_mem_Icc_of_isPartition {π : Prepartition I} (hπ : π.IsPartition)
    {x : ι → ℝ} (hx : x ∈ Box.Icc I) : ∃ J ∈ π, x ∈ Box.Icc J := by
  have hcl : Box.Icc I ⊆ closure (I : Set (ι → ℝ)) := by
    simp [Box.coe_eq_pi, closure_pi_set, Box.Icc_eq_pi, (I.lower_lt_upper _).ne]
  rw [← hπ.iUnion_eq, Prepartition.iUnion_def] at hcl
  change Box.Icc I ⊆ closure (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) at hcl
  rw [Finset.closure_biUnion] at hcl
  obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 (hcl hx)
  exact ⟨J, hJ, closure_minimal Box.coe_subset_Icc isClosed_Icc hxJ⟩

private lemma prod_upper_sub_lower_pos (J : Box ι) : 0 < ∏ i, (J.upper i - J.lower i) :=
  Finset.prod_pos fun i _ ↦ sub_pos.2 (J.lower_lt_upper i)

private lemma volume_Icc_box (J : Box ι) :
    volume (Box.Icc J) = ENNReal.ofReal (∏ i, (J.upper i - J.lower i)) := by
  rw [Box.Icc_def, Real.volume_Icc_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (J.lower_le_upper i)]

private lemma volume_Icc_diff_Ioo (J : Box ι) : volume (Box.Icc J \ Box.Ioo J) = 0 := by
  have hIoo : volume (Box.Ioo J) = volume (Box.Icc J) := by
    rw [Box.Icc_def, Real.volume_Icc_pi]
    exact Real.volume_pi_Ioo
  rw [measure_sdiff J.Ioo_subset_Icc
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
      (by rw [hIoo, Box.Icc_def, Real.volume_Icc_pi]; exact ENNReal.prod_ne_top fun _ _ ↦
        ENNReal.ofReal_ne_top), hIoo, tsub_self]

/-- **A prepartition with prescribed tags.** Let `π` be a prepartition of a box `I` and let `t`
assign a point to each box, with `t J ∈ Box.Icc J` for every box `J` of `π`. The tagged
prepartition `withTags π t ht` has the same boxes as `π`. It tags each box `J` of `π` with `t J`,
and every other box with the upper corner `I.upper` of `I`. -/
@[expose] noncomputable def withTags (π : Prepartition I) (t : Box ι → ι → ℝ)
    (ht : ∀ J ∈ π, t J ∈ Box.Icc J) : TaggedPrepartition I where
  toPrepartition := π
  tag J := by classical exact if J ∈ π then t J else I.upper
  tag_mem_Icc J := by
    classical
    split_ifs with h
    · exact Box.le_iff_Icc.1 (π.le_of_mem h) (ht J h)
    · exact I.upper_mem_Icc

omit [Fintype ι] in
lemma withTags_tag {π : Prepartition I} {t : Box ι → ι → ℝ}
    {ht : ∀ J ∈ π, t J ∈ Box.Icc J} {J : Box ι} (hJ : J ∈ π) : (withTags π t ht).tag J = t J := by
  classical
  simp [withTags, hJ]

private lemma integralSum_withTags (π : Prepartition I) (t : Box ι → ι → ℝ)
    (ht : ∀ J ∈ π, t J ∈ Box.Icc J) :
    integralSum f BoxAdditiveMap.volume (withTags π t ht) =
      ∑ J ∈ π.boxes, (∏ i, (J.upper i - J.lower i)) * f (t J) := by
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [withTags_tag hJ, BoxAdditiveMap.volume_apply, smul_eq_mul]

/-- The Cauchy criterion for Riemann integrability, written with a fixed partition and two
arbitrary choices of tags. -/
private lemma exists_isPartition_sum_le
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Prepartition I, π.IsPartition ∧ ∀ s t : Box ι → ι → ℝ,
      (∀ J ∈ π, s J ∈ Box.Icc J) → (∀ J ∈ π, t J ∈ Box.Icc J) →
        ∑ J ∈ π.boxes, (∏ i, (J.upper i - J.lower i)) * (f (s J) - f (t J)) ≤ ε := by
  obtain ⟨r, hr, H⟩ := (integrable_iff_cauchy_basis.1 hf) ε hε
  set δ : ℝ := (r 0 0 : ℝ) with hδdef
  have hδ : 0 < δ := (r 0 0).2
  obtain ⟨π, hπp, -, hπs, -⟩ := Box.exists_taggedPartition_isHenstock_isSubordinate_homothetic
    I (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hmem : ∀ (u : Box ι → ι → ℝ) (hu : ∀ J ∈ π.toPrepartition, u J ∈ Box.Icc J),
      IntegrationParams.Riemann.MemBaseSet I 0 (r 0) (withTags π.toPrepartition u hu) := by
    intro u hu
    refine ⟨fun J hJ y hy ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ by simp [IntegrationParams.Riemann] at h,
      fun h ↦ by simp [IntegrationParams.Riemann] at h⟩
    · rw [withTags_tag (ht := hu) (show J ∈ π.toPrepartition from hJ), hr 0 rfl (u J),
        Metric.mem_closedBall, ← hδdef]
      have h1 := hπs J hJ hy
      have h2 := hπs J hJ (hu J hJ)
      simp only [Metric.mem_closedBall] at h1 h2
      calc dist y (u J) ≤ dist y (π.tag J) + dist (u J) (π.tag J) := dist_triangle_right _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
        _ = δ := add_halves δ
    · rw [withTags_tag (ht := hu) (show J ∈ π.toPrepartition from hJ)]
      exact hu J hJ
  refine ⟨π.toPrepartition, hπp, fun s t hs ht ↦ ?_⟩
  have := H 0 0 _ _ (hmem s hs) hπp (hmem t ht) hπp
  rw [Real.dist_eq, integralSum_withTags, integralSum_withTags] at this
  calc ∑ J ∈ π.toPrepartition.boxes, (∏ i, (J.upper i - J.lower i)) * (f (s J) - f (t J))
      = (∑ J ∈ π.toPrepartition.boxes, (∏ i, (J.upper i - J.lower i)) * f (s J)) -
          ∑ J ∈ π.toPrepartition.boxes, (∏ i, (J.upper i - J.lower i)) * f (t J) := by
        rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
    _ ≤ ε := (le_abs_self _).trans this

/-- **A Riemann integrable function on a box is bounded on the closed box.** Let $\iota$ be a finite
index set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with $a_i<b_i$ for
all $i$ and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$ denote
Lebesgue measure on $\mathbb{R}^\iota$. Let $f:\mathbb{R}^\iota\to\mathbb{R}$, and suppose $f$ is
Riemann integrable on $I$: there is a real number $A$ such that for every $\varepsilon>0$ there is
$\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,f(t_J)-A\bigr|\le\varepsilon$ for every
partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar
J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm. Then there is
$C\in\mathbb{R}$ with $|f(x)|\le C$ for all $x\in\bar I$.

Source: derived here. In Lebl, Basic Analysis II, v6.3, §10.1.3 (Definition 10.1.7, p. 95), Riemann
integrability is defined only for bounded functions, through upper and lower Darboux sums. -/
theorem exists_forall_abs_le_of_integrable_riemann
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C := by
  classical
  obtain ⟨π, hπ, H⟩ := exists_isPartition_sum_le hf one_pos
  refine ⟨∑ J ∈ π.boxes, (|f J.upper| + 1 / ∏ i, (J.upper i - J.lower i)), fun x hx ↦ ?_⟩
  obtain ⟨J₀, hJ₀, hxJ₀⟩ := exists_mem_Icc_of_isPartition hπ hx
  set t : Box ι → ι → ℝ := fun J ↦ J.upper
  set s : Box ι → ι → ℝ := Function.update t J₀ x
  have ht : ∀ J ∈ π, t J ∈ Box.Icc J := fun J _ ↦ J.upper_mem_Icc
  have hs : ∀ J ∈ π, s J ∈ Box.Icc J := by
    intro J _
    by_cases h : J = J₀
    · subst h; simpa [s] using hxJ₀
    · simp only [s, Function.update_of_ne h]
      exact J.upper_mem_Icc
  have hsum : ∀ (a b : Box ι → ι → ℝ), (∀ J, J ≠ J₀ → a J = b J) →
      ∑ J ∈ π.boxes, (∏ i, (J.upper i - J.lower i)) * (f (a J) - f (b J)) =
        (∏ i, (J₀.upper i - J₀.lower i)) * (f (a J₀) - f (b J₀)) := by
    intro a b hab
    refine Finset.sum_eq_single J₀ (fun J _ hJ ↦ by simp [hab J hJ]) (fun h ↦ absurd hJ₀ h)
  have hst : ∀ J, J ≠ J₀ → s J = t J := fun J hJ ↦ by simp [s, hJ]
  have h1 := H s t hs ht
  have h2 := H t s ht hs
  rw [hsum s t hst] at h1
  rw [hsum t s fun J hJ ↦ (hst J hJ).symm] at h2
  simp only [s, Function.update_self] at h1 h2
  have hv := prod_upper_sub_lower_pos J₀
  have hdiff : |f x - f J₀.upper| ≤ 1 / ∏ i, (J₀.upper i - J₀.lower i) := by
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀' hv]; simpa [t] using h1
    · rw [le_div_iff₀' hv]; simpa [t] using h2
  calc |f x| ≤ |f J₀.upper| + |f x - f J₀.upper| := by
        have := abs_add_le (f J₀.upper) (f x - f J₀.upper)
        simpa using this
    _ ≤ |f J₀.upper| + 1 / ∏ i, (J₀.upper i - J₀.lower i) := by gcongr
    _ ≤ _ := Finset.single_le_sum (f := fun J ↦ |f J.upper| + 1 / ∏ i, (J.upper i - J.lower i))
        (fun J _ ↦ add_nonneg (abs_nonneg _) (one_div_nonneg.2 (prod_upper_sub_lower_pos J).le))
        hJ₀

/-- For a Riemann integrable function, the points of oscillation at least `η > 0` form a null
set. -/
private lemma volume_setOf_le_oscillationWithin_eq_zero
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) {η : ℝ≥0∞}
    (hη : 0 < η) : volume {x ∈ Box.Icc I | η ≤ oscillationWithin f (Box.Icc I) x} = 0 := by
  classical
  obtain ⟨η', hη'0, hη'⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' < η := by
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
    exact ⟨r, ENNReal.ofReal_pos.1 hr1, hr2⟩
  set S := {x ∈ Box.Icc I | η ≤ oscillationWithin f (Box.Icc I) x} with hSdef
  have key : ∀ ε > 0, volume S ≤ ENNReal.ofReal (ε / η') := by
    intro ε hε
    obtain ⟨π, hπ, H⟩ := exists_isPartition_sum_le hf hε
    set bad := π.boxes.filter fun J ↦ ∃ x ∈ Box.Ioo J, x ∈ S with hbaddef
    have hbad : ∀ J ∈ bad, ∃ a ∈ Box.Icc J, ∃ b ∈ Box.Icc J, η' < f a - f b := by
      intro J hJ
      obtain ⟨-, x, hxJ, hxS⟩ := Finset.mem_filter.1 hJ
      have hopen : IsOpen (Box.Ioo J) := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
      have hnhds : Box.Icc J ∈ 𝓝[Box.Icc I] x :=
        mem_nhdsWithin_of_mem_nhds (mem_of_superset (hopen.mem_nhds hxJ) J.Ioo_subset_Icc)
      have hosc : η ≤ ediam (f '' Box.Icc J) :=
        hxS.2.trans (biInf_le ediam (image_mem_map hnhds))
      by_contra! hcon
      have : ediam (f '' Box.Icc J) ≤ ENNReal.ofReal η' := by
        refine ediam_le ?_
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨hcon a ha b hb, hcon b hb a ha⟩)
      exact absurd (hosc.trans this) (not_le.2 hη')
    choose! a ha b hb hab using hbad
    set s : Box ι → ι → ℝ := fun J ↦ if J ∈ bad then a J else J.upper with hsdef
    set t : Box ι → ι → ℝ := fun J ↦ if J ∈ bad then b J else J.upper with htdef
    have hs : ∀ J ∈ π, s J ∈ Box.Icc J := fun J _ ↦ by
      by_cases h : J ∈ bad
      · simpa [s, h] using ha J h
      · simp [s, h]
    have ht : ∀ J ∈ π, t J ∈ Box.Icc J := fun J _ ↦ by
      by_cases h : J ∈ bad
      · simpa [t, h] using hb J h
      · simp [t, h]
    have hsum : ∑ J ∈ bad, (∏ i, (J.upper i - J.lower i)) * (f (a J) - f (b J)) ≤ ε := by
      calc ∑ J ∈ bad, (∏ i, (J.upper i - J.lower i)) * (f (a J) - f (b J))
          = ∑ J ∈ bad, (∏ i, (J.upper i - J.lower i)) * (f (s J) - f (t J)) :=
            Finset.sum_congr rfl fun J hJ ↦ by simp [s, t, hJ]
        _ = ∑ J ∈ π.boxes, (∏ i, (J.upper i - J.lower i)) * (f (s J) - f (t J)) :=
            Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ ↦ by simp [s, t, hJ]
        _ ≤ ε := H s t hs ht
    have hvol : ∑ J ∈ bad, (∏ i, (J.upper i - J.lower i)) ≤ ε / η' := by
      rw [le_div_iff₀ hη'0, Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun J hJ ↦ ?_) hsum
      exact mul_le_mul_of_nonneg_left (hab J hJ).le (prod_upper_sub_lower_pos J).le
    set N : Set (ι → ℝ) := (Box.Icc I \ Box.Ioo I) ∪ ⋃ J ∈ π.boxes, (Box.Icc J \ Box.Ioo J)
    have hN : volume N = 0 :=
      measure_union_null (volume_Icc_diff_Ioo I)
        ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun J _ ↦ volume_Icc_diff_Ioo J)
    have hcover : S ⊆ (⋃ J ∈ bad, Box.Icc J) ∪ N := by
      intro x hx
      by_cases hin : ∃ J ∈ π, x ∈ Box.Ioo J
      · obtain ⟨J, hJ, hxJ⟩ := hin
        exact Or.inl (mem_iUnion₂.2 ⟨J, Finset.mem_filter.2 ⟨hJ, x, hxJ, hx⟩,
          J.Ioo_subset_Icc hxJ⟩)
      · push Not at hin
        refine Or.inr ?_
        by_cases hI : x ∈ (I : Set (ι → ℝ))
        · rw [← hπ.iUnion_eq] at hI
          obtain ⟨J, hJ, hxJ⟩ := π.mem_iUnion.1 hI
          exact Or.inr (mem_iUnion₂.2 ⟨J, hJ, Box.coe_subset_Icc hxJ, hin J hJ⟩)
        · exact Or.inl ⟨hx.1, fun h ↦ hI (I.Ioo_subset_coe h)⟩
    calc volume S ≤ volume ((⋃ J ∈ bad, Box.Icc J) ∪ N) := measure_mono hcover
      _ ≤ volume (⋃ J ∈ bad, Box.Icc J) + volume N := measure_union_le _ _
      _ ≤ ∑ J ∈ bad, volume (Box.Icc J) := by
          rw [hN, add_zero]; exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (∑ J ∈ bad, ∏ i, (J.upper i - J.lower i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun J _ ↦ (prod_upper_sub_lower_pos J).le]
          exact Finset.sum_congr rfl fun J _ ↦ volume_Icc_box J
      _ ≤ ENNReal.ofReal (ε / η') := ENNReal.ofReal_le_ofReal hvol
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  rw [zero_add]
  have := key (δ * η') (mul_pos (by exact_mod_cast hδ) hη'0)
  rwa [mul_div_cancel_right₀ _ hη'0.ne', ENNReal.ofReal_coe_nnreal] at this

/-- **Riemann integrable functions are continuous within the closed box almost everywhere.**
Let $\iota$ be a finite index
set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with $a_i<b_i$ for all $i$
and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$ denote Lebesgue
measure on $\mathbb{R}^\iota$. Let $f:\mathbb{R}^\iota\to\mathbb{R}$, and suppose $f$ is Riemann
integrable on $I$: there is a real number $A$ such that for every $\varepsilon>0$ there is
$\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,f(t_J)-A\bigr|\le\varepsilon$ for every
partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar
J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm. Then the set of
points $x\in\bar I$ at which the restriction of $f$ to $\bar I$ is not continuous has Lebesgue
measure zero.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Theorem 10.4.3, p. 118, forward implication.
Lebl assumes a bounded function on a closed rectangle whose sides may be degenerate. The source
uses Darboux sums and covers null sets by countably many open rectangles. The tagged-box version
without a separate boundedness assumption is proved here. -/
theorem volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    volume {x ∈ Box.Icc I | ¬ContinuousWithinAt f (Box.Icc I) x} = 0 := by
  refine measure_mono_null (t := ⋃ n : ℕ,
      {x ∈ Box.Icc I | ((n : ℝ≥0∞))⁻¹ ≤ oscillationWithin f (Box.Icc I) x}) ?_
    (measure_iUnion_null fun n ↦ volume_setOf_le_oscillationWithin_eq_zero hf
      (ENNReal.inv_pos.2 (natCast_ne_top n)))
  rintro x ⟨hx, hc⟩
  have h0 : oscillationWithin f (Box.Icc I) x ≠ 0 :=
    fun h ↦ hc ((OscillationWithin.eq_zero_iff_continuousWithinAt f hx).1 h)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
  exact mem_iUnion.2 ⟨n, hx, hn.le⟩

/-- **Lebesgue's criterion for Riemann integrability on a box.** Let $\iota$ be a finite index set,
let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with $a_i<b_i$ for all $i$ and
closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$ denote Lebesgue measure on
$\mathbb{R}^\iota$. Let $f:\mathbb{R}^\iota\to\mathbb{R}$ be bounded on $\bar I$: there is
$C\in\mathbb{R}$ with $|f(x)|\le C$ for all $x\in\bar I$. Then the following are equivalent: (a) $f$
is Riemann integrable on $I$: there is a real number $A$ such that for every $\varepsilon>0$ there
is $\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,f(t_J)-A\bigr|\le\varepsilon$ for
every partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with
$\bar J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm; (b) the
set of points $x\in\bar I$ at which the restriction of $f$ to $\bar I$ is not continuous has
Lebesgue measure zero.

Source: Lebl, Basic Analysis II, v6.3, Theorem 10.4.3 (p. 118), stated there for closed
rectangles whose sides may be degenerate (Definition 10.1.1, p. 91), with Riemann integrability
defined through Darboux sums and null sets defined through covers by countably many open
rectangles; the box here has nondegenerate sides. -/
theorem integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
    (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C) :
    Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume ↔
      volume {x ∈ Box.Icc I | ¬ContinuousWithinAt f (Box.Icc I) x} = 0 := by
  refine ⟨volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hae : ∀ᵐ x ∂(volume.restrict (Box.Icc I)), ContinuousWithinAt f (Box.Icc I) x := by
    rw [ae_restrict_iff' (by rw [Box.Icc_def]; exact measurableSet_Icc), ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    exact hx
  exact integrable_of_bounded_and_ae_continuousWithinAt IntegrationParams.Riemann
    ⟨C, fun x hx ↦ (Real.norm_eq_abs (f x)).trans_le (hC x hx)⟩ volume hae

/-- Composition with a continuous function of two real variables preserves Riemann
integrability. -/
private lemma integrable_riemann_comp₂
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume)
    (φ : ℝ → ℝ → ℝ) (hφ : Continuous (Function.uncurry φ)) :
    Integrable I IntegrationParams.Riemann (fun x ↦ φ (f x) (g x)) BoxAdditiveMap.volume := by
  obtain ⟨Cf, hCf⟩ := exists_forall_abs_le_of_integrable_riemann hf
  obtain ⟨Cg, hCg⟩ := exists_forall_abs_le_of_integrable_riemann hg
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -Cf) (b := Cf)).prod
    (isCompact_Icc (a := -Cg) (b := Cg))).exists_bound_of_continuousOn hφ.continuousOn
  refine (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
    ⟨C, fun x hx ↦ ?_⟩).2 ?_
  · have := hC (f x, g x) ⟨abs_le.1 (hCf x hx), abs_le.1 (hCg x hx)⟩
    simpa [Real.norm_eq_abs] using this
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf)
      (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hg))
    obtain ⟨hx, hc⟩ := hx
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hcon
    exact hc (hφ.continuousAt.comp_continuousWithinAt ((hcon.1 hx).prodMk (hcon.2 hx)))

/-- **Products of Riemann integrable functions are Riemann integrable.** Let $\iota$ be a finite
index set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with $a_i<b_i$ for
all $i$ and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$ denote
Lebesgue measure on $\mathbb{R}^\iota$. Call $h:\mathbb{R}^\iota\to\mathbb{R}$ Riemann integrable on
$I$ if there is a real number $A$ such that for every $\varepsilon>0$ there is $\delta>0$ with
$\bigl|\sum_{J\in P}\operatorname{vol}(J)\,h(t_J)-A\bigr|\le\varepsilon$ for every partition $P$ of
$I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar J$ contained in
the closed ball of radius $\delta$ about $t_J$ for the maximum norm. If
$f,g:\mathbb{R}^\iota\to\mathbb{R}$ are Riemann integrable on $I$, then so is $x\mapsto f(x)\,g(x)$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Corollary 10.4.4(i), p. 121, states closure under
products and leaves the proof as an exercise. The Darboux formulation allows degenerate closed
rectangles (Definition 10.1.1, p. 91); the tagged-box form is proved here. -/
theorem integrable_riemann_mul
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x ↦ f x * g x) BoxAdditiveMap.volume :=
  integrable_riemann_comp₂ hf hg (· * ·) continuous_mul

/-- **The maximum of two Riemann integrable functions is Riemann integrable.** Let $\iota$ be a
finite index set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with
$a_i<b_i$ for all $i$ and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$
denote Lebesgue measure on $\mathbb{R}^\iota$. Call $h:\mathbb{R}^\iota\to\mathbb{R}$ Riemann
integrable on $I$ if there is a real number $A$ such that for every $\varepsilon>0$ there is
$\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,h(t_J)-A\bigr|\le\varepsilon$ for every
partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar
J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm. If
$f,g:\mathbb{R}^\iota\to\mathbb{R}$ are Riemann integrable on $I$, then so is
$x\mapsto\max\{f(x),g(x)\}$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Corollary 10.4.4(ii), p. 121, states closure under
pointwise maxima and leaves the proof as an exercise. The Darboux formulation allows degenerate
closed rectangles (Definition 10.1.1, p. 91); the tagged-box form is proved here. -/
theorem integrable_riemann_max
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x ↦ max (f x) (g x)) BoxAdditiveMap.volume :=
  integrable_riemann_comp₂ hf hg max continuous_max

/-- **The minimum of two Riemann integrable functions is Riemann integrable.** Let $\iota$ be a
finite index set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with
$a_i<b_i$ for all $i$ and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$
denote Lebesgue measure on $\mathbb{R}^\iota$. Call $h:\mathbb{R}^\iota\to\mathbb{R}$ Riemann
integrable on $I$ if there is a real number $A$ such that for every $\varepsilon>0$ there is
$\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,h(t_J)-A\bigr|\le\varepsilon$ for every
partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar
J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm. If
$f,g:\mathbb{R}^\iota\to\mathbb{R}$ are Riemann integrable on $I$, then so is
$x\mapsto\min\{f(x),g(x)\}$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Corollary 10.4.4(ii), p. 121, states closure under
pointwise minima and leaves the proof as an exercise. The Darboux formulation allows degenerate
closed rectangles (Definition 10.1.1, p. 91); the tagged-box form is proved here. -/
theorem integrable_riemann_min
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume)
    (hg : Integrable I IntegrationParams.Riemann g BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x ↦ min (f x) (g x)) BoxAdditiveMap.volume :=
  integrable_riemann_comp₂ hf hg min continuous_min

/-- **The absolute value of a Riemann integrable function is Riemann integrable.** Let $\iota$ be a
finite index set, let $I=\prod_{i\in\iota}(a_i,b_i]\subseteq\mathbb{R}^\iota$ be a box with
$a_i<b_i$ for all $i$ and closure $\bar I=\prod_{i\in\iota}[a_i,b_i]$, and let $\operatorname{vol}$
denote Lebesgue measure on $\mathbb{R}^\iota$. Call $h:\mathbb{R}^\iota\to\mathbb{R}$ Riemann
integrable on $I$ if there is a real number $A$ such that for every $\varepsilon>0$ there is
$\delta>0$ with $\bigl|\sum_{J\in P}\operatorname{vol}(J)\,h(t_J)-A\bigr|\le\varepsilon$ for every
partition $P$ of $I$ into finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar
J$ contained in the closed ball of radius $\delta$ about $t_J$ for the maximum norm. If
$f:\mathbb{R}^\iota\to\mathbb{R}$ is Riemann integrable on $I$, then so is $x\mapsto|f(x)|$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, Corollary 10.4.4(iii), p. 121, states closure under
absolute value and leaves the proof as an exercise. The Darboux formulation allows degenerate
closed rectangles (Definition 10.1.1, p. 91); the tagged-box form is proved here. -/
theorem integrable_riemann_abs
    (hf : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann (fun x ↦ |f x|) BoxAdditiveMap.volume :=
  integrable_riemann_comp₂ hf hf (fun a _ ↦ |a|) (continuous_abs.comp continuous_fst)

omit [Fintype ι] in
/-- **The points where the oscillation is at least $\varepsilon$ form a closed set.** Let $E$ be a
topological space, let $F$ be a pseudo-extended-metric space, let $D\subseteq E$ be closed, let
$f:E\to F$ and let $\varepsilon\in[0,\infty]$. For $x\in E$ let $\omega(x)\in[0,\infty]$ be the
oscillation of $f$ within $D$ at $x$: the infimum, over all open sets $U$ containing $x$, of the
diameter of $f(U\cap D)$ (the diameter of the empty set being $0$). Then $\{x\in D:\
\omega(x)\ge\varepsilon\}$ is a closed subset of $E$.

Source: Lebl, Basic Analysis II, v6.3, Proposition 10.4.2 (p. 118), stated there for a closed set
$D\subseteq\mathbb{R}^n$, a function $f:D\to\mathbb{R}$ and $\varepsilon>0$; the general form is
derived here. -/
theorem _root_.isClosed_setOf_le_oscillationWithin {E F : Type*} [TopologicalSpace E]
    [PseudoEMetricSpace F] {D : Set E} (hD : IsClosed D) (f : E → F) (ε : ℝ≥0∞) :
    IsClosed {x ∈ D | ε ≤ oscillationWithin f D x} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxD : x ∈ D
  · have hlt : oscillationWithin f D x < ε := by
      simpa [hxD] using hx
    simp only [oscillationWithin, iInf_lt_iff] at hlt
    obtain ⟨S, hS, hSε⟩ := hlt
    obtain ⟨u, hu, hxu, huS⟩ := mem_nhdsWithin.1 (Filter.mem_map.1 hS)
    refine ⟨u, fun y hyu hy ↦ ?_, hu, hxu⟩
    have : oscillationWithin f D y ≤ ediam S :=
      biInf_le ediam (Filter.mem_map.2 (mem_nhdsWithin.2 ⟨u, hu, hyu, huS⟩))
    exact absurd (hy.2.trans this) (not_le.2 hSε)
  · exact ⟨Dᶜ, fun y hy h ↦ hy h.1, hD.isOpen_compl, hxD⟩

omit [Fintype ι] in
private lemma not_continuousAt_indicator_one {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (hx : x ∈ frontier S) : ¬ContinuousAt (S.indicator fun _ ↦ (1 : ℝ)) x := by
  intro hc
  set χ := S.indicator fun _ ↦ (1 : ℝ)
  have hU : χ ⁻¹' ball (χ x) (1 / 2) ∈ 𝓝 x := hc (ball_mem_nhds _ (by norm_num))
  rw [frontier_eq_closure_inter_closure] at hx
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.1 hx.1 _ hU
  obtain ⟨z, hzU, hzS⟩ := mem_closure_iff_nhds.1 hx.2 _ hU
  have hy1 : χ y = 1 := by simp [χ, hyS]
  have hz0 : χ z = 0 := by simp [χ, show z ∉ S from hzS]
  simp only [mem_preimage, mem_ball, Real.dist_eq, hy1, hz0] at hyU hzU
  have h1 := abs_lt.1 hyU
  have h2 := abs_lt.1 hzU
  linarith

/-- **A bounded set has a Riemann integrable indicator exactly when its boundary is null.** Let
$\iota$ be a finite index set and let $S\subseteq\mathbb{R}^\iota$ be bounded, with indicator
function $\chi_S$ (equal to $1$ on $S$ and $0$ elsewhere). The following are equivalent: (a) there
is a box $I=\prod_{i\in\iota}(a_i,b_i]$ with $a_i<b_i$ for all $i$ and $S\subseteq\bar
I=\prod_{i\in\iota}[a_i,b_i]$ on which $\chi_S$ is Riemann integrable, that is, there is a real
number $A$ such that for every $\varepsilon>0$ there is $\delta>0$ with $\bigl|\sum_{J\in
P}\operatorname{vol}(J)\,\chi_S(t_J)-A\bigr|\le\varepsilon$ for every partition $P$ of $I$ into
finitely many boxes $J$ and every choice of tags $t_J\in\bar J$ with $\bar J$ contained in the
closed ball of radius $\delta$ about $t_J$ for the maximum norm, where $\operatorname{vol}$ is
Lebesgue measure; (b) the boundary $\partial S$ has Lebesgue measure zero.

Source: Lebl, Basic Analysis II, v6.3, Proposition 10.5.1 (p. 123), where (a) is the definition
of a Jordan measurable set, with Darboux sums and with closed rectangles whose sides may be
degenerate, and null sets are defined through covers by countably many open rectangles. -/
theorem exists_integrable_riemann_indicator_iff_volume_frontier_eq_zero {S : Set (ι → ℝ)}
    (hS : Bornology.IsBounded S) :
    (∃ I : Box ι, S ⊆ Box.Icc I ∧
      Integrable I IntegrationParams.Riemann (S.indicator fun _ ↦ (1 : ℝ))
        BoxAdditiveMap.volume) ↔ volume (frontier S) = 0 := by
  constructor
  · rintro ⟨I, hSI, hint⟩
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hint)
      (volume_Icc_diff_Ioo I))
    have hxI : x ∈ Box.Icc I :=
      closure_minimal hSI (by rw [Box.Icc_def]; exact isClosed_Icc) (frontier_subset_closure hx)
    by_cases hIoo : x ∈ Box.Ioo I
    · refine Or.inl ⟨hxI, fun hc ↦ not_continuousAt_indicator_one hx (hc.continuousAt ?_)⟩
      exact mem_of_superset ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hIoo)
        I.Ioo_subset_Icc
    · exact Or.inr ⟨hxI, hIoo⟩
  · intro h
    obtain ⟨r, hr⟩ := hS.subset_closedBall 0
    let I : Box ι := ⟨fun _ ↦ -(|r| + 1), fun _ ↦ |r| + 1, fun _ ↦ by linarith [abs_nonneg r]⟩
    have hSI : S ⊆ Box.Icc I := by
      intro x hx
      have hxr : ‖x‖ ≤ r := by simpa using hr hx
      rw [Box.Icc_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have := (norm_le_pi_norm x i).trans hxr
        rw [Real.norm_eq_abs] at this
        have := abs_le.1 (this.trans (le_abs_self r))
        simp only [I]
        linarith [this.1, this.2]
    refine ⟨I, hSI, (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
      ⟨1, fun x _ ↦ ?_⟩).2 ?_⟩
    · by_cases hx : x ∈ S <;> simp [hx]
    · refine measure_mono_null (fun x hx ↦ ?_) h
      by_contra hfr
      exact hx.2 (ContinuousOn.continuousAt_indicator continuousOn_const hfr).continuousWithinAt

/-- **Tagged Riemann integrability on a box implies Lebesgue integrability with the same value.**
For a box in a finite real coordinate space, if a real function is Riemann integrable with
Lebesgue volume weights and tags in the closed cells, it is Lebesgue integrable on the box
and the two integrals agree. The Lebesgue integral uses the half-open box; no regularity is
assumed outside the closed box.

Source: proved here. -/
theorem integrableOn_and_integral_eq_of_integrable_riemann {R : Box ι}
    (hf : Integrable R IntegrationParams.Riemann f BoxAdditiveMap.volume) :
    IntegrableOn f (R : Set (ι → ℝ)) volume ∧
      integral R IntegrationParams.Riemann f BoxAdditiveMap.volume = ∫ x in R, f x := by
  let C := {x | ContinuousAt f x}
  have hC : (R : Set _) ≤ᵐ[volume] C := by
    have ho : Box.Ioo R =ᵐ[volume] Box.Icc R := R.Ioo_ae_eq_Icc
    have hn := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
    have hae : ∀ᵐ x ∂volume, x ∈ Box.Icc R → ContinuousWithinAt f (Box.Icc R) x := by
      simpa only [ae_iff, Classical.not_imp] using hn
    filter_upwards [ho, hae] with x hx hcont hR
    have hcc := Box.coe_subset_Icc hR
    have hin : x ∈ Box.Ioo R := hx.mpr hcc
    have hopen : IsOpen (Box.Ioo R) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    exact (hcont hcc).continuousAt (mem_of_superset (hopen.mem_nhds hin) R.Ioo_subset_Icc)
  obtain ⟨B, hb⟩ := exists_forall_abs_le_of_integrable_riemann hf
  have hc : ContinuousOn f C := fun _ h => h.continuousWithinAt
  have hmeas := (hc.aestronglyMeasurable (measurableSet_of_continuousAt f) (μ := volume))
    |>.mono_measure (Measure.restrict_mono_ae hC)
  have hi : IntegrableOn f R := (integrableOn_const (C := B) (R.measure_coe_lt_top volume).ne).mono'
    hmeas ((ae_restrict_mem R.measurableSet_coe).mono fun x hx =>
      (Real.norm_eq_abs _).trans_le (hb x (Box.coe_subset_Icc hx)))
  exact ⟨hi, (hf.hasIntegral.mono bot_le).unique (hi.hasBoxIntegral ⊥ rfl)⟩

end BoxIntegral
