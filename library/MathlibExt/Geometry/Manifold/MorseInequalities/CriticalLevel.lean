/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.MorseInequalities.Homology
public import MathlibExt.Geometry.Manifold.MorseInequalities.RegularInterval
public import MathlibExt.Geometry.Manifold.MorseInequalities.MorseChart
public import MathlibExt.Geometry.Manifold.MorseInequalities.Handle

/-!
# Crossing a critical level

Let $f$ be a Morse function on a compact manifold $M$, and let $c \in \mathbb{R}$ and $\delta > 0$
be such that every critical point $x$ of $f$ with $f(x) \ne c$ satisfies $|f(x) - c| \ge \delta$.
Let $p_0, \dots, p_{m-1}$ be the critical points of $f$ on the level $f = c$. We prove that for
some $0 < \varepsilon < \delta$ there is an increasing chain of subsets
$Y_0 \subseteq Y_1 \subseteq \cdots \subseteq Y_m$ of $M$ with
$Y_0 = \{f \le c - \varepsilon\}$ and $Y_m \subseteq \{f \le c + \varepsilon\}$, such that the
pair $(\{f \le c + \varepsilon\}, Y_m)$ has vanishing real relative homology and each pair
$(Y_{j+1}, Y_j)$ has the real relative homology of a disk modulo its boundary sphere, the disk
having dimension the Morse index of $p_j$. This is the homological content of Milnor's theorem
on crossing a critical level, and the proof follows his.

## Strategy

* Around each $p_j$ take a Morse chart in which $f = c + \eta - \xi$, where $\xi$ and $\eta$ are
  the sums of the squares of the first $\lambda_j$ coordinates and of the remaining ones,
  $\lambda_j$ being the Morse index of $p_j$. Choose $\alpha > 0$ so small that the regions
  $\{\xi < \alpha, \eta < \alpha\}$ lie in the chart targets and their preimages around distinct
  critical points are disjoint.
* Take a smooth cutoff $\mu$ with $\mu(0) > \varepsilon$, $\mu = 0$ on $[2\varepsilon, \infty)$
  and $-1 < \mu' \le 0$, and put $F_j = f - \sum_{i < j} \mu(\xi_i + 2 \eta_i)$, each summand
  read in the chart around $p_i$ and extended by zero. Set
  $Y_j = \{F_j \le c - \varepsilon\}$.
* $F_m$ has no critical point in $F_m^{-1}[c - \varepsilon, c + \varepsilon]$: away from the
  charts it agrees with $f$, and in a chart the derivative of $\eta - \xi - \mu(\xi + 2\eta)$ in a
  suitable direction is a positive combination of $\xi$ and $\eta$. The lemma on intervals of
  regular values then shows that $(\{f \le c + \varepsilon\}, Y_m)$ is acyclic.
* $Y_{j+1} \setminus Y_j$ lies in a compact subset of the chart around $p_j$, so excision and
  transport along the chart identify $(Y_{j+1}, Y_j)$ with the model handle pair in Euclidean
  space.

## Main result

* `exists_criticalLevel_chain`: the chain of sublevel sets across a critical level.

## References

* [J. Milnor, *Morse Theory* (§3, Theorem 3.2 and Remark 3.3)][milnor1963morse]
-/

@[expose] public section

open scoped ContDiff Manifold Topology

open Filter

namespace MathlibExt.Geometry.Manifold.MorseInequalities

open MathlibExt.Geometry.MorseTheoryShared MathlibExt.Geometry.Manifold.MorseTheoryWanted

namespace CriticalLevel

-- Consequences of the cutoff properties: `μ` is antitone and `r + μ r ≥ ε` for `r ≥ 0`.
private lemma morseCutoff_props {ε : ℝ} {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ0 : ε < μ 0)
    (hμ' : ∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0) :
    Antitone μ ∧ ∀ r, 0 ≤ r → ε ≤ r + μ r := by
  have hd : Differentiable ℝ μ := hμ.differentiable (by simp)
  refine ⟨antitone_of_deriv_nonpos hd fun r => (hμ' r).2, fun r hr => ?_⟩
  have hmono : Monotone fun r => r + μ r := by
    refine monotone_of_deriv_nonneg (differentiable_id.add hd) fun r => ?_
    have hh : HasDerivAt (fun r => r + μ r) (1 + deriv μ r) r :=
      (hasDerivAt_id' r).add (hd r).hasDerivAt
    rw [hh.deriv]
    linarith [(hμ' r).1]
  have := hmono hr
  simp only [zero_add] at this
  linarith

-- In a chart, the modified function `c + η - ξ - μ(ξ + 2η)` is critical only at the origin.
private lemma eq_zero_of_hasFDerivAt_cutoff {d n : ℕ} {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hg : g =ᶠ[𝓝 y] fun w => c + (morseQuadratic d n w -
      μ (morseNeg d n w + 2 * morsePos d n w)))
    (hgd : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y) : y = 0 := by
  set a := morseNeg d n y with ha_def
  set b := morsePos d n y with hb_def
  let v : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => if (i : ℕ) < d then -y i else y i
  have hcoord : ∀ (t : ℝ) (i : Fin n), (y + t • v) i =
      if (i : ℕ) < d then (1 - t) * y i else (1 + t) * y i := by
    intro t i
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hneg : ∀ t : ℝ, morseNeg d n (y + t • v) = (1 - t) ^ 2 * a := by
    intro t
    simp only [ha_def, morseNeg, Finset.mul_sum, hcoord]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hpos : ∀ t : ℝ, morsePos d n (y + t • v) = (1 + t) ^ 2 * b := by
    intro t
    simp only [hb_def, morsePos, Finset.mul_sum, hcoord]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h1 : HasDerivAt (g ∘ fun t : ℝ => y + t • v) 0 0 := by
    have := hgd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa using this
  have hT : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
    have := hline.continuousAt.tendsto
    simpa using this
  set D := (2 * b + 2 * a) - deriv μ (a + 2 * b) * (-2 * a + 4 * b) with hD
  have h2 : HasDerivAt (fun t : ℝ => c + (((1 + t) ^ 2 * b - (1 - t) ^ 2 * a) -
      μ ((1 - t) ^ 2 * a + 2 * ((1 + t) ^ 2 * b)))) D 0 := by
    have e1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) 2 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2 using 1
      norm_num
    have e2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2 using 1
      norm_num
    have hq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 * a + 2 * ((1 + t) ^ 2 * b))
        (-2 * a + 4 * b) 0 := by
      convert (e2.mul_const a).add ((e1.mul_const b).const_mul 2) using 1
      ring
    have hμd : HasDerivAt μ (deriv μ (a + 2 * b))
        ((fun t : ℝ => (1 - t) ^ 2 * a + 2 * ((1 + t) ^ 2 * b)) 0) := by
      have : (fun t : ℝ => (1 - t) ^ 2 * a + 2 * ((1 + t) ^ 2 * b)) 0 = a + 2 * b := by
        simp
      rw [this]
      exact ((hμ.differentiable (by simp)) _).hasDerivAt
    have hcomp := hμd.comp (0 : ℝ) hq
    have hp : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * b - (1 - t) ^ 2 * a) (2 * b + 2 * a) 0 := by
      convert (e1.mul_const b).sub (e2.mul_const a) using 1
      ring
    convert (hp.sub hcomp).const_add c using 1
    funext t
    simp [Function.comp]
  have h3 : HasDerivAt (g ∘ fun t : ℝ => y + t • v) D 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hT.eventually hg] with t ht
    simp only [Function.comp_apply, ht, morseQuadratic_eq_morsePos_sub_morseNeg, hneg, hpos]
  have hD0 : D = 0 := h3.unique h1
  obtain ⟨hl, hu⟩ := hμ' (a + 2 * b)
  have ha : 0 ≤ a := morseNeg_nonneg d n y
  have hb : 0 ≤ b := morsePos_nonneg d n y
  have hsum : a * (1 + deriv μ (a + 2 * b)) + b * (1 - 2 * deriv μ (a + 2 * b)) = 0 := by
    rw [hD] at hD0
    linarith
  have hA : 0 ≤ a * (1 + deriv μ (a + 2 * b)) := mul_nonneg ha (by linarith)
  have hB : 0 ≤ b * (1 - 2 * deriv μ (a + 2 * b)) := mul_nonneg hb (by linarith)
  have ha0 : a = 0 := by
    rcases mul_eq_zero.1 (show a * (1 + deriv μ (a + 2 * b)) = 0 by linarith) with h | h
    · exact h
    · linarith
  have hb0 : b = 0 := by
    rcases mul_eq_zero.1 (show b * (1 - 2 * deriv μ (a + 2 * b)) = 0 by linarith) with h | h
    · exact h
    · linarith
  have hn : ‖y‖ ^ 2 = 0 := by
    rw [← morseNeg_add_morsePos d n y, ← ha_def, ← hb_def, ha0, hb0]
    norm_num
  simpa using hn

-- A function supported in a closed subset of a chart domain, smooth in the chart, is smooth.
private lemma contMDiff_indicator_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : OpenPartialHomeomorph M F') (he : ContMDiffOn I 𝓘(ℝ, F') ∞ e e.source)
    {ψ : F' → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set M} (hK : IsClosed K) (hKs : K ⊆ e.source)
    (hzero : ∀ x ∈ e.source, x ∉ K → ψ (e x) = 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (e.source.indicator fun x => ψ (e x)) := by
  intro x
  by_cases hx : x ∈ e.source
  · have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (e x)) x :=
      hψ.contMDiff.contMDiffAt.comp x (he.contMDiffAt (e.open_source.mem_nhds hx))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    simp [Set.indicator_of_mem hz]
  · have hxK : x ∉ K := fun h => hx (hKs h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
    by_cases hzs : z ∈ e.source
    · simp [Set.indicator_of_mem hzs, hzero z hzs hz]
    · simp [Set.indicator_of_notMem hzs]

-- At a critical point inside a chart domain, the function read in the chart has zero
-- derivative.
private lemma hasFDerivAt_comp_symm_of_critical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G) (e : OpenPartialHomeomorph M F')
    (hes : ContMDiffOn 𝓘(ℝ, F') I ∞ e.symm e.target) {x : M} (hx : x ∈ e.source)
    (hcrit : IsCriticalPoint I G x) :
    HasFDerivAt (G ∘ e.symm) (0 : F' →L[ℝ] ℝ) (e x) := by
  have hyT : e x ∈ e.target := e.map_source hx
  have hF : HasMFDerivAt I 𝓘(ℝ, ℝ) G (e.symm (e x)) 0 := by
    rw [e.left_inv hx]
    have := (hG.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have hc : mfderiv I 𝓘(ℝ, ℝ) G x = 0 := hcrit
    rwa [hc] at this
  have hs : MDifferentiableAt 𝓘(ℝ, F') I e.symm (e x) :=
    ((hes.mdifferentiableOn (by simp)) _ hyT).mdifferentiableAt
      (e.open_target.mem_nhds hyT)
  have hcomp := hF.comp (e x) hs.hasMFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hcomp
  exact hasMFDerivAt_iff_hasFDerivAt.1 hcomp

-- The main construction, given the Morse charts and disjoint neighbourhoods of the critical
-- points.
private lemma exists_chain_of_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ x, IsCriticalPoint I f x → f x ≠ c → δ ≤ |f x - c|)
    {m n : ℕ} (p : Fin m → M) (d : Fin m → ℕ) (hdn : ∀ i, d i ≤ n)
    (hp : ∀ x, IsCriticalPoint I f x → f x = c → x ∈ Set.range p)
    (e : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (e i) (e i).source)
    (hes : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (e i).symm (e i).target)
    (hpe : ∀ i, p i ∈ (e i).source) (he0 : ∀ i, e i (p i) = 0)
    (hfe : ∀ i, ∀ x ∈ (e i).source, f x = c + morseQuadratic (d i) n (e i x))
    (U : Fin m → Set M) (hUo : ∀ i, IsOpen (U i)) (hpU : ∀ i, p i ∈ U i)
    (hUd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    ∃ ε, 0 < ε ∧ ε < δ ∧ ∃ Y : ℕ → Set M, Monotone Y ∧ Y 0 = {x | f x ≤ c - ε} ∧
      Y m ⊆ {x | f x ≤ c + ε} ∧ IsAcyclicPair {x | f x ≤ c + ε} (Y m) ∧
      ∀ j : Fin m, IsHandlePair (Y ((j : ℕ) + 1)) (Y j) (d j) := by
  classical
  -- A common radius `r` such that the ball of radius `r` lies in every chart target, inside the
  -- chart image of the separating neighbourhood.
  obtain ⟨r, hr, hrT⟩ : ∃ r > 0, ∀ i, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆
      (e i).target ∩ (e i).symm ⁻¹' U i := by
    have hTo : IsOpen (⋂ i, (e i).target ∩ (e i).symm ⁻¹' U i) :=
      isOpen_iInter_of_finite fun i => (e i).isOpen_inter_preimage_symm (hUo i)
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ⋂ i, (e i).target ∩ (e i).symm ⁻¹' U i := by
      refine Set.mem_iInter.2 fun i => ⟨?_, ?_⟩
      · rw [← he0 i]
        exact (e i).map_source (hpe i)
      · rw [Set.mem_preimage, ← he0 i, (e i).left_inv (hpe i)]
        exact hpU i
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hTo 0 h0
    exact ⟨r, hr, fun i => hsub.trans (Set.iInter_subset _ i)⟩
  -- Parameters.
  set α : ℝ := r ^ 2 / 2 with hαdef
  set ε : ℝ := min (δ / 2) (r ^ 2 / 8) with hεdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεr : ε ≤ r ^ 2 / 8 := min_le_right _ _
  have hα0 : 0 < α := by positivity
  have h2εα : 2 * ε < α := by linarith
  have hεα : ε < α := by linarith
  obtain ⟨μ, hμ, hμ0, hμ2, hμnn, hμ'⟩ := exists_morseCutoff hε
  obtain ⟨hμanti, hμε⟩ := morseCutoff_props hμ hμ0 hμ'
  -- The region `{ξ < α, η < α}` lies inside the chart target.
  have hSsub : ∀ j w, morseNeg (d j) n w < α → morsePos (d j) n w < α →
      w ∈ (e j).target ∩ (e j).symm ⁻¹' U j := by
    intro j w h1 h2
    refine hrT j ?_
    rw [mem_ball_zero_iff]
    have := morseNeg_add_morsePos (d j) n w
    nlinarith [norm_nonneg w]
  have hSo : ∀ j, IsOpen {w : EuclideanSpace ℝ (Fin n) |
      morseNeg (d j) n w < α ∧ morsePos (d j) n w < α} := fun j =>
    (isOpen_lt (contDiff_morseNeg _ _).continuous continuous_const).inter
      (isOpen_lt (contDiff_morsePos _ _).continuous continuous_const)
  -- The open sets `W j`.
  obtain ⟨W, hWo, hWmem⟩ : ∃ W : Fin m → Set M, (∀ j, IsOpen (W j)) ∧ ∀ j x, x ∈ W j ↔
      x ∈ (e j).source ∧ morseNeg (d j) n (e j x) < α ∧ morsePos (d j) n (e j x) < α :=
    ⟨fun j => (e j).source ∩ (e j) ⁻¹' {w | morseNeg (d j) n w < α ∧ morsePos (d j) n w < α},
      fun j => (e j).isOpen_inter_preimage (hSo j), fun _ _ => Iff.rfl⟩
  have hWU : ∀ j x, x ∈ W j → x ∈ U j := by
    intro j x hx
    obtain ⟨hxs, h1, h2⟩ := (hWmem j x).1 hx
    have := (hSsub j _ h1 h2).2
    rwa [Set.mem_preimage, (e j).left_inv hxs] at this
  -- The compact sets `K j`.
  obtain ⟨K, hKmem⟩ : ∃ K : Fin m → Set M, ∀ j x, x ∈ K j ↔ x ∈ (e j).source ∧
      morseNeg (d j) n (e j x) + 2 * morsePos (d j) n (e j x) ≤ 2 * ε :=
    ⟨fun j => {x | x ∈ (e j).source ∧
      morseNeg (d j) n (e j x) + 2 * morsePos (d j) n (e j x) ≤ 2 * ε}, fun _ _ => Iff.rfl⟩
  have hKcsub : ∀ j w, morseNeg (d j) n w + 2 * morsePos (d j) n w ≤ 2 * ε →
      morseNeg (d j) n w < α ∧ morsePos (d j) n w < α := by
    intro j w hw
    have := morseNeg_nonneg (d j) n w
    have := morsePos_nonneg (d j) n w
    constructor <;> linarith
  have hKW : ∀ j, K j ⊆ W j := by
    intro j x hx
    obtain ⟨hxs, hq⟩ := (hKmem j x).1 hx
    exact (hWmem j x).2 ⟨hxs, hKcsub j _ hq⟩
  have hKcl : ∀ j, IsClosed (K j) := by
    intro j
    set Kc := {w : EuclideanSpace ℝ (Fin n) |
      morseNeg (d j) n w + 2 * morsePos (d j) n w ≤ 2 * ε} with hKc
    have hKcc : IsCompact Kc := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).of_isClosed_subset
        (isClosed_le ((contDiff_morseNeg _ _).continuous.add
          (continuous_const.mul (contDiff_morsePos _ _).continuous)) continuous_const) ?_
      intro w hw
      have hw' : morseNeg (d j) n w + 2 * morsePos (d j) n w ≤ 2 * ε := hw
      have h1 := morseNeg_add_morsePos (d j) n w
      have h2 := morsePos_nonneg (d j) n w
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg w]
    have hKt : Kc ⊆ (e j).target := fun w hw =>
      (hSsub j w (hKcsub j w hw).1 (hKcsub j w hw).2).1
    have hKeq : K j = (e j).symm '' Kc := by
      ext x
      rw [hKmem]
      constructor
      · rintro ⟨hxs, hq⟩
        exact ⟨e j x, hq, (e j).left_inv hxs⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(e j).map_target (hKt hw), ?_⟩
        rw [(e j).right_inv (hKt hw)]
        exact hw
    rw [hKeq]
    exact (hKcc.image_of_continuousOn ((e j).continuousOn_symm.mono hKt)).isClosed
  -- The bump functions.
  obtain ⟨g, hg⟩ : ∃ g : Fin m → M → ℝ, ∀ i, g i = (e i).source.indicator
      fun x => μ (morseNeg (d i) n (e i x) + 2 * morsePos (d i) n (e i x)) :=
    ⟨_, fun _ => rfl⟩
  have hg0 : ∀ i x, 0 ≤ g i x := by
    intro i x
    rw [hg i]
    exact Set.indicator_nonneg (fun _ _ => hμnn _) _
  have hgK : ∀ i x, x ∉ K i → g i x = 0 := by
    intro i x hx
    rw [hg i]
    by_cases hxs : x ∈ (e i).source
    · rw [Set.indicator_of_mem hxs]
      apply hμ2
      by_contra hlt
      push Not at hlt
      exact hx ((hKmem i x).2 ⟨hxs, hlt.le⟩)
    · exact Set.indicator_of_notMem hxs _
  have hgsm : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i) := by
    intro i
    rw [hg i]
    refine contMDiff_indicator_chart (e i) (he i)
      (hμ.comp ((contDiff_morseNeg _ _).add (contDiff_const.mul (contDiff_morsePos _ _))))
      (hKcl i) (fun x hx => ((hKmem i x).1 hx).1) fun x hxs hxK => ?_
    apply hμ2
    by_contra hlt
    push Not at hlt
    exact hxK ((hKmem i x).2 ⟨hxs, hlt.le⟩)
  have hgW : ∀ i j, i ≠ j → ∀ x, x ∈ W j → g i x = 0 := by
    intro i j hij x hx
    refine hgK i x fun hxK => ?_
    exact Set.disjoint_left.1 (hUd i j hij) (hWU i x (hKW i hxK)) (hWU j x hx)
  -- The modified functions.
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M → ℝ, ∀ k x,
      F k x = f x - ∑ i : Fin m, if (i : ℕ) < k then g i x else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hFanti : ∀ k l, k ≤ l → ∀ x, F l x ≤ F k x := by
    intro k l hkl x
    rw [hF, hF]
    refine sub_le_sub_left (Finset.sum_le_sum fun i _ => ?_) _
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hg0 i x
    · exact le_rfl
  have hFle : ∀ k x, F k x ≤ f x := by
    intro k x
    rw [hF]
    have : 0 ≤ ∑ i : Fin m, if (i : ℕ) < k then g i x else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hg0]
    linarith
  have hFout : ∀ k x, (¬ ∃ i, x ∈ K i) → F k x = f x := by
    intro k x hx
    rw [hF]
    push Not at hx
    rw [Finset.sum_eq_zero fun i _ => by rw [hgK i x (hx i)]; simp]
    ring
  have hFW : ∀ j k x, x ∈ W j → F k x = c + morseQuadratic (d j) n (e j x) -
      (if (j : ℕ) < k then μ (morseNeg (d j) n (e j x) + 2 * morsePos (d j) n (e j x))
        else 0) := by
    intro j k x hx
    have hxs := ((hWmem j x).1 hx).1
    rw [hF, hfe j x hxs, Finset.sum_eq_single j]
    · rw [hg j, Set.indicator_of_mem hxs]
    · intro i _ hij
      rw [hgW i j hij x hx]
      simp
    · simp
  have hFsucc : ∀ (j : Fin m) x, F ((j : ℕ) + 1) x = F j x - g j x := by
    intro j x
    rw [hF, hF]
    have : ∀ i : Fin m, (if (i : ℕ) < (j : ℕ) + 1 then g i x else 0) =
        (if (i : ℕ) < j then g i x else 0) + (if i = j then g i x else 0) := by
      intro i
      by_cases h1 : (i : ℕ) < j
      · have h2 : i ≠ j := fun h => by subst h; exact lt_irrefl _ h1
        have h3 : (i : ℕ) < (j : ℕ) + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h3 : i = j
        · subst h3
          simp
        · have h4 : ¬ (i : ℕ) < (j : ℕ) + 1 := fun h => h3 (Fin.ext (by omega))
          simp [h1, h3, h4]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have hFsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F m) := by
    have : F m = fun x => f x - ∑ i ∈ Finset.univ, g i x :=
      funext fun x => by rw [hF]; simp [Fin.is_lt]
    rw [this]
    exact hf.sub (ContMDiff.sum fun i _ => hgsm i)
  -- On `K i`, the function `f` is at most `c + ε`.
  have hfK : ∀ x, F m x ≤ c + ε → f x ≤ c + ε := by
    intro x hx
    by_cases hxK : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := hxK
      obtain ⟨hxs, hq⟩ := (hKmem i x).1 hi
      rw [hfe i x hxs, morseQuadratic_eq_morsePos_sub_morseNeg]
      have := morseNeg_nonneg (d i) n (e i x)
      have := morsePos_nonneg (d i) n (e i x)
      linarith
    · rwa [hFout m x hxK] at hx
  -- No critical point of `F m` in `F m ⁻¹ [c - ε, c + ε]`.
  have hreg : ∀ x, c - ε ≤ F m x → F m x ≤ c + ε → ¬ IsCriticalPoint I (F m) x := by
    intro x h1 h2 hcrit
    by_cases hxW : ∃ j, x ∈ W j
    · obtain ⟨j, hxj⟩ := hxW
      obtain ⟨hxs, hξ, hη⟩ := (hWmem j x).1 hxj
      have hd := hasFDerivAt_comp_symm_of_critical hFsm (e j) (hes j) hxs hcrit
      have hgev : (F m ∘ (e j).symm) =ᶠ[𝓝 (e j x)] fun w => c + (morseQuadratic (d j) n w -
          μ (morseNeg (d j) n w + 2 * morsePos (d j) n w)) := by
        filter_upwards [(hSo j).mem_nhds ⟨hξ, hη⟩] with w hw
        have hwt : w ∈ (e j).target := (hSsub j w hw.1 hw.2).1
        have hmem : (e j).symm w ∈ W j := (hWmem j _).2
          ⟨(e j).map_target hwt, by rw [(e j).right_inv hwt]; exact hw⟩
        simp only [Function.comp_apply, hFW j m _ hmem, (e j).right_inv hwt,
          j.is_lt, ite_true]
        ring
      have hy0 := eq_zero_of_hasFDerivAt_cutoff hμ hμ' hgev hd
      have := hFW j m x hxj
      rw [hy0, morseQuadratic_zero, morseNeg_zero, morsePos_zero] at this
      simp only [j.is_lt, ite_true, mul_zero, add_zero] at this
      linarith
    · have hxK : ¬ ∃ i, x ∈ K i := fun ⟨i, hi⟩ => hxW ⟨i, hKW i hi⟩
      have hev : F m =ᶠ[𝓝 x] f := by
        have hcl : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite hKcl
        have hxc : x ∈ (⋃ i, K i)ᶜ := by simpa using hxK
        filter_upwards [hcl.isOpen_compl.mem_nhds hxc] with z hz
        exact hFout m z (by simpa using hz)
      have hcf : IsCriticalPoint I f x := by
        have h := hev.symm.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
        have hc : mfderiv I 𝓘(ℝ, ℝ) (F m) x = 0 := hcrit
        change mfderiv I 𝓘(ℝ, ℝ) f x = 0
        rw [h, hc, ContinuousLinearMap.comp_zero]
      have hfx : F m x = f x := hFout m x hxK
      have hfc : f x = c := by
        by_contra hne
        have h3 := hgap x hcf hne
        have h4 : |f x - c| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      obtain ⟨i, rfl⟩ := hp x hcf hfc
      refine hxW ⟨i, (hWmem i _).2 ⟨hpe i, ?_, ?_⟩⟩
      · rw [he0 i, morseNeg_zero]
        exact hα0
      · rw [he0 i, morsePos_zero]
        exact hα0
  -- The images of the two sublevel sets under the chart.
  have himage : ∀ (j : Fin m) k, (e j) '' ({x | F k x ≤ c - ε} ∩ W j) =
      {y | morseNeg (d j) n y < α ∧ morsePos (d j) n y < α ∧
        morseQuadratic (d j) n y - (if (j : ℕ) < k then
          μ (morseNeg (d j) n y + 2 * morsePos (d j) n y) else 0) ≤ -ε} := by
    intro j k
    ext y
    constructor
    · rintro ⟨x, ⟨hxF, hxW⟩, rfl⟩
      obtain ⟨_, h1, h2⟩ := (hWmem j x).1 hxW
      have hxF' : F k x ≤ c - ε := hxF
      rw [hFW j k x hxW] at hxF'
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have hyt : y ∈ (e j).target := (hSsub j y h1 h2).1
      have hmem : (e j).symm y ∈ W j := (hWmem j _).2
        ⟨(e j).map_target hyt, by rw [(e j).right_inv hyt]; exact ⟨h1, h2⟩⟩
      refine ⟨(e j).symm y, ⟨?_, hmem⟩, (e j).right_inv hyt⟩
      change F k ((e j).symm y) ≤ c - ε
      rw [hFW j k _ hmem, (e j).right_inv hyt]
      linarith
  refine ⟨ε, hε, hεδ, fun j => {x | F (min j m) x ≤ c - ε}, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab x hx
    exact (hFanti _ _ (min_le_min_right m hab) x).trans hx
  · ext x
    simp [hF]
  · intro x hx
    have hx' : F (min m m) x ≤ c - ε := hx
    rw [min_self] at hx'
    exact hfK x (by linarith)
  · have hacyc := isAcyclicPair_sublevel_of_noCritical hFsm hreg
    have e1 : {x | F m x ≤ c + ε} = {x | f x ≤ c + ε} :=
      Set.ext fun x => ⟨hfK x, fun h => (hFle m x).trans h⟩
    simp only [min_self]
    rwa [e1] at hacyc
  · intro j
    have hjm : min (j : ℕ) m = j := min_eq_left j.is_lt.le
    have hj1m : min ((j : ℕ) + 1) m = (j : ℕ) + 1 := min_eq_left j.is_lt
    change IsHandlePair {x | F (min ((j : ℕ) + 1) m) x ≤ c - ε} {x | F (min (j : ℕ) m) x ≤ c - ε}
      (d j)
    rw [hjm, hj1m]
    have hAB : {x | F j x ≤ c - ε} ⊆ {x | F ((j : ℕ) + 1) x ≤ c - ε} :=
      fun x hx => (hFanti _ _ (Nat.le_succ _) x).trans hx
    have hBA : {x | F ((j : ℕ) + 1) x ≤ c - ε} \ {x | F j x ≤ c - ε} ⊆ K j := by
      rintro x ⟨hxB, hxA⟩
      by_contra hxK
      apply hxA
      have hxB' : F ((j : ℕ) + 1) x ≤ c - ε := hxB
      have := hFsucc j x
      rw [hgK j x hxK, sub_zero] at this
      change F j x ≤ c - ε
      linarith
    have hH := isHandlePair_morseHandle (hdn j) hε hεα hα0 hμanti hμε
    refine IsHandlePair.of_iso hH fun k => ?_
    obtain ⟨i1⟩ := nonempty_relHom_iso_inter_of_excision (hWo j) (hKcl j) (hKW j) hBA k
    have h2 := nonempty_relHom_iso_image (e j) (Set.inter_subset_inter_left _ hAB)
      (fun x hx => ((hWmem j x).1 hx.2).1) k
    rw [himage j ((j : ℕ) + 1), himage j j] at h2
    simp only [lt_add_iff_pos_right, Nat.lt_one_iff, pos_of_gt, ite_true, lt_irrefl,
      ite_false, sub_zero] at h2
    obtain ⟨i2⟩ := h2
    exact ⟨i1 ≪≫ i2⟩

end CriticalLevel

/-- **Crossing a critical level (Milnor, Theorem 3.2).** Let $f$ be a Morse function on a compact
Hausdorff smooth manifold $M$ without boundary, modelled on a finite-dimensional real vector
space, and let $c \in \mathbb{R}$, $\delta > 0$ such that every critical point $x$ of $f$ with
$f(x) \ne c$ satisfies $|f(x) - c| \ge \delta$. Let $p_0, \dots, p_{m-1}$ be the distinct critical
points of $f$ on the level $f = c$. Then there are $0 < \varepsilon < \delta$ and an increasing
sequence of subsets $Y_0 \subseteq Y_1 \subseteq \cdots$ of $M$ with
$Y_0 = \{f \le c - \varepsilon\}$ and $Y_m \subseteq \{f \le c + \varepsilon\}$, such that
$H_*(\{f \le c + \varepsilon\}, Y_m; \mathbb{R}) = 0$ and, for each $j < m$, the pair
$(Y_{j+1}, Y_j)$ has the real relative homology of $(D^{\lambda_j}, S^{\lambda_j - 1})$, where
$\lambda_j$ is the Morse index of $p_j$.

Source: [J. Milnor, *Morse Theory* (§3, Theorem 3.2 and Remark 3.3)][milnor1963morse]. -/
theorem exists_criticalLevel_chain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f) {c δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x, IsCriticalPoint I f x → f x ≠ c → δ ≤ |f x - c|)
    {m : ℕ} (p : Fin m → M) (hp_inj : Function.Injective p)
    (hp : ∀ x, (IsCriticalPoint I f x ∧ f x = c) ↔ x ∈ Set.range p) :
    ∃ ε, 0 < ε ∧ ε < δ ∧ ∃ Y : ℕ → Set M, Monotone Y ∧ Y 0 = {x | f x ≤ c - ε} ∧
      Y m ⊆ {x | f x ≤ c + ε} ∧ IsAcyclicPair {x | f x ≤ c + ε} (Y m) ∧
      ∀ j : Fin m, IsHandlePair (Y ((j : ℕ) + 1)) (Y j) (morseIndex I f (p j)) := by
  have hpc : ∀ i, IsCriticalPoint I f (p i) := fun i => ((hp (p i)).2 ⟨i, rfl⟩).1
  have hpv : ∀ i, f (p i) = c := fun i => ((hp (p i)).2 ⟨i, rfl⟩).2
  have key : ∀ i : Fin m, ∃ e : OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ e.symm e.target ∧
      p i ∈ e.source ∧ e (p i) = 0 ∧ morseIndex I f (p i) ≤ Module.finrank ℝ E ∧
      ∀ x ∈ e.source, f x = c + morseQuadratic (morseIndex I f (p i))
        (Module.finrank ℝ E) (e x) := by
    intro i
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_morseChart hf (hpc i)
    exact ⟨φ.toOpenPartialHomeomorph, φ.contMDiffOn_toFun, φ.contMDiffOn_invFun, h1, h2, h3,
      fun x hx => by rw [← hpv i]; exact h4 x hx⟩
  choose e he hes hpe he0 hdn hfe using key
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range p).t2_separation
  exact CriticalLevel.exists_chain_of_charts hf.smooth hδ hgap p (fun i => morseIndex I f (p i)) hdn
    (fun x h1 h2 => (hp x).1 ⟨h1, h2⟩) e he hes hpe he0 hfe (fun i => U (p i))
    (fun i => (hU _).2) (fun i => (hU _).1)
    (fun i j hij => hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (hp_inj.ne hij))

end MathlibExt.Geometry.Manifold.MorseInequalities
