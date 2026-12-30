/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matching.PerfectMatching
public import MathlibExt.InformationTheory.Typical.AEP
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Convex.StdSimplex
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Maximum entropy with prescribed labelled perfect-matching marginals

The convex hull of the matching indicators is precisely the range of the mean map on laws.
On the compact finite probability simplex the mean map and entropy in nats are continuous.
Fixing the mean cuts out a closed fiber, including over the boundary of the polytope.
We optimize on this fiber and return a probability mass function on the matchings themselves.
-/

open Convexity InformationTheory

namespace EndpointMapMultigraph

variable {V E : Type*} [Fintype E]

local notation "Ω(" a "," b ")" => {M : Finset _ // IsLabelledPerfectMatching a b M}

open Classical in
/-- **Edge marginals of a perfect-matching law.** Given endpoint maps on finitely many labelled
edges and a probability law on the perfect matchings, the marginal of a label is the probability
that the selected matching contains it. Parallel edges have separate coordinates.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[§1, equation (1), p. 1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=1).
The paper assumes a finite loopless multigraph; degree-one matchings here cannot select loops.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, 23 September 2026), which we have not read; we have not checked the statement against a source. -/
@[expose] public noncomputable def matchingEdgeMarginals (a b : E → V) (p : PMF Ω(a,b)) : E → ℝ :=
  fun e => ∑ M, (p M).toReal * labelledEdgeIndicator M.val e

open Classical in
/-- **Supremal entropy at fixed matching marginals.** For endpoint maps on a finite labelled edge
set and a vector $x$, take the supremum of the entropies of all perfect-matching laws with edge
marginals $x$. Entropy is measured with natural logarithms and $0\log 0=0$. If no law has
marginals $x$, the value is $0$ by convention; it is not the entropy of a feasible law.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[§1, equation (1), p. 1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=1),
uses a maximum on the feasible polytope of a finite loopless multigraph.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, 23 September 2026), which we have not read; we have not checked the statement against a source. -/
@[expose] public noncomputable def maxMatchingEntropy (a b : E → V) (x : E → ℝ) : ℝ :=
  sSup (shannonEntropyNats '' {p | matchingEdgeMarginals a b p = x})

-- Every probability mass function on a finite type comes from a point of the real simplex.
private lemma simplex_surj {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∃ w : StdSimplex ℝ ι, w.toPMF = p := by
  let w := StdSimplex.ofWeights (fun i => (p i).toReal) (fun _ => ENNReal.toReal_nonneg)
    (by rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq p.apply_ne_top,
      p.tsum_coe, ENNReal.toReal_one])
  refine ⟨w, PMF.ext fun i => ?_⟩
  rw [StdSimplex.toPMF_apply, StdSimplex.ofWeights_weights,
    ENNReal.ofReal_toReal (p.apply_ne_top i)]

private lemma continuous_lawEntropy {ι : Type*} [Fintype ι] :
    Continuous (fun w : StdSimplex ℝ ι => shannonEntropyNats w.toPMF) := by
  simp only [shannonEntropyNats, StdSimplex.toReal_toPMF_apply]
  fun_prop

-- Passing from indicator generators to the range of the mean does not require any strict
-- positivity: a point mass maps to its own matching indicator.
open Classical in
private lemma exists_simplex_mean (a b : E → V) {x : E → ℝ}
    (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ w : StdSimplex ℝ Ω(a,b), matchingEdgeMarginals a b w.toPMF = x := by
  classical
  let z (M : Ω(a,b)) := labelledEdgeIndicator M.val
  let F := StdSimplex.affineMapMk (R := ℝ) z
  have hx' : x ∈ Set.range F := by
    rw [labelledPerfectMatchingPolytope_eq_convexHull] at hx
    apply convexHull_min (t := Set.range F) _ F.convex_range hx
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨.single ⟨M, hM⟩, StdSimplex.affineMapMk_single z _⟩
  obtain ⟨w, rfl⟩ := hx'
  refine ⟨w, ?_⟩
  ext e
  simp [F, StdSimplex.affineMapMk_apply_eq_sum_of_fintype, matchingEdgeMarginals,
    Finset.sum_apply, z]

/-- **Feasible matching marginals are precisely the perfect-matching polytope.** With finitely
many edge labels, a real vector is the marginal vector of a probability law on labelled perfect
matchings exactly when it lies in the convex hull of their indicators.

Source: M. Singh and N. K. Vishnoi, *Entropy, Optimization and Counting*,
[§2.3, Figure 1 and preceding paragraph, p. 11](https://arxiv.org/pdf/1304.8108v1#page=11),
for a finite family of indicator vectors, specialized here to labelled perfect matchings. -/
public theorem range_matchingEdgeMarginals (a b : E → V) :
    Set.range (matchingEdgeMarginals a b) = labelledPerfectMatchingPolytope a b := by
  classical
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨w, rfl⟩ := simplex_surj p
    rw [labelledPerfectMatchingPolytope_eq_convexHull]
    apply mem_convexHull_of_exists_fintype (s := {y | ∃ M, IsLabelledPerfectMatching a b M ∧
        y = labelledEdgeIndicator M}) (fun M => w.weights M)
      (fun M => labelledEdgeIndicator M.val) (fun M => w.weights_nonneg M) w.total_of_fintype
      (fun M => ⟨M.val, M.property, rfl⟩)
    ext e
    simp [matchingEdgeMarginals, Finset.sum_apply]
  · intro hx
    obtain ⟨w, hw⟩ := exists_simplex_mean a b hx
    exact ⟨w.toPMF, hw⟩

open Classical in
private lemma attained (a b : E → V) {x : E → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ p : PMF Ω(a,b), matchingEdgeMarginals a b p = x ∧
      IsGreatest (shannonEntropyNats '' {q | matchingEdgeMarginals a b q = x})
        (shannonEntropyNats p) := by
  classical
  let fiber := {w : StdSimplex ℝ Ω(a,b) | matchingEdgeMarginals a b w.toPMF = x}
  have hmean : Continuous (fun w : StdSimplex ℝ Ω(a,b) => matchingEdgeMarginals a b w.toPMF) := by
    apply continuous_pi
    intro e
    change Continuous (fun w : StdSimplex ℝ Ω(a,b) =>
      ∑ M, (w.toPMF M).toReal * labelledEdgeIndicator M.val e)
    simp_rw [StdSimplex.toReal_toPMF_apply]
    fun_prop
  have hK : IsCompact fiber := (isClosed_eq hmean continuous_const).isCompact
  obtain ⟨w, hw⟩ := exists_simplex_mean a b hx
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn ⟨w, hw⟩ continuous_lawEntropy.continuousOn
  refine ⟨v.toPMF, hv, ⟨v.toPMF, hv, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨u, rfl⟩ := simplex_surj q
  exact hmax hq

open Classical in
/-- **Maximum entropy is attained at every feasible matching marginal.** Let $x$ belong to the
perfect-matching polytope of a finite multigraph with distinct edge labels. Some law on
its perfect matchings has edge marginals $x$ and entropy equal to the supremum at $x$, with
natural logarithms and $0\log 0=0$. No edge marginal is required to be positive.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
§3, Lemma 3.1, p. 10 (not read; unverified),
attainment clause. OpenAI assumes a finite loopless multigraph; the statement without a separate
looplessness hypothesis is derived here, since only finiteness of the matching family is needed for
the compactness argument.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, 23 September 2026), which we have not read; we have not checked the statement against a source. -/
public theorem exists_matchingLaw_entropy_eq_max [_finite : Finite V] (a b : E → V)
    {x : E → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ p : PMF Ω(a,b), matchingEdgeMarginals a b p = x ∧
      shannonEntropyNats p = maxMatchingEntropy a b x := by
  obtain ⟨p, hp, hbest⟩ := attained a b hx
  exact ⟨p, hp, hbest.csSup_eq.symm⟩

/-!
## Continuity of perfect-matching entropy on the marginal polytope

Given two laws $w,v$ with the same mean, perturbations of $w$ lift to perturbations of $v$
with the same perturbed mean. For a new law $q$, take the least ratio $t=q_i/w_i$ on the
positive support of $w$. Then $q-tw+tv$ is nonnegative and normalized, has the mean of $q$,
and equals $v$ at $q=w$. This lift is continuous even at a boundary law because only the
fixed positive coordinates of $w$ occur in denominators. We combine this lower estimate with
compactness for the upper estimate; all continuity claims are relative to the marginal polytope.
-/

open Set Filter Topology

-- How much of a fixed probability vector can be subtracted from a varying one?
private lemma removable {ι : Type*} (w : StdSimplex ℝ ι) :
    ∃ t : StdSimplex ℝ ι → ℝ, Continuous t ∧ t w = 1 ∧
      ∀ q, 0 ≤ t q ∧ ∀ i, t q * w.weights i ≤ q.weights i := by
  let S := w.weights.support
  have hS : S.Nonempty := w.support_weights_nonempty
  let t (q : StdSimplex ℝ ι) := S.inf' hS (fun i => q.weights i / w.weights i)
  refine ⟨t, Continuous.finset_inf'_apply hS (fun _ _ => by fun_prop), ?_, fun q => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' hS (fun i => w.weights i / w.weights i)
    exact he.trans (div_self (Finsupp.mem_support_iff.mp hi))
  · obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_inf' hS (fun i => q.weights i / w.weights i)
    exact (div_nonneg (q.weights_nonneg i) (w.weights_nonneg i)).trans_eq he.symm
  · intro i
    by_cases hi : i ∈ S
    · exact (le_div_iff₀ (lt_of_le_of_ne (w.weights_nonneg i)
        (Finsupp.mem_support_iff.mp hi).symm)).mp (Finset.inf'_le _ hi)
    · simpa only [Finsupp.notMem_support_iff.mp hi, mul_zero] using q.weights_nonneg i

private lemma lift_weights {ι : Type*} [Finite ι] (w v : StdSimplex ℝ ι) :
    ∃ L : StdSimplex ℝ ι → StdSimplex ℝ ι, Continuous L ∧ L w = v ∧
      ∀ q, ∃ t : ℝ, ∀ i, (L q).weights i = q.weights i + t * (v.weights i - w.weights i) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨t, hcont, ht, hq⟩ := removable w
  let f (q : StdSimplex ℝ ι) (i : ι) := q.weights i + t q * (v.weights i - w.weights i)
  have pos (q i) : 0 ≤ f q i := by
    dsimp only [f]
    linarith [(hq q).2 i, mul_nonneg (hq q).1 (v.weights_nonneg i),
      mul_sub (t q) (v.weights i) (w.weights i)]
  have total (q) : ∑ i, f q i = 1 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      StdSimplex.total_of_fintype, sub_self, mul_zero, add_zero]
  let L (q : StdSimplex ℝ ι) := StdSimplex.ofWeights (f q) (pos q) (total q)
  have weight (q i) : (L q).weights i = f q i := StdSimplex.ofWeights_weights ..
  refine ⟨L, ?_, ?_, fun q => ⟨t q, weight q⟩⟩
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun q => (L q).weights i)
    simp only [weight, f]
    fun_prop
  · apply StdSimplex.ext
    ext i
    simp [weight, f, ht]

-- A closed surjection transports sublevels to the image. For lower semicontinuity it
-- suffices to dominate a continuous function attaining the value at each source point.
private lemma continuous_fiber_value {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {m : X → Y} {g : X → ℝ} {H : Y → ℝ}
    (hm : Continuous m) (hg : Continuous g)
    (best : ∀ y ∈ range m, IsGreatest (g '' {q | m q = y}) (H y))
    (lift : ∀ w v, m v = m w → ∃ L : X → X, Continuous L ∧ L w = v ∧ ∀ q, m (L q) = m q) :
    ContinuousOn H (range m) := by
  have lower : LowerSemicontinuous (H ∘ m) := by
    intro w r hr
    obtain ⟨v, hv, hval⟩ := (best _ (mem_range_self w)).1
    obtain ⟨L, hc, hL, hs⟩ := lift w v hv
    have hgt : r < (g ∘ L) w := by simpa only [Function.comp_apply, hL, hval] using hr
    apply ((hg.comp hc).continuousAt.eventually (lt_mem_nhds hgt)).mono
    intro q hq
    exact hq.trans_le ((best _ (mem_range_self q)).2 ⟨L q, hs q, rfl⟩)
  apply continuousOn_iff_lower_upperSemicontinuousOn.mpr
  constructor
  · rw [lowerSemicontinuousOn_iff_preimage_Iic]
    intro r
    refine ⟨m '' ((H ∘ m) ⁻¹' Iic r), hm.isClosedMap _ (lower.isClosed_preimage r), ?_⟩
    ext y
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩; exact ⟨mem_range_self w, w, hw, rfl⟩
    · rintro ⟨_, w, hw, rfl⟩; exact ⟨mem_range_self w, hw⟩
  · rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro r
    refine ⟨m '' (g ⁻¹' Ici r), hm.isClosedMap _ (isClosed_Ici.preimage hg), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hle⟩
      obtain ⟨v, hv, hval⟩ := (best y hy).1
      exact ⟨hy, v, show r ≤ g v from hval.symm ▸ hle, hv⟩
    · rintro ⟨hy, w, hw, rfl⟩
      exact ⟨hy, (show r ≤ g w from hw).trans ((best _ hy).2 ⟨w, rfl, rfl⟩)⟩

/-- **Continuity of maximum matching entropy on the feasible polytope.** With finitely many
labelled edges, the supremal entropy in nats of a perfect-matching law is continuous as a
function of the edge marginals, relative to their polytope. This includes boundary points.

Sources:
- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
  [Lemma 3.1, pp. 10–11](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=10),
  for full continuity on a nonempty perfect-matching polytope of a finite loopless graph.
  Here only the edge set is required to be finite. A perfect matching cannot select a loop,
  and continuity on an empty polytope is vacuous.
- S. Weis, *Continuity of the Maximum-Entropy Inference*,
  [Theorem 4.9 and Corollary 4.13, pp. 13–14](https://arxiv.org/pdf/1202.3116v2#page=13),
  on continuity of the maximizing inference when the image of a convex body is a polytope;
  the claim here is about the optimal value, not a choice of maximizing law. -/
public theorem continuousOn_maxMatchingEntropy (a b : E → V) :
    ContinuousOn (maxMatchingEntropy a b) (labelledPerfectMatchingPolytope a b) := by
  classical
  let m (w : StdSimplex ℝ Ω(a,b)) := matchingEdgeMarginals a b w.toPMF
  let g (w : StdSimplex ℝ Ω(a,b)) := shannonEntropyNats w.toPMF
  have m_apply (w : StdSimplex ℝ Ω(a,b)) (e : E) :
      m w e = ∑ i, w.weights i * labelledEdgeIndicator i.val e := by
    simp [m, matchingEdgeMarginals]
  have range_eq : range m = labelledPerfectMatchingPolytope a b := by
    rw [← range_matchingEdgeMarginals]
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w.toPMF, rfl⟩
    · rintro ⟨p, rfl⟩; obtain ⟨w, rfl⟩ := simplex_surj p; exact ⟨w, rfl⟩
  rw [← range_eq]
  apply continuous_fiber_value (m := m) (g := g) _ continuous_lawEntropy
  · intro x hx
    obtain ⟨p, hp, hbest⟩ := attained a b (range_eq ▸ hx)
    obtain ⟨w, rfl⟩ := simplex_surj p
    change IsGreatest _ (sSup _)
    rw [hbest.csSup_eq]
    exact ⟨⟨w, hp, rfl⟩, fun _ ⟨v, hv, he⟩ => hbest.2 ⟨v.toPMF, hv, he⟩⟩
  · intro w v hv
    obtain ⟨L, hc, hw, hL⟩ := lift_weights w v
    refine ⟨L, hc, hw, fun q => ?_⟩
    obtain ⟨t, ht⟩ := hL q
    ext e
    simp only [m_apply, ht, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      sub_mul, Finset.sum_sub_distrib]
    have he := congrFun hv e
    rw [m_apply, m_apply] at he
    simp [he]
  · apply continuous_pi
    intro e
    simp only [m_apply]
    fun_prop

/-- **Lower semicontinuity of perfect-matching entropy at the boundary.**
Let $G$ be a finite multigraph with labelled edges, no loops and an even number of vertices.
For a feasible marginal $x$, let $H(x)$ be the largest Shannon entropy in nats of a
perfect-matching law with marginals $x$, using $0\log 0=0$. For each feasible $x$ and
$r<H(x)$, all sufficiently nearby feasible $y$ have $r<H(y)$, including when $x$ is on the
boundary of the polytope.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[Lemma 3.1 and its lower semicontinuity argument, pp. 10–11](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=10).
Even order and looplessness specify the graph class; the continuity statement also holds for the
indicator family without those restrictions.

Sources: The only source given for this statement is OpenAI's published material (OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, 23 September 2026), which we have not read; we have not checked the statement against a source. -/
public theorem lowerSemicontinuousOn_maxMatchingEntropy [Fintype V] (a b : E → V)
    (_loopless : ∀ e, a e ≠ b e) (_even : Even (Fintype.card V)) :
    LowerSemicontinuousOn (maxMatchingEntropy a b) (labelledPerfectMatchingPolytope a b) :=
  (continuousOn_maxMatchingEntropy a b).lowerSemicontinuousOn

end EndpointMapMultigraph
