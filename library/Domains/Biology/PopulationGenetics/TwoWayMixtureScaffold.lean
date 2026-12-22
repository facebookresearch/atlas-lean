/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TreeFStatistics
public import MathlibExt.Combinatorics.SimpleGraph.TreeSegmentDistance
import MathlibExt.LinearAlgebra.AffineEvaluation

/-!
# Two-way mixtures with moving split points

Orient the path through the two distinct candidate edges from left to right. Its four endpoints
have coordinates `-u, 0, L, L+v`; the split points have coordinates `-a` and `L+b`. Thus `a,b`
are measured from the ends facing one another. Reversing the orientation of a single edge just
replaces its coordinate by its complement in that edge. Subdivide both edges at the split points
before taking root-to-vertex lineages. A scaffold reference meets this path at an outer endpoint
or on the middle segment; its remaining pendant path adds a known offset to its observation.

The existing admixed-branch identity handles the three private drift edges. Here the varying
path lengths give explicit affine fitting rows, and two distinct middle attachment coordinates
are exactly what separates their four coefficients once both outer sides are sampled.
-/

@[expose] public section

open MeasureTheory MathlibExt.Biology.PopulationGenetics.FStatistics
  MathlibExt.Biology.PopulationGenetics.TreeFStatistics
open scoped symmDiff

namespace MathlibExt.Biology.PopulationGenetics.TwoWayMixtureScaffold

/-- The projection of a scaffold reference onto the path crossing two distinct candidate edges:
`left` and `right` are the far endpoints, and `middle t` is an attachment at coordinate `t`
measured from the near end of the left edge. A geometric middle attachment has `0 ≤ t ≤ L`,
where `L` is the length between the near ends; the algebraic rows also allow arbitrary real `t`.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
these coordinates describe the paths in Figure 2A. -/
inductive ScaffoldSite where
  /-- The reference is beyond the left candidate edge.
Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099. -/
  | left
  /-- The reference attaches to the connecting segment at distance `t` from its left endpoint.
Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099. -/
  | middle (t : ℝ)
  /-- The reference is beyond the right candidate edge.
Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099. -/
  | right

/-- With outer edge lengths `u,v` and connecting length `L`, the coordinate of the projection
is `-u`, `t`, or `L+v` for a left, middle, or right reference. Defined for all real lengths.

Sources: Lipson et al. (2013), Figure 2A, doi:10.1093/molbev/mst099;
path coordinates derived here. -/
def ScaffoldSite.foot (s : ScaffoldSite) (u v L : ℝ) : ℝ :=
  match s with
  | .left => -u
  | .middle t => t
  | .right => L + v

/-- Four observable coefficients for split distances `a,b`, mixture weight `α`, mixed drift `D`
and gap `L`. Put `β = 1-α`, `s = 2α-1`, `c = α²a + β²(b+L) + D`. The first pair gives the
corrected outer observations `(c-2αa, sL+c-2βb)`; the second gives the middle slope and
intercept `(s,c)`. Defined for arbitrary real parameters; proportions have `0 ≤ α ≤ 1`.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
this change of coordinates is derived here. -/
def fitCoefficients (L α a b D : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let c := α ^ 2 * a + (1 - α) ^ 2 * (b + L) + D
  let slope := 2 * α - 1
  ((c - 2 * α * a, slope * L + c - 2 * (1 - α) * b), (slope, c))

/-- For outer lengths `u,v` and coefficients `((l,r),(s,c))`, the row is `u+l`, `s*t+c`, or
`v+r` according to the reference attachment. Add the distance from the reference to its foot
to obtain its prediction. The evaluation is defined for all real arguments.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the three explicit rows are derived here. -/
def ScaffoldSite.row (s : ScaffoldSite) (u v : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  match s with
  | .left => u + q.1.1
  | .middle t => q.2.1 * t + q.2.2
  | .right => v + q.1.2

private theorem path_eq_row (s : ScaffoldSite) {u v L α a b D h : ℝ}
    (ha : a ∈ Set.Icc 0 u) (hb : b ∈ Set.Icc 0 v) (hL : 0 ≤ L)
    (ht : ∀ t, s = .middle t → t ∈ Set.Icc 0 L) :
    α * (h + |s.foot u v L + a|) + (1 - α) * (h + |s.foot u v L - (L + b)|) -
        α * (1 - α) * (a + L + b) + D = h + s.row u v (fitCoefficients L α a b D) := by
  obtain ⟨ha₀, hau⟩ := ha
  obtain ⟨hb₀, hbv⟩ := hb
  cases s with
  | left =>
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonpos (by linarith : -u + a ≤ 0), abs_of_nonpos (by linarith : -u - (L + b) ≤ 0)]
    ring
  | middle t =>
    obtain ⟨ht₀, htL⟩ := ht t rfl
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonneg (by linarith : 0 ≤ t + a), abs_of_nonpos (by linarith : t - (L + b) ≤ 0)]
    ring
  | right =>
    simp only [ScaffoldSite.foot, ScaffoldSite.row, fitCoefficients]
    rw [abs_of_nonneg (by linarith : 0 ≤ L + v + a),
      abs_of_nonneg (by linarith : 0 ≤ L + v - (L + b))]
    ring

/-- **Squared drift from a two-way mixture to a scaffold reference.** Let a drift model on a
measure space have finitely many edges (pairwise orthogonal square-integrable increments of
second moments `M.len`). Binary edge loadings of the populations `pop i` make their squared
drift equal to `d i j`, the sum of lengths on the symmetric difference of their lineages.
Binary loadings alone do not make `d` a tree metric. On an unadmixed tree those lineages are
root paths, so `d` is path length; the four-point condition below is a separate hypothesis.
Take split points `A,B` in the subdivided scaffold and reference `X`. Three distinct
private edges `x,y,z` are absent from all scaffold lineages. The admixed population `Mx` loads
the first two split lineages extended by `x,y` with weights `α,1-α`, then traverses `z`.

For `0 ≤ a ≤ u`, `0 ≤ b ≤ v`, `0 ≤ L`, the split points on the oriented path are at `-a,L+b`;
the foot of `X` has coordinate `r = s.foot u v L` (a middle `t` lies in `[0,L]`). Assume the
scaffold path lengths satisfy the four-point condition. The outer endpoints `U,V` are distance
`u+L+v` apart, their distances to `A` are `u-a,L+v+a`, to `B` are `u+L+b,v-b`, and to `X`
are `h+(r+u),h+(L+v-r)`. These endpoint data determine the distances from the moving split
points; no distance involving the mixture is an input. Then the
squared drift is `α d(A,X) + (1-α) d(B,X) - α(1-α)d(A,B) + D`, and is also the explicit row
plus `h`. Here `D = α² len(x) + (1-α)² len(y) + len(z)`. The algebra holds for every real `α`,
including both endpoints of the proportion interval, without a positive-length assumption.

Sources: Lipson et al. (2013), “Model Assumptions and f-Statistics”, “Two-Way Admixture Fitting”
and Figure 2A, doi:10.1093/molbev/mst099; the symmetric path formula and rows are derived here. -/
theorem f2_eq_scaffoldRow {Ω E P I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype E] [DecidableEq E] (M : DriftModel μ E P) (pop : I → P) (U V A B X : I)
    {Mx : P} {x y z : E} {α u v L a b h : ℝ} (s : ScaffoldSite)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hw : M.weight Mx = α • (M.weight (pop A) + Pi.single x 1) +
      (1 - α) • (M.weight (pop B) + Pi.single y 1) + Pi.single z 1)
    (hbinary : ∀ i e, M.weight (pop i) e = 0 ∨ M.weight (pop i) e = 1)
    (hfree : ∀ i e, e ∈ ({x, y, z} : Finset E) → M.weight (pop i) e = 0)
    (ha : a ∈ Set.Icc 0 u) (hb : b ∈ Set.Icc 0 v) (hL : 0 ≤ L)
    (ht : ∀ t, s = .middle t → t ∈ Set.Icc 0 L) :
    let d := fun i j => ∑ e ∈ M.lineage (pop i) ∆ M.lineage (pop j), M.len e
    let D := mixedDrift α (M.len x) (M.len y) (M.len z)
    MathlibExt.Biology.Phylogenetics.Buneman.FourPointCondition d →
    d U V = u + L + v → d U A = u - a → d V A = L + v + a →
    d U B = u + L + b → d V B = v - b →
    d U X = h + (s.foot u v L + u) → d V X = h + (L + v - s.foot u v L) →
    f2 μ M.freq Mx (pop X) = α * d A X + (1 - α) * d B X - α * (1 - α) * d A B + D ∧
      f2 μ M.freq Mx (pop X) = h + s.row u v (fitCoefficients L α a b D) := by
  intro d D hfour hUV hUA hVA hUB hVB hUX hVX
  let N : DriftModel μ E I := { M with weight := fun i => M.weight (pop i) }
  have hd (i j : I) : f2 μ M.freq (pop i) (pop j) = d i j :=
    N.f2_eq_sum_symmDiff hbinary i j
  have hs (i j : I) : d i j = d j i := by rw [← hd, ← hd]; exact f2_comm _ _
  have hdiag (i : I) : d i i = 0 := by rw [← hd, f2_self]
  have seg {Y Z : I} {k t g : ℝ} (huY : d U Y = u + k) (hvY : d V Y = L + v - k)
      (huZ : d U Z = g + (t + u)) (hvZ : d V Z = g + (L + v - t)) : d Y Z = g + |t - k| :=
    hfour.dist_eq_height_add_abs_sub hs (hdiag Y) (l := -u) (r := L + v)
      (by linarith only [hUV]) (by linarith only [huY]) hvY (by linarith only [huZ]) hvZ
  have hA₁ : d U A = u + -a := by linarith only [hUA]
  have hA₂ : d V A = L + v - -a := by linarith only [hVA]
  have hB₁ : d U B = u + (L + b) := by linarith only [hUB]
  have hB₂ : d V B = L + v - (L + b) := by linarith only [hVB]
  have hAX := seg hA₁ hA₂ hUX hVX
  have hBX := seg hB₁ hB₂ hUX hVX
  have hAB := seg (Z := B) (t := L + b) (g := 0) hA₁ hA₂
    (by linarith only [hUB]) (by linarith only [hVB])
  rw [sub_neg_eq_add] at hAX hAB
  rw [zero_add, abs_of_nonneg (show 0 ≤ L + b + a from add_nonneg (add_nonneg hL hb.1) ha.1)]
    at hAB
  have hAB' : d A B = a + L + b := by linarith only [hAB]
  have hm := f2_admixedBranch M hxy hxz hyz hw (hfree A) (hfree B) (hfree X)
  rw [hd A X, hd B X, hd A B] at hm
  refine ⟨hm, ?_⟩
  rw [hm, hAX, hBX, hAB']
  exact path_eq_row s ha hb hL ht

/-- For any fixed split-edge lengths `u,v`, connecting length `L`, real mixture weight `α`
and reference site, the predicted row preserves affine combinations of `(a,b,D)`. This is an
identity on all real triples; imposing the split-location bounds and `D ≥ 0` restricts the
same affine rows to the constrained least-squares fitting region.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099. -/
theorem row_affine (s : ScaffoldSite) (u v L α a b D a' b' D' r : ℝ) :
    s.row u v (fitCoefficients L α ((1 - r) * a + r * a') ((1 - r) * b + r * b')
      ((1 - r) * D + r * D')) = (1 - r) * s.row u v (fitCoefficients L α a b D) +
      r * s.row u v (fitCoefficients L α a' b' D') := by
  cases s <;> dsimp [ScaffoldSite.row, fitCoefficients] <;> ring

/-- With the gap `L` fixed and `α ≠ 0,1`, equality of the four fitting coefficients for two
real parameter tuples is equivalent to equality of `α,a,b,D` separately. No individual private
drift length is recovered in place of `D`. The two exclusions matter: an absent parental
lineage has no observable split position.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting” and Figure 2A,
doi:10.1093/molbev/mst099; the coefficient inversion is derived here. -/
theorem fitCoefficients_eq_iff {L α a b D α' a' b' D' : ℝ} (hα : α ≠ 0) (hβ : 1 - α ≠ 0) :
    fitCoefficients L α a b D = fitCoefficients L α' a' b' D' ↔
      α = α' ∧ a = a' ∧ b = b' ∧ D = D' := by
  constructor
  · intro he
    have hs := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) he
    have hc := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2) he
    have hl := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1) he
    have hr := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2) he
    dsimp only [fitCoefficients] at hs hc hl hr
    have hα' : α = α' := by linarith only [hs]
    subst α'
    have ha : a = a' := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hα)
      linarith only [hl, hc]
    have hb : b = b' := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hβ)
      linarith only [hr, hc]
    subst a'; subst b'
    exact ⟨rfl, rfl, rfl, by linarith only [hc]⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- **Independent scaffold constraints.** Suppose each outer side supplies an observation, and
`position i` gives each middle reference's attachment coordinate. After removing the known
pendant and outer lengths, the data separate all four real row coefficients if and only if two
middle references attach at different coordinates. The index type may be empty. Algebraically
no bounds on its coordinates are needed; for a scaffold they belong to the connecting segment.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the slope-intercept formulation below is derived here. -/
theorem scaffoldRows_injective_iff {I : Type*} (position : I → ℝ) :
    Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((ScaffoldSite.left.row 0 0 q, ScaffoldSite.right.row 0 0 q),
        fun i => (ScaffoldSite.middle (position i)).row 0 0 q)) ↔
      ∃ i j, position i ≠ position j := by
  change Function.Injective (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((0 + q.1.1, 0 + q.1.2), fun i => q.2.1 * position i + q.2.2)) ↔ _
  simp only [zero_add, Prod.mk.eta]
  constructor
  · intro hinj
    by_contra h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, position i = c := by
      by_cases hi : Nonempty I
      · obtain ⟨i⟩ := hi
        exact ⟨position i, fun j => Classical.not_not.mp (fun hn => h ⟨j, i, hn⟩)⟩
      · exact ⟨0, fun i => (hi ⟨i⟩).elim⟩
    have he : (((0, 0), (1, -c)) : (ℝ × ℝ) × (ℝ × ℝ)) = ((0, 0), (0, 0)) := by
      apply hinj
      refine Prod.ext ?_ ?_
      · rfl
      · funext i
        simp [hc i]
    have := congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) he
    norm_num at this
  · rintro ⟨i, j, hij⟩ q q' h
    have h₁ := congrArg (fun w : (ℝ × ℝ) × (I → ℝ) => w.1) h
    have h₂ := congrArg (fun w : (ℝ × ℝ) × (I → ℝ) => w.2) h
    refine Prod.ext h₁ ?_
    apply (LinearEquiv.affineEvaluation (position i) (position j) hij).injective
    exact Prod.ext (congrFun h₂ i) (congrFun h₂ j)

/-- Admissible two-parent fits `(α,a,b,D)` have `0 < α < 1`, split positions `0 ≤ a ≤ u` and
`0 ≤ b ≤ v` on their respective edges, and mixed drift `D ≥ 0`. Pure-source endpoints are
excluded because the position on a branch with zero mixture weight is not observable.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
here identifiability is restricted to genuine two-way mixtures. -/
def admissibleFits (u v : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo 0 1 ∧ p.2.1 ∈ Set.Icc 0 u ∧ p.2.2.1 ∈ Set.Icc 0 v ∧ 0 ≤ p.2.2.2}

/-- The corrected scaffold observations of a real tuple `(α,a,b,D)` for gap `L` are its two
outer rows with known edge and pendant lengths subtracted, and its middle rows at `position i`
with pendant lengths subtracted. Every row is evaluated at `fitCoefficients L α a b D`.
No feasibility or distinctness is required to evaluate the rows.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the corrected row coordinates are derived here. -/
def scaffoldObservations {I : Type*} (L : ℝ) (position : I → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    (ℝ × ℝ) × (I → ℝ) :=
  let q := fitCoefficients L p.1 p.2.1 p.2.2.1 p.2.2.2
  ((ScaffoldSite.left.row 0 0 q, ScaffoldSite.right.row 0 0 q),
    fun i => (ScaffoldSite.middle (position i)).row 0 0 q)

private theorem not_injOn_of_constant_position {I : Type*} {u v L t : ℝ} {position : I → ℝ}
    (hu : 0 < u) (hv : 0 < v) (ht : t ∈ Set.Icc 0 L) (hc : ∀ i, position i = t) :
    ¬Set.InjOn (scaffoldObservations L position) (admissibleFits u v) := by
  intro hinj
  -- Start at the midpoints. A small change of mixture fraction leaves room on both edges.
  let A := u / 2
  let B := v / 2
  have hA : 0 < A := half_pos hu
  have hB : 0 < B := half_pos hv
  have hAt := add_pos_of_pos_of_nonneg hA ht.1
  have hBt := add_pos_of_pos_of_nonneg hB (sub_nonneg.mpr ht.2)
  obtain ⟨e, he, hsmall⟩ := exists_between (lt_min (zero_lt_one : (0 : ℝ) < 1)
    (lt_min (div_pos hA hAt) (div_pos hB hBt)))
  obtain ⟨he₁, hsmall⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hsmall
  have hleft := (lt_div_iff₀ hAt).mp ha
  have hright := (lt_div_iff₀ hBt).mp hb
  let g := (1 + e) / 2
  let a := A + e * (A + t)
  let b := B - e * (B + (L - t))
  have ha' : a ∈ Set.Icc 0 u := by
    constructor
    · exact (add_pos hA (mul_pos he hAt)).le
    · change u / 2 + e * (u / 2 + t) ≤ u
      change e * (u / 2 + t) < u / 2 at hleft
      linarith only [hleft]
  have hb' : b ∈ Set.Icc 0 v := by
    constructor
    · exact (sub_pos.mpr hright).le
    · have hpos := mul_pos he hBt
      change v / 2 - e * (v / 2 + (L - t)) ≤ v
      change 0 < e * (v / 2 + (L - t)) at hpos
      linarith only [hpos, hv]
  -- Shift the two mixed drifts by a common positive baseline so neither is negative.
  let K := (1 / 2 : ℝ) ^ 2 * a + (1 / 2 : ℝ) ^ 2 * (b + L)
  let K' := g ^ 2 * A + (1 - g) ^ 2 * (B + L)
  let p : ℝ × ℝ × ℝ × ℝ := (1 / 2, a, b, K' + e * t + 1)
  let q : ℝ × ℝ × ℝ × ℝ := (g, A, B, K + 1)
  have hL := le_trans ht.1 ht.2
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (sq_nonneg _) ha'.1)
    (mul_nonneg (sq_nonneg _) (add_nonneg hb'.1 hL))
  have hK' : 0 ≤ K' := add_nonneg (mul_nonneg (sq_nonneg _) hA.le)
    (mul_nonneg (sq_nonneg _) (add_nonneg hB.le hL))
  have hp : p ∈ admissibleFits u v :=
    ⟨⟨by norm_num [p], by norm_num [p]⟩, ha', hb', by
      change 0 ≤ K' + e * t + 1
      linarith only [hK', mul_nonneg he.le ht.1]⟩
  have hq : q ∈ admissibleFits u v :=
    ⟨⟨by dsimp [q, g]; linarith only [he], by dsimp [q, g]; linarith only [he₁]⟩,
      ⟨hA.le, by change u / 2 ≤ u; linarith only [hu]⟩,
      ⟨hB.le, by change v / 2 ≤ v; linarith only [hv]⟩, by change 0 ≤ K + 1; linarith only [hK]⟩
  have same : scaffoldObservations L position p = scaffoldObservations L position q := by
    refine Prod.ext ?_ ?_
    · apply Prod.ext <;> dsimp [scaffoldObservations, fitCoefficients, ScaffoldSite.row,
        p, q, K, K', g, a, b] <;> ring
    · funext i
      dsimp [scaffoldObservations, fitCoefficients, ScaffoldSite.row, p, q, K, K', g, a, b]
      rw [hc i]
      ring
  have heq := congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.1) (hinj hp hq same)
  change 1 / 2 = (1 + e) / 2 at heq
  linarith only [heq, he]

/-- **Identifiability on admissible mixture parameters.** Take distinct candidate edges of
positive lengths `u,v`, a nonnegative gap `L`, and any family of middle reference positions
in `[0,L]`, possibly empty. Observe both outer sides. The corrected observations distinguish
all tuples `(α,a,b,D)` with `0 < α < 1`, `a ∈ [0,u]`, `b ∈ [0,v]`, and `D ≥ 0` if and only if
two middle positions differ. In the converse the indistinguishable fits are genuine mixtures
inside the split bounds, not merely indistinguishable unconstrained row coefficients.

Sources: Lipson et al. (2013), “Two-Way Admixture Fitting”, doi:10.1093/molbev/mst099;
the admissible-parameter collision is derived here. -/
theorem scaffoldObservations_injOn_iff {I : Type*} {u v L : ℝ} (position : I → ℝ)
    (hu : 0 < u) (hv : 0 < v) (hL : 0 ≤ L) (ht : ∀ i, position i ∈ Set.Icc 0 L) :
    Set.InjOn (scaffoldObservations L position) (admissibleFits u v) ↔
      ∃ i j, position i ≠ position j := by
  constructor
  · intro hinj
    by_contra hn
    obtain ⟨t, hmem, hc⟩ : ∃ t ∈ Set.Icc 0 L, ∀ i, position i = t := by
      by_cases hi : Nonempty I
      · obtain ⟨i⟩ := hi
        exact ⟨position i, ht i, fun j => Classical.not_not.mp (fun h => hn ⟨j, i, h⟩)⟩
      · exact ⟨0, ⟨le_rfl, hL⟩, fun i => (hi ⟨i⟩).elim⟩
    exact not_injOn_of_constant_position hu hv hmem hc hinj
  · rintro h ⟨α, a, b, D⟩ hp ⟨α', a', b', D'⟩ _ he
    have hα : α ∈ Set.Ioo 0 1 := hp.1
    have hcoeff : fitCoefficients L α a b D = fitCoefficients L α' a' b' D' :=
      (scaffoldRows_injective_iff position).2 h he
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (fitCoefficients_eq_iff hα.1.ne' (sub_ne_zero.mpr hα.2.ne')).mp hcoeff
    rfl

end MathlibExt.Biology.PopulationGenetics.TwoWayMixtureScaffold
