/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.TreeMetric
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Concentration
public import MathlibExt.Probability.Statistics.LikelihoodRatioErrorSum

/-!
# A quartet test between two phylogenies

Under the Cavender–Farris–Neyman model the correlation of the spins at two leaves is
`e^{-d}`, with `d` the length of the path between them. On a quartet that one tree resolves as
`ab|cd` with an edge of length at least `ℓ`, the population quartet value
`ρ(a,b) ρ(c,d) - ρ(a,c) ρ(b,d)` is at least `e^{-(d(a,b) + d(c,d))} (1 - e^{-2ℓ})`, while for a
tree resolving the quartet as `ac|bd` it is negative. Thresholding the empirical quartet
statistic halfway between then tells the two trees apart with exponentially small error.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/- Every two distinct leaf labels of a rooted tree occur, in one of the two orders, among
its pairs of leaves. -/
theorem exists_mem_rtree_pairs {t : RTree X} {x y : X} (hx : x ∈ t.leaves.map Prod.fst)
    (hy : y ∈ t.leaves.map Prod.fst) (hxy : x ≠ y) :
    ∃ d k, (x, y, d, k) ∈ t.pairs ∨ (y, x, d, k) ∈ t.pairs := by
  induction t with
  | leaf z =>
    simp [RTree.leaves] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | node a l b r ihl ihr =>
    rw [leaves_node_map_fst, List.mem_append] at hx hy
    simp only [RTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨d, k, h | h⟩ := ihl hx hy
      · exact ⟨d, k, Or.inl (Or.inl (Or.inl h))⟩
      · exact ⟨d, k, Or.inr (Or.inl (Or.inl h))⟩
    · obtain ⟨⟨x', dx, kx⟩, hmx, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨y', dy, ky⟩, hmy, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, _, Or.inl (Or.inr ⟨_, hmx, _, hmy, rfl, rfl, rfl, rfl⟩)⟩
    · obtain ⟨⟨x', dx, kx⟩, hmx, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨y', dy, ky⟩, hmy, rfl⟩ := List.mem_map.mp hy
      exact ⟨_, _, Or.inr (Or.inr ⟨_, hmy, _, hmx, rfl, rfl, rfl, rfl⟩)⟩
    · obtain ⟨d, k, h | h⟩ := ihr hx hy
      · exact ⟨d, k, Or.inl (Or.inl (Or.inr h))⟩
      · exact ⟨d, k, Or.inr (Or.inl (Or.inr h))⟩

omit [DecidableEq X] in
/- Every two distinct leaf labels of an unrooted tree occur, in one of the two orders, among
its pairs of leaves. -/
theorem exists_mem_utree_pairs {T : UTree X} {x y : X} (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hxy : x ≠ y) : ∃ d k, (x, y, d, k) ∈ T.pairs ∨ (y, x, d, k) ∈ T.pairs := by
  rw [UTree.labels, List.mem_append] at hx hy
  simp only [UTree.pairs, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨d, k, h | h⟩ := exists_mem_rtree_pairs hx hy hxy
    · exact ⟨d, k, Or.inl (Or.inl (Or.inl h))⟩
    · exact ⟨d, k, Or.inr (Or.inl (Or.inl h))⟩
  · obtain ⟨⟨x', dx, kx⟩, hmx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨y', dy, ky⟩, hmy, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, Or.inl (Or.inr ⟨_, hmx, _, hmy, rfl, rfl, rfl, rfl⟩)⟩
  · obtain ⟨⟨x', dx, kx⟩, hmx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨y', dy, ky⟩, hmy, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, Or.inr (Or.inr ⟨_, hmy, _, hmx, rfl, rfl, rfl, rfl⟩)⟩
  · obtain ⟨d, k, h | h⟩ := exists_mem_rtree_pairs hx hy hxy
    · exact ⟨d, k, Or.inl (Or.inl (Or.inr h))⟩
    · exact ⟨d, k, Or.inr (Or.inl (Or.inr h))⟩

theorem edgeDist_self (E : List (Finset X × ℝ)) (x : X) : edgeDist E x x = 0 := by
  simp [edgeDist]

/- **Leaf correlations are exponentials of the path metric.** For an unrooted tree with
nonnegative branch lengths and distinct leaf labels, the expected product of the spins at two
leaves is `e^{-d}`, with `d` the total length of the edges that separate them. -/
theorem pmfExp_leafLaw_spin_mul_eq [Fintype X] {T : UTree X}
    (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup) {x y : X}
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) :
    pmfExp (leafLaw T) (fun s => spin (s x) * spin (s y)) =
      Real.exp (-edgeDist (utreeEdges T) x y) := by
  by_cases hxy : x = y
  · subst hxy
    simp only [spin_mul_self, edgeDist_self, neg_zero, Real.exp_zero]
    exact pmfExp_const _ _
  obtain ⟨d, k, h | h⟩ := exists_mem_utree_pairs hx hy hxy
  · rw [pmfExp_leafLaw_spin_mul T hlen hnd h, eq_edgeDist_of_mem_utree_pairs hnd h]
  · rw [show (fun s : X → Bool => spin (s x) * spin (s y)) = fun s => spin (s y) * spin (s x) from
      funext fun s => mul_comm _ _, pmfExp_leafLaw_spin_mul T hlen hnd h,
      eq_edgeDist_of_mem_utree_pairs hnd h, edgeDist_comm]

/- The population quartet value under the leaf law of a tree, in terms of its path metric. -/
theorem quartetVal_leafLaw [Fintype X] {T : UTree X} (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) {a b c d : X} (ha : a ∈ T.labels) (hb : b ∈ T.labels)
    (hc : c ∈ T.labels) (hd : d ∈ T.labels) :
    quartetVal (leafLaw T) a b c d =
      Real.exp (-edgeDist (utreeEdges T) a b) * Real.exp (-edgeDist (utreeEdges T) c d) -
        Real.exp (-edgeDist (utreeEdges T) a c) * Real.exp (-edgeDist (utreeEdges T) b d) := by
  simp only [quartetVal, pmfExp_leafLaw_spin_mul_eq hlen hnd ha hb,
    pmfExp_leafLaw_spin_mul_eq hlen hnd hc hd, pmfExp_leafLaw_spin_mul_eq hlen hnd ha hc,
    pmfExp_leafLaw_spin_mul_eq hlen hnd hb hd]

theorem utreeEdges_nonneg {T : UTree X} (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) :
    ∀ e ∈ utreeEdges T, 0 ≤ e.2 := by
  have hr : ∀ t : RTree X, (∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) → ∀ e ∈ rtreeEdges t, 0 ≤ e.2 := by
    intro t
    induction t with
    | leaf _ => simp [rtreeEdges]
    | node a l b r ihl ihr =>
      intro ht e he
      simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
      simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | he | he
      · exact ht a (Or.inl rfl)
      · exact ht b (Or.inr (Or.inl rfl))
      · exact ihl (fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))) e he
      · exact ihr (fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))) e he
  intro e he
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hlen
  simp only [utreeEdges, List.mem_cons, List.mem_append] at he
  rcases he with rfl | he | he
  · exact hlen _ (Or.inl rfl)
  · exact hr _ (fun w hw => hlen w (Or.inr (Or.inl hw))) e he
  · exact hr _ (fun w hw => hlen w (Or.inr (Or.inr hw))) e he

/- **Quartet value of a tree resolving `ab|cd`.** If an edge `e₀` of a tree with nonnegative
branch lengths and distinct leaf labels separates `{a, b}` from `{c, d}`, the population
quartet value is at least `e^{-(d(a,b) + d(c,d))} (1 - e^{-2 w(e₀)})`. -/
theorem quartetVal_ge [Fintype X] {T : UTree X} (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) {a b c d : X} (ha : a ∈ T.labels) (hb : b ∈ T.labels)
    (hc : c ∈ T.labels) (hd : d ∈ T.labels) {e₀ : Finset X × ℝ} (he₀ : e₀ ∈ utreeEdges T)
    (hsep : SepQuartet e₀.1 a b c d) :
    Real.exp (-(edgeDist (utreeEdges T) a b + edgeDist (utreeEdges T) c d)) *
        (1 - Real.exp (-2 * e₀.2)) ≤ quartetVal (leafLaw T) a b c d := by
  rw [quartetVal_leafLaw hlen hnd ha hb hc hd]
  exact corr_gap (nestedOrDisjoint_utreeEdges hnd) (utreeEdges_nonneg hlen) he₀ hsep

/- **Quartet value of a tree resolving `ac|bd`.** If an edge of positive length of a tree
with nonnegative branch lengths and distinct leaf labels separates `{a, c}` from `{b, d}`, the
population quartet value `ρ(a,b) ρ(c,d) - ρ(a,c) ρ(b,d)` is negative. -/
theorem quartetVal_neg [Fintype X] {T : UTree X} (hlen : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) {a b c d : X} (ha : a ∈ T.labels) (hb : b ∈ T.labels)
    (hc : c ∈ T.labels) (hd : d ∈ T.labels) {e₁ : Finset X × ℝ} (he₁ : e₁ ∈ utreeEdges T)
    (hpos : 0 < e₁.2) (hsep : SepQuartet e₁.1 a c b d) :
    quartetVal (leafLaw T) a b c d < 0 := by
  rw [quartetVal_leafLaw hlen hnd ha hb hc hd]
  have h := corr_gap (nestedOrDisjoint_utreeEdges hnd) (utreeEdges_nonneg hlen) he₁ hsep
  have h1 : 0 < Real.exp (-(edgeDist (utreeEdges T) a c + edgeDist (utreeEdges T) b d)) *
      (1 - Real.exp (-2 * e₁.2)) := by
    refine mul_pos (Real.exp_pos _) ?_
    have : Real.exp (-2 * e₁.2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  linarith

/- **Error of the thresholded quartet test.** If the population quartet value is at least
`γ ≥ 0` under `p₀` and at most `0` under `p₁`, the test that prefers `p₀` when the empirical
quartet statistic of `k ≥ 1` samples exceeds `γ / 2` errs under `p₀` and under `p₁` with total
probability at most `16 e^{-k γ² / 128}`. -/
theorem quartetTest_error {Y : Type*} [Fintype Y] [DecidableEq Y] (p₀ p₁ : PMF (Y → Bool))
    {a b c d : Y} {k : ℕ} (hk : 0 < k) {γ : ℝ} (hγ : 0 ≤ γ)
    (h₀ : γ ≤ quartetVal p₀ a b c d) (h₁ : quartetVal p₁ a b c d ≤ 0) :
    (Measure.pi fun _ : Fin k => p₀.toMeasure).real {ω | quartetStat ω a b c d ≤ γ / 2} +
        (Measure.pi fun _ : Fin k => p₁.toMeasure).real
          {ω | quartetStat ω a b c d ≤ γ / 2}ᶜ ≤
      16 * Real.exp (-(k : ℝ) * (γ / 8) ^ 2 / 2) := by
  have hε : (0 : ℝ) ≤ γ / 8 := by positivity
  have t₀ := quartetStat_tail p₀ a b c d hk hε
  have t₁ := quartetStat_tail p₁ a b c d hk hε
  have s₀ : {ω : Fin k → (Y → Bool) | quartetStat ω a b c d ≤ γ / 2} ⊆
      {ω | 4 * (γ / 8) ≤ |quartetStat ω a b c d - quartetVal p₀ a b c d|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have s₁ : {ω : Fin k → (Y → Bool) | quartetStat ω a b c d ≤ γ / 2}ᶜ ⊆
      {ω | 4 * (γ / 8) ≤ |quartetStat ω a b c d - quartetVal p₁ a b c d|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact le_trans (by linarith) (le_abs_self _)
  linarith [measureReal_mono (μ := Measure.pi fun _ : Fin k => p₀.toMeasure) s₀,
    measureReal_mono (μ := Measure.pi fun _ : Fin k => p₁.toMeasure) s₁]

/- **A likelihood-ratio preference is unlikely when a quartet test separates.** Under the
hypotheses of `quartetTest_error`, the `k`-sample product of `p₀` gives the event that the
product of `p₁` assigns at least as much mass as that of `p₀` probability at most
`16 e^{-k γ² / 128}`. -/
theorem pref_le_of_quartetTest {Y : Type*} [Fintype Y] [DecidableEq Y] (p₀ p₁ : PMF (Y → Bool))
    {a b c d : Y} {k : ℕ} (hk : 0 < k) {γ : ℝ} (hγ : 0 ≤ γ)
    (h₀ : γ ≤ quartetVal p₀ a b c d) (h₁ : quartetVal p₁ a b c d ≤ 0) :
    (Measure.pi fun _ : Fin k => p₀.toMeasure).real
        {ω | (Measure.pi fun _ : Fin k => p₀.toMeasure) {ω} ≤
          (Measure.pi fun _ : Fin k => p₁.toMeasure) {ω}} ≤
      16 * Real.exp (-(k : ℝ) * (γ / 8) ^ 2 / 2) :=
  (MathlibExt.Probability.Statistics.LikelihoodRatioErrorSum.measureReal_le_of_errorSum _ _
    {ω | quartetStat ω a b c d ≤ γ / 2}).trans (quartetTest_error p₀ p₁ hk hγ h₀ h₁)

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
