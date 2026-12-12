/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.MetricSpace.Similarity
public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

/-!
# Unit ball graphs and their realizations

For points `ρ : V → P` in a metric space, the unit ball graph `unitBallGraph ρ` joins distinct
vertices at distance at most one. A graph `G` is a `d`-dimensional unit ball graph if
`G = unitBallGraph ρ` for some `ρ : V → ℝ^d` (`IsUnitBallGraph`), and it is a minimal
non-unit-ball graph in dimension `d` if it is not one while all its proper induced subgraphs
are (`IsMinimalNonUnitBallGraph`).

## Main results

* `IsUnitBallGraph.induce`: the class of `d`-dimensional unit ball graphs is closed under
  induced subgraphs.
* `exists_pairwise_not_similar_unitBallGraph`: in a nontrivial real normed space, a
  configuration of at least three points has a sequence of configurations with the same unit
  ball graph, no two of them similar (distances proportional).
* `IsUnitBallGraph.exists_pairwise_not_similar`: a `d`-dimensional unit ball graph with
  `d ≥ 1` on at least three vertices has infinitely many unit ball realizations in `ℝ^d`
  modulo similarity.
* `isUnitBallGraph_completeBipartiteGraph_one_twelve`: `K_{1,12}` is a unit ball graph in
  `ℝ^3`.
* `not_isUnitBallGraph_completeBipartiteGraph_one_thirteen`: if every spherical code in
  `ℝ^3` at inner-product cutoff `1/2` has at most `12` points, then `K_{1,13}` is not a unit
  ball graph in `ℝ^3`.
* `isMinimalNonUnitBallGraph_completeBipartiteGraph_one_thirteen`: under the same
  hypothesis, `K_{1,13}` is a minimal non-unit-ball graph in dimension `3`.

## References

* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  Section 3, Definition 3.1, Lemma 3.3 and Lemma 3.4.
-/

@[expose] public section

open scoped InnerProductSpace

namespace MathlibExt.Geometry.UnitBall

variable {V : Type*}

/-- **Unit ball graph of a configuration.** For points `ρ : V → P` in a metric space,
`unitBallGraph ρ` is the graph on `V` in which distinct vertices `i` and `j` are adjacent
exactly when `dist (ρ i) (ρ j) ≤ 1`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3, Definition 3.1 (unit ball realisations). -/
def unitBallGraph {P : Type*} [PseudoMetricSpace P] (ρ : V → P) : SimpleGraph V where
  Adj i j := i ≠ j ∧ dist (ρ i) (ρ j) ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Adjacency in a unit ball graph.** Vertices `i` and `j` are adjacent in
`unitBallGraph ρ` exactly when they are distinct and `dist (ρ i) (ρ j) ≤ 1`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3, Definition 3.1. -/
theorem unitBallGraph_adj {P : Type*} [PseudoMetricSpace P] {ρ : V → P} {i j : V} :
    (unitBallGraph ρ).Adj i j ↔ i ≠ j ∧ dist (ρ i) (ρ j) ≤ 1 :=
  Iff.rfl

/-- **Unit ball graphs.** A graph `G` on `V` is a `d`-dimensional unit ball graph when
`G = unitBallGraph ρ` for some `ρ : V → ℝ^d`; such a `ρ` is a unit ball realization of `G`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3, Definition 3.1. -/
def IsUnitBallGraph (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ ρ : V → EuclideanSpace ℝ (Fin d), unitBallGraph ρ = G

/-- **Minimal non-unit-ball graphs.** A graph `G` on `V` is a minimal non-unit-ball graph in
dimension `d` when it is not a `d`-dimensional unit ball graph while the subgraph induced on
every set `s ≠ Set.univ` of vertices is one.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3.1 (minimal forbidden induced subgraphs of unit ball graphs). -/
def IsMinimalNonUnitBallGraph (d : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ IsUnitBallGraph d G ∧ ∀ s : Set V, s ≠ Set.univ → IsUnitBallGraph d (G.induce s)

/-- **Induced subgraphs from a partial realization.** Let `G` be a graph on `V`, `s` a set of
vertices and `ρ : V → ℝ^d`. Assume that for all distinct `x y ∈ s`, `x` and `y` are adjacent
in `G` exactly when `dist (ρ x) (ρ y) ≤ 1`. Then the subgraph of `G` induced on `s` is a
`d`-dimensional unit ball graph.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3.1 (unit ball graphs form a hereditary class). -/
theorem isUnitBallGraph_induce_of {d : ℕ} {G : SimpleGraph V} {s : Set V}
    (ρ : V → EuclideanSpace ℝ (Fin d))
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (G.Adj x y ↔ dist (ρ x) (ρ y) ≤ 1)) :
    IsUnitBallGraph d (G.induce s) := by
  refine ⟨fun x ↦ ρ x, ?_⟩
  ext x y
  rw [unitBallGraph_adj, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨hxy, hd⟩
    exact (h x x.2 y y.2 fun e ↦ hxy (Subtype.ext e)).mpr hd
  · intro hG
    have hxy : (x : V) ≠ y := G.ne_of_adj hG
    exact ⟨fun e ↦ hxy (congrArg Subtype.val e), (h x x.2 y y.2 hxy).mp hG⟩

/-- **Unit ball graphs are hereditary.** If `G` is a `d`-dimensional unit ball graph, then so
is the subgraph of `G` induced on any set `s` of vertices.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3.1 (unit ball graphs form a hereditary class). -/
theorem IsUnitBallGraph.induce {d : ℕ} {G : SimpleGraph V} (hG : IsUnitBallGraph d G)
    (s : Set V) : IsUnitBallGraph d (G.induce s) := by
  obtain ⟨ρ, rfl⟩ := hG
  exact isUnitBallGraph_induce_of ρ fun x _ y _ hxy ↦ by
    rw [unitBallGraph_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩

section Similarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unit ball realizations are not unique up to similarity.** Let `V` be a finite type with
at least three elements and `ρ : V → E` a configuration in a nontrivial real normed space.
Then there is a sequence of configurations `f k : V → E`, each with the same unit ball graph
as `ρ`, such that no two distinct terms are similar: their pairwise distances are not
proportional.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.4 and its proof (shrinking, then perturbing a realization). -/
theorem exists_pairwise_not_similar_unitBallGraph [Finite V] [Nontrivial E]
    (h3 : 3 ≤ Nat.card V) (ρ : V → E) :
    ∃ f : ℕ → V → E, (∀ k, unitBallGraph (f k) = unitBallGraph ρ) ∧
      Pairwise fun k l ↦ ¬ Similar (f k) (f l) := by
  classical
  have := Fintype.ofFinite V
  set G := unitBallGraph ρ with hGdef
  let U : Set (V → E) := {σ | ∀ i j, i ≠ j →
    (G.Adj i j → dist (σ i) (σ j) < 1) ∧ (¬ G.Adj i j → 1 < dist (σ i) (σ j))}
  have hUreal : ∀ σ ∈ U, unitBallGraph σ = G := by
    intro σ hσ
    ext i j
    rw [unitBallGraph_adj]
    constructor
    · rintro ⟨hij, hd⟩
      by_contra hn
      exact absurd hd (not_le.mpr ((hσ i j hij).2 hn))
    · intro hG
      exact ⟨G.ne_of_adj hG, ((hσ i j (G.ne_of_adj hG)).1 hG).le⟩
  have hUopen : IsOpen U := by
    have hU : U = ⋂ i, ⋂ j, {σ : V → E | i ≠ j →
        (G.Adj i j → dist (σ i) (σ j) < 1) ∧ (¬ G.Adj i j → 1 < dist (σ i) (σ j))} := by
      ext σ
      simp [U]
    rw [hU]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases hG : G.Adj i j
      · have : {σ : V → E | i ≠ j →
            (G.Adj i j → dist (σ i) (σ j) < 1) ∧ (¬ G.Adj i j → 1 < dist (σ i) (σ j))} =
            {σ | dist (σ i) (σ j) < 1} := by
          ext σ
          simp [hij, hG]
        rw [this]
        exact isOpen_lt (by fun_prop) continuous_const
      · have : {σ : V → E | i ≠ j →
            (G.Adj i j → dist (σ i) (σ j) < 1) ∧ (¬ G.Adj i j → 1 < dist (σ i) (σ j))} =
            {σ | 1 < dist (σ i) (σ j)} := by
          ext σ
          simp [hij, hG]
        rw [this]
        exact isOpen_lt continuous_const (by fun_prop)
  -- A slight shrinking of `ρ` realizes every adjacency and non-adjacency strictly.
  have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), (0 < t ∧ t < 1) ∧
      ∀ i j, i ≠ j → (G.Adj i j → t * dist (ρ i) (ρ j) < 1) ∧
        (¬ G.Adj i j → 1 < t * dist (ρ i) (ρ j)) := by
    have h0 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < t ∧ t < 1 :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    refine h0.and ?_
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
    · by_cases hG : G.Adj i j
      · filter_upwards [h0] with t ht _
        refine ⟨fun _ ↦ ?_, fun h ↦ absurd hG h⟩
        have hd : dist (ρ i) (ρ j) ≤ 1 := hG.2
        nlinarith [dist_nonneg (x := ρ i) (y := ρ j)]
      · have hd : 1 < dist (ρ i) (ρ j) := by
          rw [hGdef, unitBallGraph_adj] at hG
          push Not at hG
          exact hG hij
        have hlt : 1 / dist (ρ i) (ρ j) < 1 := by
          rw [div_lt_one (by linarith)]
          exact hd
        have h1 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), 1 / dist (ρ i) (ρ j) < t :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hlt)
        filter_upwards [h1] with t ht _
        refine ⟨fun h ↦ absurd h hG, fun _ ↦ ?_⟩
        rw [div_lt_iff₀ (by linarith)] at ht
        linarith
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := hev.exists
  let σ : V → E := fun i ↦ t • ρ i
  have hσdist : ∀ i j, dist (σ i) (σ j) = t * dist (ρ i) (ρ j) := by
    intro i j
    simp only [σ, dist_smul₀, Real.norm_of_nonneg ht0.le]
  have hσU : σ ∈ U := fun i j hij ↦ by
    rw [hσdist]
    exact ht i j hij
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen σ hσU
  -- Three distinct vertices and a unit vector.
  have h2 : 2 < Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h2
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  -- First separate `a` and `b`.
  obtain ⟨τ, hτU, hτab⟩ : ∃ τ ∈ U, τ a ≠ τ b := by
    by_cases hσab : σ a = σ b
    · refine ⟨Function.update σ b (σ b + (δ / 2) • e), hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro i
        by_cases hi : i = b
        · rw [hi, Function.update_self, dist_eq_norm, add_sub_cancel_left, norm_smul, he,
            Real.norm_of_nonneg (by positivity)]
          linarith
        · rw [Function.update_of_ne hi, dist_self]
          exact hδ
      · rw [Function.update_of_ne hab, Function.update_self, hσab]
        intro h
        have h' : (δ / 2) • e = 0 := by
          have := congrArg (· - σ b) h
          simpa using this.symm
        rcases smul_eq_zero.mp h' with h'' | h''
        · linarith
        · exact he0 h''
    · exact ⟨σ, hσU, hσab⟩
  obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hUopen τ hτU
  obtain ⟨u, hu1, hu⟩ : ∃ u : E, ‖u‖ = 1 ∧ τ c - τ a = ‖τ c - τ a‖ • u := by
    by_cases h0 : τ c - τ a = 0
    · exact ⟨e, he, by simp [h0]⟩
    · have hn : ‖τ c - τ a‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine ⟨‖τ c - τ a‖⁻¹ • (τ c - τ a), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  let s : ℕ → ℝ := fun k ↦ δ' / (k + 2)
  have hs0 : ∀ k, 0 < s k := fun k ↦ by positivity
  have hsδ : ∀ k, s k < δ' := fun k ↦ by
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  let f : ℕ → V → E := fun k ↦ Function.update τ c (τ c + s k • u)
  have hfU : ∀ k, f k ∈ U := fun k ↦ by
    apply hball'
    rw [Metric.mem_ball, dist_pi_lt_iff hδ']
    intro i
    by_cases hi : i = c
    · rw [hi]
      simp only [f, Function.update_self]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg (hs0 k).le]
      exact hsδ k
    · simp only [f, Function.update_of_ne hi, dist_self]
      exact hδ'
  have hfab : ∀ k, dist (f k a) (f k b) = dist (τ a) (τ b) := fun k ↦ by
    simp only [f, Function.update_of_ne hac, Function.update_of_ne hbc]
  have hfac : ∀ k, dist (f k a) (f k c) = ‖τ c - τ a‖ + s k := fun k ↦ by
    simp only [f, Function.update_of_ne hac, Function.update_self]
    rw [dist_comm, dist_eq_norm, add_sub_right_comm, hu, ← add_smul, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg (by linarith [hs0 k, norm_nonneg (τ c - τ a)])]
    rw [norm_smul, norm_norm, hu1, mul_one]
  refine ⟨f, fun k ↦ hUreal _ (hfU k), fun k l hkl hsim ↦ hkl ?_⟩
  obtain ⟨r, -, hr⟩ := similar_iff_exists_pos_dist_eq.mp hsim
  have hdab : 0 < dist (τ a) (τ b) := dist_pos.mpr hτab
  have hr1 : r = 1 := by
    have := hr a b
    rw [hfab, hfab] at this
    have h' : (r - 1) * dist (τ a) (τ b) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h'' | h''
    · linarith
    · linarith
  have hst : s k = s l := by
    have := hr a c
    rw [hfac, hfac, hr1, one_mul] at this
    linarith
  have hkl' : ((k : ℝ) + 2) = l + 2 := by
    have hδ0 : δ' ≠ 0 := hδ'.ne'
    simp only [s] at hst
    field_simp at hst
    linarith [hst]
  exact_mod_cast (by linarith : (k : ℝ) = l)

/-- **Infinitely many unit ball realizations up to similarity.** Let `G` be a `d`-dimensional
unit ball graph with `d ≥ 1` on a finite vertex type with at least three elements. Then `G`
has a sequence of unit ball realizations `f k : V → ℝ^d` no two of which are similar: their
pairwise distances are not proportional.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.4. -/
theorem IsUnitBallGraph.exists_pairwise_not_similar [Finite V] {d : ℕ} {G : SimpleGraph V}
    (hG : IsUnitBallGraph d G) (hd : 1 ≤ d) (h3 : 3 ≤ Nat.card V) :
    ∃ f : ℕ → V → EuclideanSpace ℝ (Fin d), (∀ k, unitBallGraph (f k) = G) ∧
      Pairwise fun k l ↦ ¬ Similar (f k) (f l) := by
  obtain ⟨ρ, rfl⟩ := hG
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact exists_pairwise_not_similar_unitBallGraph h3 ρ

end Similarity

section Star

/-- **Normalized far vectors.** Unit vectors `u / ‖u‖` and `w / ‖w‖` of nonzero vectors in the
closed unit ball that are more than `1` apart have inner product less than `1 / 2`. -/
private theorem inner_normalize_lt_half {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u w : F} (hu0 : 0 < ‖u‖) (hu1 : ‖u‖ ≤ 1) (hw0 : 0 < ‖w‖)
    (hw1 : ‖w‖ ≤ 1) (huw : 1 < ‖u - w‖) : ⟪‖u‖⁻¹ • u, ‖w‖⁻¹ • w⟫_ℝ < 1 / 2 := by
  rw [real_inner_smul_left, real_inner_smul_right]
  have hsq : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real u w
  have hgt : 1 < ‖u - w‖ ^ 2 := by nlinarith
  have hab : 0 < ‖u‖ * ‖w‖ := mul_pos hu0 hw0
  rw [← mul_assoc, ← mul_inv, inv_mul_lt_iff₀ hab]
  by_contra hcon
  push Not at hcon
  rcases le_total ‖u‖ ‖w‖ with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hu0.le]
  · nlinarith [mul_le_mul_of_nonneg_left h hw0.le]

/-- **The star `K_{1,13}` is not a unit ball graph in `ℝ^3`, given the kissing bound.** Assume
that every spherical code in `ℝ^3` at inner-product cutoff `1/2` has at most `12` points
(`sphericalCodeMaximum 3 (1 / 2) ≤ 12`). Then the complete bipartite graph `K_{1,13}` is not a
unit ball graph in `ℝ^3`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.3 and its proof (the kissing number in dimension three is `12`). -/
theorem not_isUnitBallGraph_completeBipartiteGraph_one_thirteen
    (h : MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum 3 (1 / 2) ≤ 12) :
    ¬ IsUnitBallGraph 3 (completeBipartiteGraph (Fin 1) (Fin 13)) := by
  classical
  rintro ⟨ρ, hρ⟩
  let u : Fin 13 → EuclideanSpace ℝ (Fin 3) := fun k ↦ ρ (Sum.inr k) - ρ (Sum.inl 0)
  have hadj : ∀ k, ‖u k‖ ≤ 1 := by
    intro k
    have hk : (unitBallGraph ρ).Adj (Sum.inr k) (Sum.inl 0) := by
      rw [hρ]
      simp
    simpa [u, dist_eq_norm] using hk.2
  have hfar : ∀ k l, k ≠ l → 1 < ‖u k - u l‖ := by
    intro k l hkl
    have hn : ¬ (unitBallGraph ρ).Adj (Sum.inr k) (Sum.inr l) := by
      rw [hρ]
      simp
    rw [unitBallGraph_adj] at hn
    push Not at hn
    have h1 := hn (by simpa using hkl)
    simpa [u, dist_eq_norm] using h1
  have hpos : ∀ k, 0 < ‖u k‖ := by
    intro k
    obtain ⟨l, hl⟩ : ∃ l : Fin 13, l ≠ k := ⟨k + 1, by simp⟩
    by_contra h0
    push Not at h0
    have hz : u k = 0 := norm_le_zero_iff.mp h0
    have h1 := hfar k l hl.symm
    rw [hz, zero_sub, norm_neg] at h1
    linarith [hadj l]
  let v : Fin 13 → EuclideanSpace ℝ (Fin 3) := fun k ↦ ‖u k‖⁻¹ • u k
  have hv1 : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  have hvin : ∀ k l, k ≠ l → ⟪v k, v l⟫_ℝ < 1 / 2 := fun k l hkl ↦
    inner_normalize_lt_half (hpos k) (hadj k) (hpos l) (hadj l) (hfar k l hkl)
  have hvinj : Function.Injective v := by
    intro k l hkl
    by_contra hne
    have h1 := hvin k l hne
    rw [hkl, real_inner_self_eq_norm_sq, hv1] at h1
    norm_num at h1
  have hcode : MathlibExt.Geometry.SphericalCode.IsSphericalCode (1 / 2)
      (Finset.univ.image v) := by
    refine MathlibExt.Geometry.SphericalCode.isSphericalCode_iff.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact hv1 k
    · intro x hx y hy hxy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hvin k l fun e ↦ hxy (e ▸ rfl)).le
  have hcard :=
    (MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum_le_iff.mp h) _ hcode
  rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact absurd hcard (by decide)

/-- **Near-icosahedral integer coordinates.** Integer coordinates of twelve points near the
vertices of an icosahedron:
`(0, ±65, ±104)`, `(±65, ±104, 0)` and `(±104, 0, ±65)`. -/
private def icoCoord : Fin 12 → Fin 3 → ℤ :=
  ![![0, 65, 104], ![0, 65, -104], ![0, -65, 104], ![0, -65, -104],
    ![65, 104, 0], ![65, -104, 0], ![-65, 104, 0], ![-65, -104, 0],
    ![104, 0, 65], ![104, 0, -65], ![-104, 0, 65], ![-104, 0, -65]]

private theorem icoCoord_norm (i : Fin 12) :
    (icoCoord i 0) ^ 2 + (icoCoord i 1) ^ 2 + (icoCoord i 2) ^ 2 ≤ 15625 := by
  revert i
  decide

private theorem icoCoord_far (i j : Fin 12) (hij : i ≠ j) :
    15625 < (icoCoord i 0 - icoCoord j 0) ^ 2 + (icoCoord i 1 - icoCoord j 1) ^ 2 +
      (icoCoord i 2 - icoCoord j 2) ^ 2 := by
  revert i j
  decide

/-- **Near-icosahedral points.** The point `icoCoord i / 125` of `ℝ^3`. -/
private noncomputable def icoPoint (i : Fin 12) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k ↦ (icoCoord i k : ℝ) / 125

private theorem norm_icoPoint_le (i : Fin 12) : ‖icoPoint i‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  have h := icoCoord_norm i
  have h' : ((icoCoord i 0 ^ 2 + icoCoord i 1 ^ 2 + icoCoord i 2 ^ 2 : ℤ) : ℝ) ≤ 15625 := by
    exact_mod_cast h
  push_cast at h'
  simp only [icoPoint, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply]
  linarith [show ((icoCoord i 0 : ℝ) / 125) ^ 2 + ((icoCoord i 1 : ℝ) / 125) ^ 2 +
      ((icoCoord i 2 : ℝ) / 125) ^ 2 =
      ((icoCoord i 0 : ℝ) ^ 2 + (icoCoord i 1 : ℝ) ^ 2 + (icoCoord i 2 : ℝ) ^ 2) / 15625 by
    ring]

private theorem one_lt_dist_icoPoint {i j : Fin 12} (hij : i ≠ j) :
    1 < dist (icoPoint i) (icoPoint j) := by
  rw [EuclideanSpace.dist_eq, Real.lt_sqrt zero_le_one]
  have h := icoCoord_far i j hij
  have h' : (15625 : ℝ) < (((icoCoord i 0 - icoCoord j 0) ^ 2 +
      (icoCoord i 1 - icoCoord j 1) ^ 2 + (icoCoord i 2 - icoCoord j 2) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  simp only [icoPoint, Fin.sum_univ_three, Real.dist_eq, sq_abs, PiLp.toLp_apply]
  nlinarith

/-- **The star `K_{1,12}` is a unit ball graph in `ℝ^3`.** The complete bipartite graph
`K_{1,12}` has a unit ball realization in `ℝ^3`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.3 and its proof (twelve spheres touching a central one in icosahedral
position). -/
theorem isUnitBallGraph_completeBipartiteGraph_one_twelve :
    IsUnitBallGraph 3 (completeBipartiteGraph (Fin 1) (Fin 12)) := by
  refine ⟨Sum.elim (fun _ ↦ 0) icoPoint, ?_⟩
  ext x y
  rw [unitBallGraph_adj]
  rcases x with x | x <;> rcases y with y | y
  · simp [Subsingleton.elim x y]
  · simpa [dist_comm] using norm_icoPoint_le y
  · simpa using norm_icoPoint_le x
  · simp only [Sum.elim_inr, ne_eq, Sum.inr.injEq, completeBipartiteGraph_adj, Sum.isLeft_inr,
      Sum.isRight_inr, Bool.false_eq_true, false_and, and_false, or_self, iff_false, not_and,
      not_le]
    exact fun hxy ↦ one_lt_dist_icoPoint hxy

/-- **Leaf index without one leaf.** The index of a leaf `k ≠ ℓ` among the twelve leaves
other than `ℓ`. -/
private def leafIndex (ℓ k : Fin 13) : Fin 12 :=
  if h : (k : ℕ) < ℓ then ⟨k, by omega⟩ else ⟨k - 1, by omega⟩

private theorem leafIndex_ne {ℓ k l : Fin 13} (hk : k ≠ ℓ) (hl : l ≠ ℓ) (hkl : k ≠ l) :
    leafIndex ℓ k ≠ leafIndex ℓ l := by
  rw [ne_eq, Fin.ext_iff] at hk hl hkl
  unfold leafIndex
  split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

/-- **Proper induced subgraphs of `K_{1,13}` are unit ball graphs in `ℝ^3`.** For every set
`s ≠ Set.univ` of vertices of `K_{1,13}`, the induced subgraph on `s` is a unit ball graph in
`ℝ^3`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.3 and its proof (proper subgraphs of `K_{1,13}`). -/
theorem isUnitBallGraph_induce_completeBipartiteGraph_one_thirteen
    {s : Set (Fin 1 ⊕ Fin 13)} (hs : s ≠ Set.univ) :
    IsUnitBallGraph 3 ((completeBipartiteGraph (Fin 1) (Fin 13)).induce s) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
    by_contra h
    push Not at h
    exact hs (Set.eq_univ_of_forall h)
  rcases v with c | ℓ
  · -- The centre is missing: spread the leaves along a line, three apart.
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    refine isUnitBallGraph_induce_of
      (Sum.elim (fun _ ↦ 0) fun k ↦ WithLp.toLp 2 ![3 * (k : ℝ), 0, 0]) ?_
    intro x hx y hy hxy
    rcases x with x | x
    · exact absurd hx (by rw [Subsingleton.elim x 0]; exact hv)
    rcases y with y | y
    · exact absurd hy (by rw [Subsingleton.elim y 0]; exact hv)
    have hne : (x : ℕ) ≠ y := fun e ↦ hxy (congrArg Sum.inr (Fin.ext e))
    simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, false_and, and_false, or_self, Sum.elim_inr, false_iff, not_le]
    rw [EuclideanSpace.dist_eq, Real.lt_sqrt zero_le_one]
    simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, sub_zero]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h' : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      nlinarith
    · have h' : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      nlinarith
  · -- The leaf `ℓ` is missing: place the other leaves near an icosahedron.
    refine isUnitBallGraph_induce_of
      (Sum.elim (fun _ ↦ 0) fun k ↦ icoPoint (leafIndex ℓ k)) ?_
    intro x hx y hy hxy
    rcases x with x | x <;> rcases y with y | y
    · exact absurd (by rw [Subsingleton.elim x y]) hxy
    · simpa [dist_comm] using norm_icoPoint_le (leafIndex ℓ y)
    · simpa using norm_icoPoint_le (leafIndex ℓ x)
    · have hxℓ : x ≠ ℓ := fun e ↦ hv (e ▸ hx)
      have hyℓ : y ≠ ℓ := fun e ↦ hv (e ▸ hy)
      have hxy' : x ≠ y := fun e ↦ hxy (congrArg Sum.inr e)
      simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
        Bool.false_eq_true, false_and, and_false, or_self, Sum.elim_inr, false_iff, not_le]
      exact one_lt_dist_icoPoint (leafIndex_ne hxℓ hyℓ hxy')

/-- **`K_{1,13}` is a minimal non-unit-ball graph in `ℝ^3`, given the kissing bound.** Assume
that every spherical code in `ℝ^3` at inner-product cutoff `1/2` has at most `12` points.
Then `K_{1,13}` is not a unit ball graph in `ℝ^3`, while each of its proper induced subgraphs
is one.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.3. -/
theorem isMinimalNonUnitBallGraph_completeBipartiteGraph_one_thirteen
    (h : MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum 3 (1 / 2) ≤ 12) :
    IsMinimalNonUnitBallGraph 3 (completeBipartiteGraph (Fin 1) (Fin 13)) :=
  ⟨not_isUnitBallGraph_completeBipartiteGraph_one_thirteen h,
    fun _ hs ↦ isUnitBallGraph_induce_completeBipartiteGraph_one_thirteen hs⟩

end Star

end MathlibExt.Geometry.UnitBall
