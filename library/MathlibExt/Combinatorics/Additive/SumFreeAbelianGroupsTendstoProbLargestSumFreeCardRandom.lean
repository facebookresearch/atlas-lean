/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph
public import MathlibExt.Combinatorics.Additive.LargeSumFreeSets
public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
public import MathlibExt.Combinatorics.SimpleGraph.MaximalIndependentSets
public import MathlibExt.GroupTheory.FiniteAbelian.SubgroupCount
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Largest sum-free subsets of random samples

For finite abelian groups of strictly increasing order and constant extremal sum-free density,
`MetaMathlibExt.tendsto_prob_largestSumFreeCard_random` gives concentration of the largest
sum-free subset in a binomial sample at the inverse-square-root threshold.

The triangle removal lemma supplies a lower bound on the number of Schur triples in any set
exceeding the extremal density by a fixed amount. Successively exposing vertices of large
link degree or large Schur degree encodes each sum-free set by a fingerprint of size at most
a constant times the square root of the group order. The exponential moment estimate for each
container includes the probability that its fingerprint lies in the sample.
-/

namespace MetaMathlibExt

open Finset

private lemma card_le_largest {G : Type*} [Add G] [Finite G] {A : Set G} {B : Finset G}
    (hBA : (B : Set G) ⊆ A) (hB : IsSumFreeSet (B : Set G)) :
    B.card ≤ largestSumFreeCard A := by
  let instLocalAuto1 := Fintype.ofFinite G
  exact le_csSup ⟨Fintype.card G, fun _ ⟨T, _, _, h⟩ => h ▸ T.card_le_univ⟩ ⟨B, hBA, hB, rfl⟩

private lemma exists_largest {G : Type*} [Add G] [Finite G] (A : Set G) :
    ∃ B : Finset G, (B : Set G) ⊆ A ∧ IsSumFreeSet (B : Set G) ∧
      B.card = largestSumFreeCard A := by
  let instLocalAuto2 := Fintype.ofFinite G
  let K : Set ℕ := {k | ∃ B : Finset G, (B : Set G) ⊆ A ∧ IsSumFreeSet (B : Set G) ∧ B.card = k}
  have hK : K.Nonempty := ⟨0, ∅, by simp, by simpa using (isSumFreeSet_empty (G := G)), rfl⟩
  exact Nat.sSup_mem hK ⟨Fintype.card G, fun _ ⟨T, _, _, h⟩ => h ▸ T.card_le_univ⟩

section Supersaturation

variable {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]

private def schurRow (A : Finset G) (a : G) := A.filter fun b => a + b ∈ A

omit [DecidableEq G] in
/-- Choose triples with distinct first coordinates, second coordinates and sums. -/
private lemma schur_matching (A : Finset G) :
    ∃ M : Finset (G × G),
      (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 + e.2 ∈ A) ∧
      Set.InjOn Prod.fst (M : Set (G × G)) ∧ Set.InjOn Prod.snd (M : Set (G × G)) ∧
      Set.InjOn (fun e : G × G => e.1 + e.2) M ∧
      A.card ≤ largestSumFreeCard (Set.univ : Set G) + 3 * M.card := by
  classical
  by_cases hA : IsSumFreeSet (A : Set G)
  · refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
    simpa using card_le_largest (Set.subset_univ _) hA
  change ¬ (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) at hA
  push Not at hA
  obtain ⟨a, ha, b, hb, hc⟩ := hA
  let U : Finset G := {a, b, a + b}
  let R := A \ U
  have haU : a ∈ U := by simp [U]
  have hUA : U ⊆ A := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hlt : R.card < A.card := card_lt_card (sdiff_ssubset hUA ⟨a, haU⟩)
  obtain ⟨M, hm, hf, hs, hz, hk⟩ := schur_matching R
  have notMem (e : G × G) (he : e ∈ M) : e.1 ≠ a ∧ e.2 ≠ b ∧ e.1 + e.2 ≠ a + b := by
    have h := hm e he
    simp only [R, mem_sdiff, U, mem_insert, mem_singleton] at h
    tauto
  have hp : (a, b) ∉ M := fun h => (notMem _ h).1 rfl
  have hu : U.card ≤ 3 := (card_insert_le _ _).trans (by
    have := card_insert_le b ({a + b} : Finset G)
    simp only [card_singleton] at this
    omega)
  have hAR := card_le_card (s := A) (t := R ∪ U) (by
    intro x hx
    by_cases h : x ∈ U <;> simp [R, h, hx])
  have hRU := card_union_le R U
  refine ⟨insert (a, b) M, ?_, ?_, ?_, ?_, by rw [card_insert_of_notMem hp]; omega⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨ha, hb, hc⟩
    · exact ⟨sdiff_subset (hm e he).1, sdiff_subset (hm e he).2.1,
        sdiff_subset (hm e he).2.2⟩
  all_goals
    rw [coe_insert, Set.injOn_insert hp]
    first
    | exact ⟨hf, fun ⟨e, he, h⟩ => (notMem e he).1 h⟩
    | exact ⟨hs, fun ⟨e, he, h⟩ => (notMem e he).2.1 h⟩
    | exact ⟨hz, fun ⟨e, he, h⟩ => (notMem e he).2.2 h⟩
termination_by A.card

private def translateTriple : G × (G × G) ↪ G × G × G where
  toFun q := (q.1, q.1 + q.2.1, q.1 + q.2.1 + q.2.2)
  inj' := by
    rintro ⟨x, a, b⟩ ⟨y, c, d⟩ h
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
    obtain rfl := add_left_cancel h₃
    obtain rfl := add_left_cancel h₄
    rfl

variable [Fintype G]

private def trianglesFrom (M : Finset (G × G)) :=
  ((univ : Finset G) ×ˢ M).map translateTriple

omit [Finite G] [DecidableEq G] in
private lemma mem_trianglesFrom {M : Finset (G × G)} {x y z : G} :
    (x, y, z) ∈ trianglesFrom M ↔ (y - x, z - y) ∈ M := by
  constructor
  · rintro h
    obtain ⟨⟨u, a, b⟩, hM, e⟩ := mem_map.mp h
    change (u, u + a, u + a + b) = (x, y, z) at e
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    simpa [add_sub_cancel_left] using (mem_product.mp hM).2
  · intro h
    exact mem_map.mpr ⟨(x, y - x, z - y), mem_product.mpr ⟨mem_univ _, h⟩, by
      simp [translateTriple, add_comm]⟩

open SimpleGraph SimpleGraph.TripartiteFromTriangles in
private lemma many_schur_pairs (η : ℝ) (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
      largestSumFreeCard (Set.univ : Set G) + η * Fintype.card G < (A.card : ℝ) →
      ∃ a ∈ A, δ * Fintype.card G ≤ ((schurRow A a).card : ℝ) := by
  classical
  let δ := triangleRemovalBound (η / 27)
  refine ⟨δ, triangleRemovalBound_pos (by positivity), ?_⟩
  intro G _ _ _ A hA
  obtain ⟨M, hM, hf, hs, hz, hcard⟩ := schur_matching A
  let t := trianglesFrom M
  have hfirst {x x' y z : G} (h : (x, y, z) ∈ t) (h' : (x', y, z) ∈ t) : x = x' := by
    have he := hs (mem_trianglesFrom.mp h) (mem_trianglesFrom.mp h') rfl
    simpa using congrArg Prod.fst he
  have hsecond {x y y' z : G} (h : (x, y, z) ∈ t) (h' : (x, y', z) ∈ t) : y = y' := by
    have he := hz (mem_trianglesFrom.mp h) (mem_trianglesFrom.mp h')
      (by dsimp; abel)
    simpa using congrArg Prod.fst he
  have hthird {x y z z' : G} (h : (x, y, z) ∈ t) (h' : (x, y, z') ∈ t) : z = z' := by
    have he := hf (mem_trianglesFrom.mp h) (mem_trianglesFrom.mp h') rfl
    simpa using congrArg Prod.snd he
  let instExplicit : ExplicitDisjoint t :=
    ⟨fun {_ _ _ _} => hfirst, fun {_ _ _ _} => hsecond, fun {_ _ _ _} => hthird⟩
  let n : ℝ := Fintype.card G
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hlarge : η * n ≤ 3 * (M.card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at h
    dsimp [n]
    linarith
  have hfar : (graph t).FarFromTriangleFree (η / 27) := by
    apply farFromTriangleFree
    simp only [t, trianglesFrom, card_map, card_product, card_univ]
    push_cast
    change η / 27 * (n + n + n) ^ 2 ≤ n * (M.card : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hlarge hn.le]
  -- Every triangle, including an accidental one, has two successive differences and their
  -- sum in A. Its first vertex and those differences determine the triangle.
  let P := A.biUnion fun a => (schurRow A a).image (fun b => (a, b))
  have htri : (graph t).cliqueFinset 3 ⊆ (trianglesFrom P).map toTriangle := by
    intro T hT
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
    obtain ⟨x, y, z, he, hxy, hxz, hyz⟩ := graph_triple huv huw hvw
    obtain ⟨z', hz'⟩ := Graph.in₀₁_iff.mp hxy
    obtain ⟨y', hy'⟩ := Graph.in₀₂_iff.mp hxz
    obtain ⟨x', hx'⟩ := Graph.in₁₂_iff.mp hyz
    refine mem_map.mpr ⟨(x, y, z), mem_trianglesFrom.mpr ?_, he⟩
    have ha := (hM _ (mem_trianglesFrom.mp hz')).1
    have hb := (hM _ (mem_trianglesFrom.mp hx')).2.1
    have hc := (hM _ (mem_trianglesFrom.mp hy')).2.2
    refine mem_biUnion.mpr ⟨y - x, ha, mem_image.mpr ⟨z - y, mem_filter.mpr ⟨hb, ?_⟩, rfl⟩⟩
    convert hc using 1
    dsimp
    abel
  have hcount := hfar.le_card_cliqueFinset
  have hbound := card_le_card htri
  simp only [trianglesFrom, card_map, card_product, card_univ] at hbound
  have hreal : δ * (n + n + n) ^ 3 ≤ n * P.card := by
    simpa [δ, n, Fintype.card_sum, add_assoc] using hcount.trans (by exact_mod_cast hbound)
  have hP : P.card ≤ ∑ a ∈ A, (schurRow A a).card :=
    (card_biUnion_le).trans (sum_le_sum fun a _ => card_image_le)
  by_contra! h
  have hupper : (P.card : ℝ) ≤ A.card * (δ * n) := by
    calc
      _ ≤ ∑ a ∈ A, ((schurRow A a).card : ℝ) := by exact_mod_cast hP
      _ ≤ ∑ _a ∈ A, δ * n := sum_le_sum fun a ha => (h a ha).le
      _ = _ := by simp
  have hAn : (A.card : ℝ) ≤ n := Nat.cast_le.mpr A.card_le_univ
  have hd : 0 < δ := triangleRemovalBound_pos (by positivity)
  have hu := (mul_le_mul_of_nonneg_right hAn (mul_nonneg hd.le hn.le))
  have := mul_le_mul_of_nonneg_left (hupper.trans hu) hn.le
  nlinarith [mul_pos hd (pow_pos hn 3)]

end Supersaturation

section Fingerprints

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- An ordered pair is linked if its difference has already been selected. -/
private def links (T A : Finset G) :=
  (A ×ˢ A).filter fun e => e.2 - e.1 ∈ T

private def neighbors (T A : Finset G) (x : G) :=
  A.filter fun y => y - x ∈ T ∨ x - y ∈ T

private lemma neighbors_mono {T A B : Finset G} (h : B ⊆ A) (x : G) :
    neighbors T B x ⊆ neighbors T A x :=
  filter_subset_filter _ h

private lemma neighbors_insert (T A : Finset G) (x v : G) :
    (neighbors (insert v T) A x).card ≤ (neighbors T A x).card + 2 := by
  have h : neighbors (insert v T) A x ⊆ insert (v + x) (insert (x - v) (neighbors T A x)) := by
    intro y hy
    obtain ⟨hy, h | h⟩ := mem_filter.mp hy
    · rcases mem_insert.mp h with h | h
      · exact mem_insert.mpr (Or.inl ((sub_eq_iff_eq_add.mp h)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hy, Or.inl h⟩))
    · rcases mem_insert.mp h with h | h
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (by rw [← h]; abel)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hy, Or.inr h⟩))
  have := card_le_card h
  have := card_insert_le (v + x) (insert (x - v) (neighbors T A x))
  have := card_insert_le (x - v) (neighbors T A x)
  omega

private lemma links_insert {T A : Finset G} {v : G} (hv : v ∉ T) :
    (links T A).card + (schurRow A v).card ≤ (links (insert v T) A).card := by
  let f : G ↪ G × G := ⟨fun x => (x, v + x), fun _ _ h => congrArg Prod.fst h⟩
  let U := (schurRow A v).map f
  have hU {e : G × G} (he : e ∈ U) : e ∈ A ×ˢ A ∧ e.2 - e.1 = v := by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    exact ⟨mem_product.mpr (mem_filter.mp hx), add_sub_cancel_right v x⟩
  have hd : Disjoint (links T A) U := disjoint_left.mpr fun e he hu =>
    hv ((hU hu).2 ▸ (mem_filter.mp he).2)
  have hsub : links T A ∪ U ⊆ links (insert v T) A := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨he, ht⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨he, mem_insert_of_mem ht⟩
    · exact mem_filter.mpr ⟨(hU he).1, mem_insert.mpr (Or.inl (hU he).2)⟩
  simpa [card_union_of_disjoint hd, U] using card_le_card hsub

private lemma links_restrict {T A B : Finset G} (hB : B ⊆ A) {d : ℕ}
    (hd : ∀ x ∈ A, (neighbors T A x).card ≤ d) :
    (links T A).card ≤ (links T B).card + 2 * d * (A.card - B.card) := by
  let D := A \ B
  let incident (x : G) :=
    ((neighbors T A x).image fun y => (x, y)) ∪ ((neighbors T A x).image fun y => (y, x))
  have h : links T A ⊆ links T B ∪ D.biUnion incident := by
    rintro ⟨x, y⟩ he
    obtain ⟨hxy, ht⟩ := mem_filter.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    by_cases hxB : x ∈ B
    · by_cases hyB : y ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hxB, hyB⟩, ht⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨hy, hyB⟩, ?_⟩)
        exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, Or.inr ht⟩, rfl⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxB⟩, ?_⟩)
      exact mem_union_left _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, Or.inl ht⟩, rfl⟩)
  have hi (x : G) (hx : x ∈ D) : (incident x).card ≤ 2 * d := by
    have h₁ : (incident x).card ≤ (neighbors T A x).card + (neighbors T A x).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have := hd x (sdiff_subset hx)
    omega
  have hsum := (card_biUnion_le (s := D) (t := incident)).trans (sum_le_sum hi)
  simp only [sum_const, smul_eq_mul, D, card_sdiff_of_subset hB] at hsum
  apply (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left _ _))
  simpa [D, mul_comm (2 * d)] using hsum

/-- Deleting a vertex releases budget. Adding a shift spends none of this gain and
reduces the budget further by the number of new links. -/
private def budget (k : ℕ) (T A : Finset G) : ℝ :=
  4 * (k + 2 : ℝ) * A.card - (links T A).card

private lemma budget_restrict {A B U T : Finset G} {k : ℕ} (hBA : B ⊆ A)
    (hd : ∀ x ∈ A, (neighbors U A x).card ≤ k + 2) :
    budget k U B + 2 * (k + 2 : ℝ) * (A.card - (B.card : ℝ)) +
      ((links U A).card - ((links T A).card : ℝ)) ≤ budget k T A := by
  have h := (Nat.cast_le (α := ℝ)).mpr (links_restrict hBA hd)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (card_le_card hBA)] at h
  unfold budget
  norm_num at h
  linarith only [h]

private def fits (T A I : Finset G) : Prop :=
  I ⊆ A ∧ IsSumFreeSet (I : Set G) ∧ ∀ t ∈ T, ∀ x ∈ I, t + x ∉ I

omit [DecidableEq G] in
private lemma fits_mono {T A I B J : Finset G} (h : fits T A I) (hJI : J ⊆ I)
    (hJB : J ⊆ B) : fits T B J :=
  ⟨hJB, fun x hx y hy hz => h.2.1 x (hJI hx) y (hJI hy) (hJI hz),
    fun t ht x hx hz => h.2.2 t ht x (hJI hx) (hJI hz)⟩

/-- At each query the fingerprint records an affirmative answer by including the queried
vertex. Both subtrees omit that vertex, so the fingerprint determines the branch. -/
private lemma container_tree {m w : ℝ} {k : ℕ} (hw : 0 ≤ w) (hwk : w ≤ (k : ℝ) ^ 2)
    (hrow : ∀ A : Finset G, m < A.card → ∃ v ∈ A, w ≤ ((schurRow A v).card : ℝ))
    (A T : Finset G) (hdis : Disjoint A T)
    (hd : ∀ x ∈ A, (neighbors T A x).card ≤ k + 2) :
    ∃ K : Finset G → Finset G, ∀ I, fits T A I →
      ∃ F ⊆ I, I ⊆ F ∪ K F ∧ ((K F).card : ℝ) ≤ m ∧ w * F.card ≤ budget k T A := by
  classical
  by_cases hstop : (A.card : ℝ) ≤ m
  · have hb := budget_restrict (B := ∅) (T := T) (empty_subset A) hd
    simp [budget, links] at hb
    refine ⟨fun _ => A, fun I hI => ⟨∅, empty_subset _, by simpa using hI.1, hstop, ?_⟩⟩
    simp only [card_empty, Nat.cast_zero, mul_zero, budget, links]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ k + 2 by positivity) (Nat.cast_nonneg A.card)]
  have step : ∃ v ∈ A, ∃ (U B : Finset G), B ⊆ A.erase v ∧ Disjoint B U ∧
      (∀ x ∈ B, (neighbors U B x).card ≤ k + 2) ∧
      budget k U B + w ≤ budget k T A ∧
      ∀ I, fits T A I → v ∈ I → fits U B (I.erase v) := by
    by_cases heavy : ∃ v ∈ A, k ≤ (neighbors T A v).card
    · obtain ⟨v, hv, hn⟩ := heavy
      let D := insert v (neighbors T A v)
      let B := A \ D
      have hDA : D ⊆ A := insert_subset hv (filter_subset _ _)
      have hkD : k ≤ D.card := hn.trans (card_le_card (subset_insert _ _))
      have hBA : B ⊆ A := sdiff_subset
      refine ⟨v, hv, T, B, ?_, hdis.mono_left hBA, ?_, ?_, ?_⟩
      · intro x hx
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self _ _), hBA hx⟩
      · exact fun x hx => (card_le_card (neighbors_mono hBA x)).trans (hd x (hBA hx))
      · have hb := budget_restrict (U := T) (T := T) hBA hd
        have hdiff : (B.card : ℝ) = A.card - (D.card : ℝ) := by
          rw [show B.card = _ from card_sdiff_of_subset hDA, Nat.cast_sub (card_le_card hDA)]
        have hk : (k : ℝ) ≤ D.card := by exact_mod_cast hkD
        rw [hdiff] at hb
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hk),
          Nat.cast_nonneg (α := ℝ) D.card]
      · intro I hI hvI
        refine fits_mono hI (erase_subset _ _)
          (fun x hx => mem_sdiff.mpr ⟨hI.1 (mem_erase.mp hx).2, ?_⟩)
        intro hxD
        rcases mem_insert.mp hxD with he | hn
        · exact (mem_erase.mp hx).1 he
        · rcases (mem_filter.mp hn).2 with ht | ht
          · exact hI.2.2 (x - v) ht v hvI (by simpa using (mem_erase.mp hx).2)
          · exact hI.2.2 (v - x) ht x (mem_erase.mp hx).2 (by simpa using hvI)
    · push Not at heavy
      obtain ⟨v, hv, hr⟩ := hrow A (lt_of_not_ge hstop)
      let B := A.erase v
      let U := insert v T
      have hvT := disjoint_left.mp hdis hv
      have hdU (x : G) (hx : x ∈ A) : (neighbors U A x).card ≤ k + 2 :=
        (neighbors_insert T A x v).trans (Nat.add_le_add_right (heavy x hx).le _)
      refine ⟨v, hv, U, B, Subset.rfl, ?_, ?_, ?_, ?_⟩
      · exact disjoint_left.mpr fun x hx h => (mem_insert.mp h).elim (mem_erase.mp hx).1
          (disjoint_left.mp hdis (mem_erase.mp hx).2)
      · exact fun x hx => (card_le_card (neighbors_mono (erase_subset v A) x)).trans
          (hdU x (mem_erase.mp hx).2)
      · have hb := budget_restrict (T := T) (erase_subset v A) hdU
        have he := (Nat.cast_le (α := ℝ)).mpr (links_insert (A := A) (v := v) hvT)
        rw [Nat.cast_add] at he
        have hle : ((A.erase v).card : ℝ) ≤ A.card :=
          Nat.cast_le.mpr (card_le_card (erase_subset _ _))
        dsimp [B, U] at *
        linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (k + 2) by positivity) (sub_nonneg.mpr hle)]
      · intro I hI hvI
        have hJ := fits_mono hI (erase_subset v I) (erase_subset_erase v hI.1)
        refine ⟨hJ.1, hJ.2.1, fun t ht x hx hz => ?_⟩
        rcases mem_insert.mp ht with rfl | ht
        · exact hI.2.1 t hvI x (mem_erase.mp hx).2 (mem_erase.mp hz).2
        · exact hJ.2.2 t ht x hx hz
  obtain ⟨v, hv, U, B, hB, hBU, hdB, haccept, hfit⟩ := step
  have hlt := card_erase_lt_of_mem hv
  have hltB := (card_le_card hB).trans_lt hlt
  obtain ⟨K₁, hK₁⟩ := container_tree hw hwk hrow B U hBU hdB
  have hA' := erase_subset v A
  obtain ⟨K₀, hK₀⟩ := container_tree hw hwk hrow (A.erase v) T (hdis.mono_left hA')
    (fun x hx => (card_le_card (neighbors_mono hA' x)).trans (hd x (hA' hx)))
  refine ⟨fun F => if v ∈ F then K₁ (F.erase v) else K₀ F, fun I hI => ?_⟩
  by_cases hvI : v ∈ I
  · obtain ⟨F, hF, hcover, hsize, hcost⟩ := hK₁ _ (hfit I hI hvI)
    have hvF : v ∉ F := fun h => (mem_erase.mp (hF h)).1 rfl
    refine ⟨insert v F, insert_subset hvI (hF.trans (erase_subset _ _)), ?_⟩
    simp only [mem_insert_self, ↓reduceIte, erase_insert hvF, card_insert_of_notMem hvF,
      Nat.cast_add_one]
    refine ⟨?_, hsize, by linarith⟩
    intro x hx
    by_cases he : x = v
    · exact mem_union_left _ (mem_insert.mpr (Or.inl he))
    · exact (union_subset_union (subset_insert v F) Subset.rfl) (hcover (mem_erase.mpr ⟨he, hx⟩))
  · have hIA : I ⊆ A.erase v := fun x hx => mem_erase.mpr ⟨fun he => hvI (he ▸ hx), hI.1 hx⟩
    obtain ⟨F, hF, hcover, hsize, hcost⟩ := hK₀ _ (fits_mono hI Subset.rfl hIA)
    have hvF : v ∉ F := fun h => hvI (hF h)
    refine ⟨F, hF, ?_, ?_, ?_⟩
    · simpa [hvF] using hcover
    · simpa [hvF] using hsize
    · have hb := budget_restrict (T := T) hA' hd
      have hle : ((A.erase v).card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card hA')
      linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (k + 2) by positivity) (sub_nonneg.mpr hle)]
termination_by A.card

end Fingerprints

universe u

private lemma small_fingerprints (η : ℝ) (hη : 0 < η) :
    ∃ L > (0 : ℝ), ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∃ K : Finset G → Finset G, ∀ I : Finset G, IsSumFreeSet (I : Set G) →
        ∃ F ⊆ I, I ⊆ F ∪ K F ∧ Disjoint F (K F) ∧
          ((K F).card : ℝ) ≤ largestSumFreeCard (Set.univ : Set G) + η * Fintype.card G ∧
          (F.card : ℝ) ≤ L * Real.sqrt (Fintype.card G) := by
  obtain ⟨δ, hδ, hrow⟩ := many_schur_pairs.{u} η hη
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  refine ⟨16 / d, by positivity, fun G _ _ _ => ?_⟩
  let n : ℝ := Fintype.card G
  let k := ⌈Real.sqrt n⌉₊
  have hn : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hk : Real.sqrt n ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ Real.sqrt n + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hsq := Real.sq_sqrt hn'.le
  have hdn : d * n ≤ (k : ℝ) ^ 2 := calc
    d * n ≤ 1 * n := mul_le_mul_of_nonneg_right (min_le_right ..) hn'.le
    _ ≤ _ := by nlinarith [sq_le_sq' (by linarith : -(k : ℝ) ≤ Real.sqrt n) hk]
  obtain ⟨K, hK⟩ := container_tree (mul_nonneg hd.le hn'.le) hdn
    (fun A hA => by
      obtain ⟨a, ha, hr⟩ := hrow G A hA
      exact ⟨a, ha, (mul_le_mul_of_nonneg_right (min_le_left ..) hn'.le).trans hr⟩)
    (univ : Finset G) ∅ (by simp) (by simp [neighbors])
  refine ⟨fun F => K F \ F, fun I hi => ?_⟩
  obtain ⟨F, hFI, hcover, hsize, hcost⟩ := hK I ⟨subset_univ _, hi, by simp⟩
  simp only [budget, links, card_univ, notMem_empty, filter_false, card_empty, Nat.cast_zero,
    sub_zero] at hcost
  refine ⟨F, hFI, ?_, disjoint_left.mpr (fun _ hF h => (mem_sdiff.mp h).2 hF), ?_, ?_⟩
  · simpa only [union_sdiff_self_eq_union] using hcover
  · exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hsize
  · change (F.card : ℝ) ≤ 16 / d * Real.sqrt n
    have h : d * F.card ≤ 4 * (k + 2 : ℝ) := by
      apply (mul_le_mul_iff_left₀ hn').mp
      simpa [n, mul_right_comm, mul_assoc, mul_left_comm, mul_comm] using hcost
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith

section Binomial

variable {V : Type*} [Fintype V] [DecidableEq V]

private def mass (p : ℝ) (S : Finset V) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)

private noncomputable def tilt (F K : Finset V) (t : ℝ) (S : Finset V) : ℝ :=
  if F ⊆ S then Real.exp (t * (S ∩ K).card) else 0

private lemma sum_mass_tilt (p t : ℝ) (F K : Finset V) (hFK : Disjoint F K) :
    ∑ S : Finset V, mass p S * tilt F K t S =
      p ^ F.card * (1 + p * (Real.exp t - 1)) ^ K.card := by
  classical
  let a (i : V) := p * (if i ∈ K then Real.exp t else 1)
  let b (i : V) := (1 - p) * (if i ∈ F then 0 else 1)
  have hprod (S : Finset V) :
      (∏ i ∈ S, a i) * (∏ i ∈ univ \ S, b i) = mass p S * tilt F K t S := by
    simp only [a, b, prod_mul_distrib, prod_const, prod_ite_mem, mass, tilt]
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    by_cases h : F ⊆ S
    · have he : (univ \ S) ∩ F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (mem_sdiff.mp (mem_inter.mp hi).1).2 (h (mem_inter.mp hi).2)
      simp [h, he, ← Real.exp_nat_mul, mul_comm t]
      ring
    · obtain ⟨i, hi, ho⟩ := not_subset.mp h
      have he : ((univ \ S) ∩ F).Nonempty := ⟨i, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ho⟩, hi⟩⟩
      simp [h, he.card_pos.ne']
  rw [← sum_congr rfl (fun S _ => hprod S), ← powerset_univ, ← prod_add]
  have h (i : V) : a i + b i =
      (if i ∈ F then p else 1) * (if i ∈ K then 1 + p * (Real.exp t - 1) else 1) := by
    by_cases hi : i ∈ F
    · simp [a, b, hi, disjoint_left.mp hFK hi]
    · by_cases hj : i ∈ K <;> simp [a, b, hi, hj]
      ring
  simp only [h, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

private lemma tilt_bound (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (F K : Finset V)
    (hFK : Disjoint F K) :
    ∑ S : Finset V, mass p S * tilt F K t S ≤
      p ^ F.card * Real.exp ((Real.exp t - 1) * p * K.card) := by
  rw [sum_mass_tilt _ _ _ _ hFK]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
  rw [show (Real.exp t - 1) * p * K.card = (K.card : ℝ) * (p * (Real.exp t - 1)) by ring,
    Real.exp_nat_mul]
  have hnon : 0 ≤ 1 + p * (Real.exp t - 1) := by nlinarith [mul_nonneg hp (Real.exp_pos t).le]
  exact pow_le_pow_left₀ hnon (by linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]) _

omit [DecidableEq V] in
private lemma mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset V) :
    0 ≤ mass p S :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

omit [DecidableEq V] in
private lemma sum_mass (p : ℝ) : ∑ S : Finset V, mass p S = 1 := by
  classical
  simpa [tilt] using sum_mass_tilt p 0 (∅ : Finset V) ∅ (by simp)

private lemma total_tilt {p t u m : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (K : Finset V → Finset V) (hK : ∀ F, Disjoint F (K F) ∧ ((K F).card : ℝ) ≤ m) :
    ∑ S : Finset V, mass p S * ∑ F : Finset V, (Real.exp (-u)) ^ F.card * tilt F (K F) t S ≤
      Real.exp ((Real.exp t - 1) * p * m + Real.exp (-u) * p * Fintype.card V) := by
  let q := Real.exp (-u)
  let c := (Real.exp t - 1) * p
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)) hp
  have hf (F : Finset V) : q ^ F.card * (∑ S : Finset V, mass p S * tilt F (K F) t S) ≤
      (q * p) ^ F.card * Real.exp (c * m) := calc
    _ ≤ q ^ F.card * (p ^ F.card * Real.exp (c * (K F).card)) :=
      mul_le_mul_of_nonneg_left (tilt_bound _ _ hp hp' _ _ (hK F).1) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc (q ^ _) (p ^ _)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hK F).2 hc)
  have hsum : (∑ F : Finset V, (q * p) ^ F.card) = (q * p + 1) ^ (Fintype.card V) := by
    simpa [powerset_univ] using (prod_add_one (f := fun _ : V => q * p) univ).symm
  have rearrange (S F : Finset V) : mass p S * (Real.exp (-u) ^ F.card * tilt F (K F) t S) =
      Real.exp (-u) ^ F.card * (mass p S * tilt F (K F) t S) := mul_left_comm ..
  simp only [mul_sum, rearrange]
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ F : Finset V, (q * p) ^ F.card * Real.exp (c * m) := sum_le_sum fun F _ => hf F
    _ = (q * p + 1) ^ (Fintype.card V) * Real.exp (c * m) := by rw [← sum_mul, hsum]
    _ ≤ (Real.exp (q * p)) ^ (Fintype.card V) * Real.exp (c * m) := by
      gcongr
      exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [c, q]; ring

end Binomial

private noncomputable def goodMass {G : Type*} [AddCommGroup G] [Fintype G]
    (p ε : ℝ) : ℝ :=
  ∑ S : Finset G, mass p S *
    (if |(largestSumFreeCard (S : Set G) : ℝ) - largestSumFreeCard (Set.univ : Set G) * p| ≤
      ε * largestSumFreeCard (Set.univ : Set G) * p then 1 else 0)

private lemma goodMass_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    (p ε : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : goodMass (G := G) p ε ≤ 1 := by
  rw [← sum_mass (V := G) p]
  exact sum_le_sum fun S _ => mul_le_of_le_one_right (mass_nonneg hp hp' S) (by split <;> simp)

private lemma finite_error {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p ε r e t u η b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t)
    (hdens : (largestSumFreeCard (Set.univ : Set G) : ℝ) = r * Fintype.card G)
    (he : e ≤ ε * r)
    (hlo : t * (r - e) + (Real.exp (-t) - 1) * r ≤ -b)
    (hhi : b - t * (r + e) + (Real.exp t - 1) * (r + η) + Real.exp (-u) ≤ -b)
    (K : Finset G → Finset G) (hK : ∀ F, Disjoint F (K F) ∧
      ((K F).card : ℝ) ≤ (r + η) * Fintype.card G)
    (hcov : ∀ I : Finset G, IsSumFreeSet (I : Set G) → ∃ F ⊆ I, I ⊆ F ∪ K F ∧
      (t + u) * F.card ≤ b * (Fintype.card G * p)) :
    1 - goodMass (G := G) p ε ≤ 2 * Real.exp (-b * (Fintype.card G * p)) := by
  classical
  let N : ℝ := Fintype.card G
  let s := N * p
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hp
  obtain ⟨B, _, hB, hBc⟩ := exists_largest (Set.univ : Set G)
  have hBr : (B.card : ℝ) = r * N := by rw [hBc]; exact hdens
  let X (S : Finset G) := (largestSumFreeCard (S : Set G) : ℝ)
  let good (S : Finset G) : ℝ := if |X S - r * s| ≤ ε * r * s then 1 else 0
  let l := Real.exp (t * (r - e) * s)
  let h := Real.exp ((b - t * (r + e)) * s)
  let Z (S : Finset G) := ∑ F : Finset G, Real.exp (-u) ^ F.card * tilt F (K F) t S
  have hz (F S : Finset G) : 0 ≤ Real.exp (-u) ^ F.card * tilt F (K F) t S := by
    unfold tilt
    split <;> positivity
  -- The lower tail uses one maximum set. The upper tail uses the term indexed by the
  -- fingerprint of a maximum sum-free subset of the sample.
  have hpoint (S : Finset G) : 1 - good S ≤ l * tilt ∅ B (-t) S + h * Z S := by
    have hnn : 0 ≤ h * Z S :=
      mul_nonneg (Real.exp_pos _).le (sum_nonneg fun F _ => hz F S)
    have hlow : 0 ≤ l * tilt ∅ B (-t) S := by
      simp only [tilt, empty_subset, ↓reduceIte, l]
      positivity
    by_cases hg : |X S - r * s| ≤ ε * r * s
    · simpa [good, hg] using add_nonneg hlow hnn
    simp only [good, hg, ↓reduceIte, sub_zero]
    have he' := mul_le_mul_of_nonneg_right he hs
    rcases lt_or_ge (X S) ((r - e) * s) with hloS | hhiS
    · have hc : ((S ∩ B).card : ℝ) ≤ X S := by
        apply Nat.cast_le.mpr
        exact card_le_largest (B := S ∩ B) (Finset.coe_subset.mpr inter_subset_left)
          (fun x hx y hy hz => hB x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 (mem_inter.mp hz).2)
      have h₁ : 1 ≤ l * tilt ∅ B (-t) S := by
        simp only [l, tilt, empty_subset, ↓reduceIte, ← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hc.trans hloS.le))]
      linarith
    · have hhigh : (r + e) * s < X S := by
        by_contra! hh
        exact hg (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      obtain ⟨I, hIS, hI, hIc⟩ := exists_largest (S : Set G)
      obtain ⟨F, hFI, hcover, hcost⟩ := hcov I hI
      have hinc : I ⊆ F ∪ (S ∩ K F) := by
        intro x hx
        rcases mem_union.mp (hcover hx) with hxF | hxK
        · exact mem_union_left _ hxF
        · exact mem_union_right _ (mem_inter.mpr ⟨hIS hx, hxK⟩)
      have hcount : X S ≤ F.card + ((S ∩ K F).card : ℝ) := by
        dsimp [X]
        rw [← hIc]
        exact_mod_cast (card_le_card hinc).trans (card_union_le ..)
      have hwit := single_le_sum (s := (univ : Finset (Finset G))) (fun J _ => hz J S) (mem_univ F)
      have hFS : F ⊆ S := fun x hx => hIS (hFI hx)
      have h₁ : 1 ≤ h * (Real.exp (-u) ^ F.card * tilt F (K F) t S) := by
        simp only [h, tilt, hFS, ↓reduceIte, ← Real.exp_nat_mul, ← Real.exp_add,
          Real.one_le_exp_iff]
        change (t + u) * F.card ≤ b * s at hcost
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hhigh.le.trans hcount))]
      have := h₁.trans (mul_le_mul_of_nonneg_left hwit (Real.exp_pos _).le)
      change 1 ≤ h * Z S at this
      linarith
  have hgood : goodMass (G := G) p ε = ∑ S, mass p S * good S := by
    unfold goodMass
    simp only [good, X, s, N, hdens, mul_assoc]
  rw [hgood, ← sum_mass (V := G) p, ← sum_sub_distrib]
  calc
    _ ≤ ∑ S, (l * (mass p S * tilt ∅ B (-t) S) + h * (mass p S * Z S)) := by
      apply sum_le_sum
      intro S _
      have := mul_le_mul_of_nonneg_left (hpoint S) (mass_nonneg hp hp' S)
      linarith only [this]
    _ = l * (∑ S, mass p S * tilt ∅ B (-t) S) + h * (∑ S, mass p S * Z S) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ l * Real.exp ((Real.exp (-t) - 1) * p * B.card) +
        h * Real.exp ((Real.exp t - 1) * p * ((r + η) * N) + Real.exp (-u) * p * N) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa using tilt_bound p (-t) hp hp' (∅ : Finset G) B (by simp)
      · exact mul_le_mul_of_nonneg_left (total_tilt ht.le hp hp' K hK) (Real.exp_pos _).le
    _ ≤ _ := by
      change _ ≤ 2 * Real.exp (-b * s)
      rw [two_mul]
      apply add_le_add
      · dsimp only [l]
        rw [hBr, ← Real.exp_add, Real.exp_le_exp]
        dsimp [s] at *
        nlinarith only [mul_le_mul_of_nonneg_right hlo hs]
      · dsimp only [h]
        rw [← Real.exp_add, Real.exp_le_exp]
        dsimp [s] at *
        nlinarith only [mul_le_mul_of_nonneg_right hhi hs]

open Filter

-- The decidable equality instances are part of the theorem statement.
set_option linter.unusedDecidableInType false in
/-- **Random sum-free sets.** For a finite abelian group $G$ let $\mu(G)$ be the size of a
largest sum-free subset of $G$. Let $(G_n)_{n \ge 0}$ be finite abelian groups with
$|G_i| < |G_j|$ and $\mu(G_i)/|G_i| = \mu(G_j)/|G_j|$ whenever $i < j$. Then for every
$\varepsilon > 0$ there is $C > 0$ such that for every sequence $(p_n)$ in $[0, 1]$ with
$C |G_n|^{-1/2} \le p_n$ for all large enough $n$, the probability that the largest sum-free subset
of the binomial random subset $G_{n,p_n}$ has size within $\varepsilon \mu(G_n) p_n$ of
$\mu(G_n) p_n$ tends to $1$ as $n \to \infty$. Here $G_{n,p}$ contains each element of $G_n$
independently with probability $p$, so this probability is
$\sum_S p_n^{|S|} (1-p_n)^{|G_n|-|S|}$ over the subsets $S \subseteq G_n$ with that property.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 2 (`integers-2026-A97-thm-2`). -/
public theorem tendsto_prob_largestSumFreeCard_random (G : ℕ → Type)
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard : ∀ i j, i < j → Fintype.card (G i) < Fintype.card (G j))
    (hdens : ∀ i j, i < j →
      (largestSumFreeCard (Set.univ : Set (G i)) : ℝ) / Fintype.card (G i) =
        (largestSumFreeCard (Set.univ : Set (G j)) : ℝ) / Fintype.card (G j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → ℝ,
      (∀ᶠ n in atTop, C * (Fintype.card (G n) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ p n) →
      (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      Tendsto (fun n => ∑ S : Finset (G n),
          (p n) ^ S.card * (1 - p n) ^ (Fintype.card (G n) - S.card) *
            (if |(largestSumFreeCard (S : Set (G n)) : ℝ) -
                largestSumFreeCard (Set.univ : Set (G n)) * p n| ≤
                ε * largestSumFreeCard (Set.univ : Set (G n)) * p n then 1 else 0))
        atTop (nhds 1)
    := by
  classical
  let N (n : ℕ) : ℝ := Fintype.card (G n)
  let μ (n : ℕ) : ℝ := largestSumFreeCard (Set.univ : Set (G n))
  let r := μ 0 / N 0
  have hN (n : ℕ) : 0 < N n := Nat.cast_pos.mpr Fintype.card_pos
  have hμ (n : ℕ) : μ n = r * N n := by
    apply (div_eq_iff (hN n).ne').mp
    cases n with
    | zero => rfl
    | succ n => exact (hdens 0 (n + 1) (by omega)).symm
  have hr₀ : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (hN 0).le
  have hr₁ : r ≤ 1 := by
    obtain ⟨B, _, _, hB⟩ := exists_largest (Set.univ : Set (G 0))
    apply (div_le_iff₀ (hN 0)).mpr
    simpa [μ, N, ← hB] using (Nat.cast_le (α := ℝ)).mpr B.card_le_univ
  rcases hr₀.eq_or_lt with hr | hr
  · refine ⟨1, zero_lt_one, fun p _ _ => ?_⟩
    change Tendsto (fun n => goodMass (G := G n) (p n) ε) atTop (nhds 1)
    convert tendsto_const_nhds (x := (1 : ℝ)) using 1
    funext n
    have huniv : largestSumFreeCard (Set.univ : Set (G n)) = 0 := by
      have h := hμ n
      rw [← hr, zero_mul] at h
      exact_mod_cast (show (largestSumFreeCard (Set.univ : Set (G n)) : ℝ) = 0 from h)
    have hsub (S : Finset (G n)) : largestSumFreeCard (S : Set (G n)) = 0 := by
      obtain ⟨B, _, hB, hc⟩ := exists_largest (S : Set (G n))
      have h := card_le_largest (Set.subset_univ _) hB
      omega
    simpa [goodMass, huniv, hsub] using (sum_mass (V := G n) (p n))
  let e := min (ε * r) 1
  let t := e / 8
  let b := t ^ 2
  let u := - Real.log b
  have he : 0 < e := lt_min (mul_pos hε hr) zero_lt_one
  have he₁ : e ≤ 1 := min_le_right ..
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have hb : 0 < b := sq_pos_of_pos ht
  have hb₁ : b ≤ 1 := by dsimp [b]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hb.le hb₁)
  have hq : Real.exp (-u) = b := by simp [u, Real.exp_log hb]
  have hlo : t * (r - e) + (Real.exp (-t) - 1) * r ≤ -b := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -t) (by simpa [abs_of_pos ht]))).2
    have h' := mul_le_mul_of_nonneg_right h hr.le
    have h'' := mul_le_mul_of_nonneg_left hr₁ (sq_nonneg t)
    dsimp [b, t] at *
    nlinarith
  have hhi : b - t * (r + e) + (Real.exp t - 1) * (r + t) + Real.exp (-u) ≤ -b := by
    rw [hq]
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (by simpa [abs_of_pos ht]))).2
    have h' := mul_le_mul_of_nonneg_right h (add_nonneg hr.le ht.le)
    have h'' := mul_le_mul_of_nonneg_left hr₁ (sq_nonneg t)
    have h''' := mul_le_mul_of_nonneg_left ht₁ (sq_nonneg t)
    dsimp [b, t] at *
    nlinarith
  obtain ⟨L, hL, hcontainers⟩ := small_fingerprints.{0} t ht
  let C := (t + u) * L / b
  have hC : 0 < C := div_pos (mul_pos (add_pos_of_pos_of_nonneg ht hu) hL) hb
  refine ⟨C, hC, fun p hp hprob => ?_⟩
  have hrate : ∀ᶠ n in atTop, C * Real.sqrt (N n) ≤ N n * p n := by
    filter_upwards [hp] with n hn
    change C * (N n) ^ (-(1 / 2 : ℝ)) ≤ p n at hn
    rw [Real.rpow_neg (hN n).le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hn
    have hn' := (div_le_iff₀ (Real.sqrt_pos.mpr (hN n))).mp hn
    have h := mul_le_mul_of_nonneg_right hn' (Real.sqrt_nonneg (N n))
    calc
      _ ≤ p n * Real.sqrt (N n) * Real.sqrt (N n) := h
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (hN n).le, mul_comm]
  have htop : Tendsto N atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_atTop (fun _ _ hij => hcard _ _ hij))
  have hs := tendsto_atTop_mono' atTop hrate
    ((Real.tendsto_sqrt_atTop.comp htop).const_mul_atTop hC)
  have hdec : Tendsto (fun n => Real.exp (-b * (N n * p n))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  change Tendsto (fun n => goodMass (G := G n) (p n) ε) atTop (nhds 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => 1 - 2 * Real.exp (-b * (N n * p n))) ?_ tendsto_const_nhds ?_
    (.of_forall fun n => goodMass_le_one _ _ (hprob n).1 (hprob n).2)
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdec.const_mul 2))
  · filter_upwards [hrate] with n hn
    obtain ⟨K, hK⟩ := hcontainers (G n)
    let K' (F : Finset (G n)) := if Disjoint F (K F) ∧ ((K F).card : ℝ) ≤ (r + t) * N n
      then K F else ∅
    have hK' (F : Finset (G n)) : Disjoint F (K' F) ∧ ((K' F).card : ℝ) ≤ (r + t) * N n := by
      dsimp [K']
      split
      · assumption
      · simp [mul_nonneg (add_nonneg hr.le ht.le) (hN n).le]
    have hbound := finite_error (G := G n) (ε := ε) (p := p n)
      (hprob n).1 (hprob n).2 ht (hμ n) (min_le_left .. : e ≤ ε * r) hlo hhi K' hK' (by
        intro I hi
        obtain ⟨F, hFI, hcov, hd, hsize, hcount⟩ := hK I hi
        have hsize' : ((K F).card : ℝ) ≤ (r + t) * N n := by
          change _ ≤ μ n + t * N n at hsize
          simpa [hμ, add_mul] using hsize
        refine ⟨F, hFI, by simpa [K', hd, hsize'] using hcov, ?_⟩
        calc
          (t + u) * F.card ≤ (t + u) * (L * Real.sqrt (N n)) :=
            mul_le_mul_of_nonneg_left hcount (add_nonneg ht.le hu)
          _ = b * (C * Real.sqrt (N n)) := by dsimp [C]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hn hb.le)
    change 1 - goodMass (G := G n) (p n) ε ≤ 2 * Real.exp (-b * (N n * p n)) at hbound
    linarith

end MetaMathlibExt
