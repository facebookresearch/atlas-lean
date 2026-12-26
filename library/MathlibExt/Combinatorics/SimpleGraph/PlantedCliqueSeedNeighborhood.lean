/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common neighborhood of a planted seed

In the planted-clique law, a fixed seed `T ⊆ S` retains every vertex in `S \ T`. Each outside
vertex survives exactly when its block of seed edges is present. The blocks are disjoint, so
the outside indicators are independent, each of mean `1 / 2 ^ T.card`. We also separate this
exposure from the edges that do not touch the seed.

The decomposition and the indicator means identify the expected count. The two tail lemmas
bound the probability of reaching the mean plus any nonnegative real deviation, and of reaching
`|S| + 2*n/2^|T|`, respectively. For the remaining edges, the induced-graph factorization gives
the law on each fixed neighborhood outcome without needing to condition on a null event.

The planted model and the use of common neighborhoods for recovery follow Noga Alon,
Michael Krivelevich and Benny Sudakov, *Finding a large hidden clique in a random graph*,
Random Structures & Algorithms 13(3–4), 1998. The tail estimates use
`MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le`.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace SimpleGraph

variable {n : ℕ}

@[expose] public section

/-- The vertices outside `T` adjacent to every vertex of `T`.
The empty seed retains all vertices. -/
noncomputable def plantedCliqueModel_seedNeighborhood (T : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ T ∧ ∀ u ∈ T, G.Adj v u

@[simp]
lemma plantedCliqueModel_seedNeighborhood_mem {T : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {v : Fin n} : v ∈ plantedCliqueModel_seedNeighborhood T G ↔
      v ∉ T ∧ ∀ u ∈ T, G.Adj v u := by
  classical
  simp [plantedCliqueModel_seedNeighborhood]

/-- The real-valued indicator that `v` belongs to the seed's common neighborhood. -/
noncomputable def plantedCliqueModel_seedNeighborhoodIndicator (T : Finset (Fin n)) (v : Fin n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  {H | v ∈ plantedCliqueModel_seedNeighborhood T H}.indicator (fun _ ↦ 1) G

end

private local instance graphSingleton {V : Type*} [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have h : edgeSet ⁻¹' {G.edgeSet} = {G} := by ext H; simp [edgeSet_injective.eq_iff]
    rw [← h]
    exact measurable_edgeSet (measurableSet_singleton _)

private noncomputable def fair : I := ⟨1 / 2, by norm_num, by norm_num⟩

private abbrev Coordinates (V : Type*) := Sym2 V → Prop

private noncomputable abbrev edgeCoin {V : Type*} (e : Sym2 V) : Measure Prop :=
  bernoulliMeasure (¬ e.IsDiag) False fair

private noncomputable abbrev edgeLaw (V : Type*) : Measure (Coordinates V) :=
  Measure.infinitePi edgeCoin

private def fromCoordinates {V : Type*} (ω : Coordinates V) : SimpleGraph V :=
  fromEdgeSet {e | ω e}

private def forceClique {V : Type*} (A : Set V) (G : SimpleGraph V) : SimpleGraph V :=
  G ⊔ (⊤ : SimpleGraph A).spanningCoe

private lemma forceClique_adj {V : Type*} {A : Set V} {G : SimpleGraph V} {v u : V} :
    (forceClique A G).Adj v u ↔ G.Adj v u ∨ (v ∈ A ∧ u ∈ A ∧ v ≠ u) := by
  rw [forceClique, sup_adj, map_adj']
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hne, a, b, -, rfl, rfl⟩
    exact ⟨a.2, b.2, hne⟩
  · rintro ⟨hv, hu, hne⟩
    exact ⟨hne, ⟨v, hv⟩, ⟨u, hu⟩, (top_adj ..).2 (hne ∘ congrArg Subtype.val), rfl, rfl⟩

private def sample (S : Finset (Fin n)) (ω : Coordinates (Fin n)) : SimpleGraph (Fin n) :=
  forceClique (S : Set (Fin n)) (fromCoordinates ω)

private noncomputable abbrev plantedMeasure (S : Finset (Fin n)) :
    Measure (SimpleGraph (Fin n)) := ((plantedCliqueModel n).conditionalLaw S).toMeasure

private lemma binomialRandom_coordinates (V : Type*) [Finite V] :
    binomialRandom V fair = (edgeLaw V).map fromCoordinates := by
  have hm : Measurable (fun ω : Coordinates V ↦ {e | ω e}) :=
    MeasurableEquiv.setOfPred.measurable
  rw [binomialRandom_eq_map, setBernoulli_eq_map, Measure.map_map measurable_fromEdgeSet hm]
  rfl

private lemma plantedMeasure_coordinates (S : Finset (Fin n)) :
    plantedMeasure S = (edgeLaw (Fin n)).map (sample S) := by
  change ((plantedCliqueModel n).conditionalLaw S).toMeasure = _
  rw [(plantedCliqueModel n).conditionalLaw_eq_map S,
    ← PMF.toMeasure_map _ _ (measurable_of_finite _), (plantedCliqueModel n).nullLaw_toMeasure]
  change (binomialRandom (Fin n) fair).map (forceClique (S : Set (Fin n))) = _
  rw [binomialRandom_coordinates, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  rfl

private abbrev Outside (S : Finset (Fin n)) := ↥(Sᶜ : Finset (Fin n))

private def crossEdge (S T : Finset (Fin n)) (p : Outside S × ↥T) : Sym2 (Fin n) :=
  s((p.1 : Fin n), (p.2 : Fin n))

private lemma outside_not_mem {S : Finset (Fin n)} (v : Outside S) : (v : Fin n) ∉ S :=
  Finset.mem_compl.mp v.2

private lemma crossEdge_injective {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    Function.Injective (crossEdge S T) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with h' | h'
  · exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)
  · exact (outside_not_mem p.1 (h'.1 ▸ hTS q.2.2)).elim

private lemma cross_ne {S T : Finset (Fin n)} (hTS : T ⊆ S) (v : Outside S) (u : ↥T) :
    (v : Fin n) ≠ (u : Fin n) :=
  fun h ↦ outside_not_mem v (h ▸ hTS u.2)

private lemma sample_survives {S T : Finset (Fin n)} (hTS : T ⊆ S) (v : Outside S)
    (ω : Coordinates (Fin n)) :
    (v : Fin n) ∈ plantedCliqueModel_seedNeighborhood T (sample S ω) ↔
      ∀ u : ↥T, ω (crossEdge S T (v, u)) := by
  have hv := outside_not_mem v
  rw [plantedCliqueModel_seedNeighborhood_mem]
  refine ⟨fun h u ↦ ?_, fun h ↦ ⟨fun ht ↦ hv (hTS ht), fun u hu ↦ ?_⟩⟩
  · rcases forceClique_adj.mp (h.2 u u.2) with ha | ha
    · exact ((fromEdgeSet_adj _).mp ha).1
    · exact (hv ha.1).elim
  · exact forceClique_adj.mpr (.inl ((fromEdgeSet_adj _).mpr
      ⟨h ⟨u, hu⟩, cross_ne hTS v ⟨u, hu⟩⟩))

private lemma sample_keeps {S T : Finset (Fin n)} (hTS : T ⊆ S) (ω : Coordinates (Fin n)) :
    S \ T ⊆ plantedCliqueModel_seedNeighborhood T (sample S ω) := by
  intro v hv
  obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.mp hv
  exact plantedCliqueModel_seedNeighborhood_mem.mpr
    ⟨hvT, fun u hu ↦ forceClique_adj.mpr (.inr ⟨hvS, hTS hu, fun h ↦ hvT (h ▸ hu)⟩)⟩

private noncomputable abbrev fairProp : Measure Prop := bernoulliMeasure True False fair

private lemma fair_cross {S T : Finset (Fin n)} (hTS : T ⊆ S) (v : Outside S) (u : ↥T) :
    edgeCoin (crossEdge S T (v, u)) = fairProp := by
  have hd : ¬ (crossEdge S T (v, u)).IsDiag := fun hd ↦ cross_ne hTS v u (Sym2.mk_isDiag_iff.mp hd)
  simp [edgeCoin, hd]

private def seedRows (S T : Finset (Fin n)) (ω : Coordinates (Fin n)) (v : Outside S) (u : ↥T) :
    Prop := ω (crossEdge S T (v, u))

private lemma seedRows_law {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    (edgeLaw (Fin n)).map (seedRows S T) =
      Measure.infinitePi (fun _ : Outside S ↦ Measure.infinitePi (fun _ : ↥T ↦ fairProp)) := by
  let project : Coordinates (Fin n) → (Outside S × ↥T → Prop) := fun ω p ↦ ω (crossEdge S T p)
  have hp : (edgeLaw (Fin n)).map project =
      Measure.infinitePi (fun _ : Outside S × ↥T ↦ fairProp) := by
    change (Measure.infinitePi edgeCoin).map project = _
    rw [Measure.map_infinitePi_infinitePi_of_inj (crossEdge_injective hTS)]
    congrm Measure.infinitePi (fun p ↦ ?_)
    exact fair_cross hTS p.1 p.2
  change (edgeLaw (Fin n)).map (MeasurableEquiv.curry (Outside S) T Prop ∘ project) = _
  rw [← Measure.map_map (MeasurableEquiv.curry (Outside S) T Prop).measurable
    (measurable_of_finite project), hp]
  exact Measure.infinitePi_map_curry (fun _ _ ↦ fairProp)

private noncomputable def rowIndicator {T : Finset (Fin n)} (x : ↥T → Prop) : ℝ := by
  classical
  exact if ∀ u, x u then 1 else 0

private lemma indicator_sample {S T : Finset (Fin n)} (hTS : T ⊆ S) (v : Outside S)
    (ω : Coordinates (Fin n)) :
    plantedCliqueModel_seedNeighborhoodIndicator T v (sample S ω) =
      rowIndicator (seedRows S T ω v) := by
  let A : Set (SimpleGraph (Fin n)) := {G | (v : Fin n) ∈ plantedCliqueModel_seedNeighborhood T G}
  have hA : sample S ω ∈ A ↔ ∀ u, seedRows S T ω v u := sample_survives hTS v ω
  change A.indicator (fun _ ↦ (1 : ℝ)) (sample S ω) = _
  unfold rowIndicator
  by_cases h : ∀ u, seedRows S T ω v u
  · rw [Set.indicator_of_mem (hA.mpr h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (fun ha ↦ h (hA.mp ha)), ite_eq_right h]

private lemma iIndepFun_map_iff' {Ω Γ ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace β] {μ : Measure Ω} {f : Ω → Γ} {X : ι → Γ → β}
    (hf : Measurable f) (hX : ∀ i, Measurable (X i)) :
    iIndepFun X (μ.map f) ↔ iIndepFun (fun i ↦ X i ∘ f) μ := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hmap (A : Finset ι) (E : ι → Set β) (hE : ∀ i ∈ A, MeasurableSet (E i)) :
      ((μ.map f) (⋂ i ∈ A, X i ⁻¹' E i) = ∏ i ∈ A, (μ.map f) (X i ⁻¹' E i)) ↔
        (μ (⋂ i ∈ A, (X i ∘ f) ⁻¹' E i) = ∏ i ∈ A, μ ((X i ∘ f) ⁻¹' E i)) := by
    have hprod : (∏ i ∈ A, (μ.map f) (X i ⁻¹' E i)) = ∏ i ∈ A, μ ((X i ∘ f) ⁻¹' E i) :=
      Finset.prod_congr rfl fun i hi ↦ Measure.map_apply hf (hX i (hE i hi))
    have hInter : MeasurableSet (⋂ i ∈ A, X i ⁻¹' E i) :=
      MeasurableSet.biInter A.countable_toSet (fun i hi ↦ hX i (hE i hi))
    rw [hprod, Measure.map_apply hf hInter]
    simp only [Set.preimage_iInter, Set.preimage_comp]
  exact ⟨fun h A E hE ↦ (hmap A E hE).1 (h A hE), fun h A E hE ↦ (hmap A E hE).2 (h A hE)⟩

public section

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
the common-neighborhood membership indicators for vertices outside `S` are jointly independent. -/
lemma plantedCliqueModel_seedNeighborhood_iIndepFun {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    iIndepFun (fun v : ↥(Sᶜ : Finset (Fin n)) ↦ plantedCliqueModel_seedNeighborhoodIndicator T v)
      (((plantedCliqueModel n).conditionalLaw S).toMeasure) := by
  have h : iIndepFun (fun (v : Outside S) (x : Outside S → ↥T → Prop) ↦ rowIndicator (x v))
      ((edgeLaw (Fin n)).map (seedRows S T)) := by
    rw [seedRows_law hTS]
    exact iIndepFun_infinitePi (X := fun _ ↦ rowIndicator) (fun _ ↦ measurable_of_finite _)
  have hr := (iIndepFun_map_iff' (measurable_of_finite (seedRows S T))
    (fun _ ↦ measurable_of_finite _)).mp h
  change iIndepFun _ (plantedMeasure S)
  rw [plantedMeasure_coordinates, iIndepFun_map_iff' (measurable_of_finite (sample S))
    (fun _ ↦ measurable_of_finite _)]
  exact hr.congr (fun v ↦ Filter.Eventually.of_forall (indicator_sample hTS v · |>.symm))

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
a vertex `v ∉ S` belongs to the common neighborhood of `T` with probability `(1 / 2)^|T|`.
This probability is one when `T` is empty. -/
lemma plantedCliqueModel_seedNeighborhood_survival {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (v : Fin n) (hv : v ∉ S) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure
      {G | v ∈ plantedCliqueModel_seedNeighborhood T G} = (1 / 2 : ℝ≥0∞) ^ T.card := by
  let v' : Outside S := ⟨v, Finset.mem_compl.mpr hv⟩
  let E : Set (↥T → Prop) := Set.univ.pi (fun _ ↦ ({True} : Set Prop))
  have hE : MeasurableSet E := MeasurableSet.univ_pi (fun _ ↦ measurableSet_singleton _)
  have hproj : (edgeLaw (Fin n)).map (fun ω ↦ seedRows S T ω v') =
      Measure.infinitePi (fun _ : ↥T ↦ fairProp) := by
    change (edgeLaw (Fin n)).map ((fun x : Outside S → ↥T → Prop ↦ x v') ∘ seedRows S T) = _
    rw [← Measure.map_map (measurable_pi_apply v') (measurable_of_finite _), seedRows_law hTS,
      Measure.infinitePi_map_eval]
  change plantedMeasure S _ = _
  rw [plantedMeasure_coordinates,
    Measure.map_apply (measurable_of_finite (sample S)) MeasurableSet.of_discrete]
  have heq : sample S ⁻¹' {G | v ∈ plantedCliqueModel_seedNeighborhood T G} =
      (fun ω ↦ seedRows S T ω v') ⁻¹' E := by
    ext ω
    change ((v' : Fin n) ∈ plantedCliqueModel_seedNeighborhood T (sample S ω)) ↔ _
    simpa [E, seedRows] using sample_survives hTS v' ω
  rw [heq, ← Measure.map_apply (measurable_of_finite _) hE, hproj,
    Measure.infinitePi_eq_pi, Measure.pi_pi]
  have hcoin : fairProp ({True} : Set Prop) = (1 / 2 : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem fair (measurableSet_singleton _)
      (Set.mem_singleton _) (by simp)]
    have hhalf : toNNReal fair = (1 / 2 : NNReal) := by ext; norm_num [fair]
    rw [hhalf, ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat]
  simp only [E, hcoin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
the real indicator that `v ∉ S` belongs to the common neighborhood of `T`
has expectation `1 / 2^|T|` for each such vertex `v`. -/
lemma plantedCliqueModel_seedNeighborhood_indicator_mean {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (v : Fin n) (hv : v ∉ S) :
    ∫ G, plantedCliqueModel_seedNeighborhoodIndicator T v G
      ∂((plantedCliqueModel n).conditionalLaw S).toMeasure = 1 / (2 : ℝ) ^ T.card := by
  change (∫ G, ({H | v ∈ plantedCliqueModel_seedNeighborhood T H} :
    Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G ∂plantedMeasure S) = _
  rw [integral_indicator_one MeasurableSet.of_discrete, Measure.real,
    plantedCliqueModel_seedNeighborhood_survival hTS v hv, ENNReal.toReal_pow, ENNReal.toReal_div]
  simp

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
the common neighborhood of `T` almost surely contains `S \ T`. Its size is
`|S| - |T|` plus the sum of the `n - |S|` survival indicators for vertices outside `S`. -/
lemma plantedCliqueModel_seedNeighborhood_decomposition {S T : Finset (Fin n)} (hTS : T ⊆ S) :
    ∀ᵐ G ∂((plantedCliqueModel n).conditionalLaw S).toMeasure,
      S \ T ⊆ plantedCliqueModel_seedNeighborhood T G ∧
      ((plantedCliqueModel_seedNeighborhood T G).card : ℝ) =
        ((S.card - T.card : ℕ) : ℝ) +
          ∑ v : ↥(Sᶜ : Finset (Fin n)), plantedCliqueModel_seedNeighborhoodIndicator T v G := by
  classical
  change ∀ᵐ G ∂plantedMeasure S, _
  rw [plantedMeasure_coordinates, ae_map_iff (measurable_of_finite (sample S)).aemeasurable
    (MeasurableSet.of_discrete)]
  filter_upwards [] with ω
  let N := plantedCliqueModel_seedNeighborhood T (sample S ω)
  have hkeep : S \ T ⊆ N := sample_keeps hTS ω
  refine ⟨hkeep, ?_⟩
  change (N.card : ℝ) = _
  have hplant : N ∩ S = S \ T := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2, (plantedCliqueModel_seedNeighborhood_mem.mp h.1).1⟩,
      fun h ↦ ⟨hkeep (Finset.mem_sdiff.mpr h), h.1⟩⟩
  have houtside : N \ S = Sᶜ.filter (· ∈ N) := by
    ext v
    simp [and_comm]
  have hsum : ((N \ S).card : ℝ) =
      ∑ v : Outside S, plantedCliqueModel_seedNeighborhoodIndicator T v (sample S ω) := by
    rw [houtside, Finset.sum_coe_sort Sᶜ
      (fun v ↦ plantedCliqueModel_seedNeighborhoodIndicator T v (sample S ω))]
    simp only [plantedCliqueModel_seedNeighborhoodIndicator, Set.indicator, Set.mem_ofPred_eq]
    change (((Sᶜ.filter (· ∈ N)).card : ℕ) : ℝ) =
      ∑ v ∈ Sᶜ, if v ∈ N then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp
  rw [← Finset.card_inter_add_card_sdiff N S, Nat.cast_add, hplant,
    Finset.card_sdiff_of_subset hTS, hsum]

/-- In the fair planted-clique model on `Fin n` with fixed planted set `S` and seed `T ⊆ S`,
assume `|S| < n` and set `m = n - |S|`. For every real `ε ≥ 0`,
`Pr[|N(T)| ≥ |S| - |T| + m / 2^|T| + ε] ≤ exp(-2 ε² / m)`,
where `N(T)` denotes the common neighborhood of `T`. -/
lemma plantedCliqueModel_seedNeighborhood_tail {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (hS : S.card < n) {ε : ℝ} (hε : 0 ≤ ε) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure.real
      {G | ((S.card - T.card : ℕ) : ℝ) + ((n - S.card : ℕ) : ℝ) / (2 : ℝ) ^ T.card + ε ≤
        (plantedCliqueModel_seedNeighborhood T G).card} ≤
      Real.exp (-2 * ε ^ 2 / ((n - S.card : ℕ) : ℝ)) := by
  let m := n - S.card
  let p := (2 : ℝ) ^ T.card
  let μ := plantedMeasure S
  let e : Outside S ≃ Fin m := Finset.equivFinOfCardEq (by simp [m, Finset.card_compl])
  let Y (i : Fin m) := plantedCliqueModel_seedNeighborhoodIndicator T (e.symm i : Fin n)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
  have hindep : iIndepFun Y μ :=
    (plantedCliqueModel_seedNeighborhood_iIndepFun hTS).precomp e.symm.injective
  have hy : ∀ i, ∀ᵐ G ∂μ, Y i G ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [] with G
    let E : Set (SimpleGraph (Fin n)) :=
      {H | (e.symm i : Fin n) ∈ plantedCliqueModel_seedNeighborhood T H}
    change E.indicator (fun _ ↦ (1 : ℝ)) G ∈ Set.Icc (0 : ℝ) 1
    by_cases h : G ∈ E
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  have hmean : ∀ i, ∫ G, Y i G ∂μ = 1 / p := fun i ↦
    plantedCliqueModel_seedNeighborhood_indicator_mean hTS _ (outside_not_mem (e.symm i))
  have hbound := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hindep
    (fun i ↦ (measurable_of_finite (Y i)).aemeasurable) hy (div_nonneg hε hm.le)
  have hevent :
      {G | ((S.card - T.card : ℕ) : ℝ) + (m : ℝ) / p + ε ≤
        (plantedCliqueModel_seedNeighborhood T G).card} =ᵐ[μ]
      {G | ε / (m : ℝ) ≤ (1 / (m : ℝ)) * ∑ i, Y i G - (1 / (m : ℝ)) * ∑ i, ∫ H, Y i H ∂μ} := by
    filter_upwards [plantedCliqueModel_seedNeighborhood_decomposition hTS] with G hG
    have hsum : (∑ i, Y i G) =
        ∑ v : Outside S, plantedCliqueModel_seedNeighborhoodIndicator T v G :=
      e.symm.sum_comp (fun v ↦ plantedCliqueModel_seedNeighborhoodIndicator T v G)
    have hmeans : (∑ i, ∫ H, Y i H ∂μ) = (m : ℝ) / p := by
      simp [hmean, nsmul_eq_mul, div_eq_mul_inv]
    rw [hG.2, ← hsum, hmeans, ← mul_sub, one_div, ← div_eq_inv_mul,
      div_le_div_iff_of_pos_right hm]
    constructor <;> intro h <;> linarith
  change μ.real _ ≤ _
  rw [Measure.real, measure_congr hevent, ← Measure.real]
  refine hbound.trans (le_of_eq ?_)
  congr 1
  change -2 * (m : ℝ) * (ε / (m : ℝ)) ^ 2 / (1 - 0) ^ 2 = -2 * ε ^ 2 / (m : ℝ)
  simp only [sub_zero, one_pow, div_one]
  field_simp [hm.ne']

/-- In the fair planted-clique model on `Fin n` with fixed planted set `S` and seed `T ⊆ S`,
assume `|S| < n`. The probability that the common neighborhood of `T` has at least
`|S| + 2*n/2^|T|` vertices is at most `exp (-2*n/4^|T|)`. -/
lemma plantedCliqueModel_seedNeighborhood_large_tail {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (hS : S.card < n) :
    ((plantedCliqueModel n).conditionalLaw S).toMeasure.real
      {G | (S.card : ℝ) + 2 * (n : ℝ) / (2 : ℝ) ^ T.card ≤
        (plantedCliqueModel_seedNeighborhood T G).card} ≤ Real.exp (-2 * (n : ℝ) / 4 ^ T.card) := by
  let m : ℝ := (n - S.card : ℕ)
  let p : ℝ := 2 ^ T.card
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
  have hmle : m ≤ n := by
    change ((n - S.card : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast Nat.sub_le n S.card
  have hp : 0 < p := by dsimp [p]; positivity
  have hcenter : ((S.card - T.card : ℕ) : ℝ) ≤ S.card := by
    exact_mod_cast Nat.sub_le S.card T.card
  have htail := plantedCliqueModel_seedNeighborhood_tail hTS hS
    (ε := n / p) (div_nonneg (Nat.cast_nonneg n) hp.le)
  refine (measureReal_mono ?_).trans (htail.trans ?_)
  · intro G hG
    change (S.card : ℝ) + 2 * n / p ≤ (plantedCliqueModel_seedNeighborhood T G).card at hG
    change ((S.card - T.card : ℕ) : ℝ) + m / p + n / p ≤
      (plantedCliqueModel_seedNeighborhood T G).card
    have hmp : m / p ≤ n / p := div_le_div_of_nonneg_right hmle hp.le
    have htwo : 2 * (n : ℝ) / p = n / p + n / p := by ring
    rw [htwo] at hG
    linarith
  · apply Real.exp_le_exp.mpr
    have hpow : (4 : ℝ) ^ T.card = p ^ 2 := by
      rw [pow_two, show p = (2 : ℝ) ^ T.card from rfl, ← mul_pow]
      norm_num
    have hdev : (n : ℝ) ≤ (n : ℝ) ^ 2 / m := by
      apply (le_div_iff₀ hm).2
      simpa [pow_two] using mul_le_mul_of_nonneg_left hmle (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    rw [hpow]
    change -2 * ((n : ℝ) / p) ^ 2 / m ≤ -2 * (n : ℝ) / p ^ 2
    calc
      _ = (-2 / p ^ 2) * ((n : ℝ) ^ 2 / m) := by rw [div_pow]; ring
      _ ≤ (-2 / p ^ 2) * (n : ℝ) :=
        mul_le_mul_of_nonpos_left hdev (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg p))
      _ = _ := by ring

end

private def restrictCoordinates {V : Type*} (U : Set V) (ω : Coordinates V) : Coordinates U :=
  fun e ↦ ω (e.map Subtype.val)

private lemma induce_fromCoordinates {V : Type*} (U : Set V) (ω : Coordinates V) :
    (fromCoordinates ω).induce U = fromCoordinates (restrictCoordinates U ω) := by
  ext u v
  simp only [induce_adj, fromCoordinates, fromEdgeSet_adj, Set.mem_ofPred_eq,
    restrictCoordinates, Sym2.map_mk, Subtype.coe_injective.ne_iff]

private lemma induce_forceClique {V : Type*} (A U : Set V) (G : SimpleGraph V) :
    (forceClique A G).induce U = forceClique {u : U | (u : V) ∈ A} (G.induce U) := by
  ext u v
  simp only [induce_adj, forceClique_adj, Set.mem_ofPred_eq, Subtype.coe_injective.ne_iff]

private lemma restrictCoordinates_law {V : Type*} (U : Set V) :
    (edgeLaw V).map (restrictCoordinates U) = edgeLaw U := by
  change (Measure.infinitePi edgeCoin).map (fun ω (e : Sym2 U) ↦ ω (e.map Subtype.val)) =
    Measure.infinitePi edgeCoin
  rw [Measure.map_infinitePi_infinitePi_of_inj (Sym2.map.injective Subtype.val_injective)]
  congrm Measure.infinitePi (fun e ↦ ?_)
  simp only [Sym2.isDiag_map Subtype.val_injective]

private lemma plantedMeasure_induce (S U : Finset (Fin n)) :
    (plantedMeasure S).map (fun G ↦ G.induce (U : Set (Fin n))) =
      (binomialRandom (U : Set (Fin n)) fair).map
        (forceClique {u : ↥(U : Set (Fin n)) | (u : Fin n) ∈ S}) := by
  let A : Set (U : Set (Fin n)) := {u | (u : Fin n) ∈ S}
  have hcomp : (fun G : SimpleGraph (Fin n) ↦ G.induce (U : Set (Fin n))) ∘ sample S =
      (forceClique A ∘ fromCoordinates) ∘ restrictCoordinates (U : Set (Fin n)) := by
    funext ω
    simp only [Function.comp_apply, sample, induce_forceClique, induce_fromCoordinates, A,
      Finset.mem_coe]
  rw [plantedMeasure_coordinates, Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    restrictCoordinates_law, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    ← binomialRandom_coordinates]

-- Restricting a product sample to disjoint sets of coordinates gives independent tuples.
-- Extend each tuple arbitrarily (here by `False`) to apply its functional on the full space.
private lemma indepFun_of_disjoint_coordinates {V X Y : Type*} [Finite V]
    [MeasurableSpace X] [MeasurableSpace Y] {A B : Set (Sym2 V)} (hAB : Disjoint A B)
    {f : Coordinates V → X} {g : Coordinates V → Y}
    (hf : ∀ ω ω', (∀ e ∈ A, ω e = ω' e) → f ω = f ω')
    (hg : ∀ ω ω', (∀ e ∈ B, ω e = ω' e) → g ω = g ω') :
    IndepFun f g (edgeLaw V) := by
  let extend (D : Set (Sym2 V)) (x : D → Prop) (e : Sym2 V) : Prop := ∃ h : e ∈ D, x ⟨e, h⟩
  have hcoordinates : iIndepFun (fun e (ω : Coordinates V) ↦ ω e) (edgeLaw V) :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have h := (hcoordinates.indepFun_set A B hAB (fun e ↦ measurable_pi_apply e)).comp
    (φ := f ∘ extend A) (ψ := g ∘ extend B) (measurable_of_finite _) (measurable_of_finite _)
  refine h.congr (Filter.Eventually.of_forall fun ω ↦ hf _ _ ?_)
    (Filter.Eventually.of_forall fun ω ↦ hg _ _ ?_)
  all_goals
    intro e he
    simp [extend, he]

private lemma sample_neighborhood_indep_induce {S T U : Finset (Fin n)} (hTS : T ⊆ S)
    (hUT : Disjoint U T) :
    IndepFun (fun ω ↦ plantedCliqueModel_seedNeighborhood T (sample S ω))
      (fun ω ↦ (sample S ω).induce (U : Set (Fin n))) (edgeLaw (Fin n)) := by
  let A := Set.range (crossEdge S T)
  let B := Set.range (Sym2.map (Subtype.val : ↥(U : Set (Fin n)) → Fin n))
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨v, u⟩, rfl⟩ ⟨e, he⟩
    have hu : (u : Fin n) ∈ Sym2.map (Subtype.val : ↥(U : Set (Fin n)) → Fin n) e := by
      rw [he]; exact Sym2.mem_mk_right _ _
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.mp hu
    exact Finset.disjoint_left.mp hUT (ha ▸ a.2) u.2
  refine indepFun_of_disjoint_coordinates hAB ?_ ?_
  · intro ω ω' hω
    ext v
    by_cases hv : v ∈ S
    · by_cases ht : v ∈ T
      · simp [plantedCliqueModel_seedNeighborhood_mem, ht]
      · exact iff_of_true (sample_keeps hTS ω (Finset.mem_sdiff.mpr ⟨hv, ht⟩))
          (sample_keeps hTS ω' (Finset.mem_sdiff.mpr ⟨hv, ht⟩))
    · let v' : Outside S := ⟨v, Finset.mem_compl.mpr hv⟩
      change ((v' : Fin n) ∈ plantedCliqueModel_seedNeighborhood T (sample S ω)) ↔
        ((v' : Fin n) ∈ plantedCliqueModel_seedNeighborhood T (sample S ω'))
      simp only [sample_survives hTS]
      exact forall_congr' fun u ↦ Iff.of_eq (hω _ ⟨(v', u), rfl⟩)
  · intro ω ω' hω
    simp only [sample, induce_forceClique, induce_fromCoordinates]
    congr 2
    funext e
    exact hω _ ⟨e, rfl⟩

public section

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
the graph induced on any fixed vertex set `U` disjoint from `T` is independent of the
common neighborhood of `T`. In particular, one can take `U` to be the complement of `T`. -/
lemma plantedCliqueModel_seedNeighborhood_indep_induce {S T U : Finset (Fin n)} (hTS : T ⊆ S)
    (hUT : Disjoint U T) :
    IndepFun (plantedCliqueModel_seedNeighborhood T) (fun G ↦ G.induce (U : Set (Fin n)))
      (((plantedCliqueModel n).conditionalLaw S).toMeasure) := by
  change IndepFun _ _ (plantedMeasure S)
  rw [plantedMeasure_coordinates, indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hN : Measurable (plantedCliqueModel_seedNeighborhood T) := measurable_of_finite _
  have hI : Measurable (fun G : SimpleGraph (Fin n) ↦ G.induce (U : Set (Fin n))) :=
    measurable_of_finite _
  rw [Measure.map_apply (measurable_of_finite (sample S)) ((hN hA).inter (hI hB)),
    Measure.map_apply (measurable_of_finite (sample S)) (hN hA),
    Measure.map_apply (measurable_of_finite (sample S)) (hI hB), Set.preimage_inter]
  exact (sample_neighborhood_indep_induce hTS hUT).measure_inter_preimage_eq_mul A B hA hB

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
fix a set `U` disjoint from `T` and an event on the graph induced on `U`. The probability of
this event jointly with `N(T) = U` is `Pr[N(T) = U]` times its probability in a fresh fair
binomial graph on `U` with the clique on `U ∩ S` forced. Here `N(T)` is the common neighborhood
of `T`. The identity also holds when `Pr[N(T) = U] = 0`. -/
lemma plantedCliqueModel_seedNeighborhood_induce_factor {S T U : Finset (Fin n)} (hTS : T ⊆ S)
    (hUT : Disjoint U T) (E : Set (SimpleGraph (U : Set (Fin n)))) :
    let μ := ((plantedCliqueModel n).conditionalLaw S).toMeasure
    let A : Set (U : Set (Fin n)) := {u | (u : Fin n) ∈ S}
    μ {G | plantedCliqueModel_seedNeighborhood T G = U ∧ G.induce (U : Set (Fin n)) ∈ E} =
      μ {G | plantedCliqueModel_seedNeighborhood T G = U} *
        ((binomialRandom (U : Set (Fin n)) ⟨1 / 2, by norm_num, by norm_num⟩).map
          (fun H ↦ H ⊔ (⊤ : SimpleGraph A).spanningCoe)) E := by
  have hN := plantedCliqueModel_seedNeighborhood_indep_induce hTS hUT
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  change plantedMeasure S ((plantedCliqueModel_seedNeighborhood T) ⁻¹' {U} ∩
      (fun G ↦ G.induce (U : Set (Fin n))) ⁻¹' E) =
    plantedMeasure S ((plantedCliqueModel_seedNeighborhood T) ⁻¹' {U}) *
      ((binomialRandom (U : Set (Fin n)) fair).map
        (forceClique {u : ↥(U : Set (Fin n)) | (u : Fin n) ∈ S})) E
  rw [hN.measure_inter_preimage_eq_mul {U} E (measurableSet_singleton U) hE,
    ← Measure.map_apply (measurable_of_finite _) hE, plantedMeasure_induce]

/-- In the fair planted-clique model with fixed planted set `S` and seed `T ⊆ S`,
every outcome `U` of the common neighborhood of `T` with nonzero probability contains `S \ T`. -/
lemma plantedCliqueModel_seedNeighborhood_subset_of_ne_zero {S T U : Finset (Fin n)}
    (hTS : T ⊆ S)
    (hU : ((plantedCliqueModel n).conditionalLaw S).toMeasure
      {G | plantedCliqueModel_seedNeighborhood T G = U} ≠ 0) : S \ T ⊆ U := by
  by_contra h
  apply hU
  have hae : ∀ᵐ G ∂plantedMeasure S, plantedCliqueModel_seedNeighborhood T G ≠ U := by
    filter_upwards [plantedCliqueModel_seedNeighborhood_decomposition hTS] with G hG heq
    exact h (heq ▸ hG.1)
  simpa [Filter.Eventually, mem_ae_iff] using hae

end

end SimpleGraph
