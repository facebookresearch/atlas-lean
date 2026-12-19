/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.FreeSpanningForest
meta import Mathlib.Init

/-!
# Tests for the free spanning-forest cylinder law

These examples cover unordered edge codes, renaming the queried edge, the one-vertex and
triangle spanning trees, and cylinder probabilities with inclusion and exclusion constraints.
-/

set_option autoImplicit false

open MeasureTheory MetaMathlibExt.FreeSpanningForest
open scoped ENNReal

namespace MathlibExtTest.Probability.FreeSpanningForest

private def edge : EdgeCode := ⟨(1, 3), by decide⟩

example : EdgeCode.ofDistinct 3 1 (by decide) = edge := rfl

example : edge.relabel (Equiv.swap 1 3) = edge := by decide

example : (fun _ _ _ => false : FactorRule) |> RuleEquivariant := by
  intro _ _ _ _
  rfl

example : RuleBorel (fun _ _ _ => false) := measurable_const

private def singleton : FiniteSubgraph := ⟨{0}, ∅⟩

private theorem empty_spanningTree : (∅ : Finset EdgeCode) ∈ singleton.spanningTrees := by
  rw [FiniteSubgraph.mem_spanningTrees]
  refine ⟨by simp, rfl, ?_⟩
  intro v w
  have hv : v.val = 0 := by simpa [singleton] using v.property
  have hw : w.val = 0 := by simpa [singleton] using w.property
  have h : v = w := Subtype.ext (hv.trans hw.symm)
  subst w
  exact SimpleGraph.Reachable.refl _

private theorem singletonTrees : singleton.spanningTrees = {∅} := by
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro h
    have hsub := (FiniteSubgraph.mem_spanningTrees singleton T).mp h |>.1
    exact Finset.subset_empty.mp hsub
  · rintro rfl
    exact empty_spanningTree

example : cylinderProbability singleton ∅ {edge} = 1 := by
  simp [cylinderProbability, singletonTrees, Finset.filter_singleton]

example : cylinderProbability singleton {edge} ∅ = 0 := by
  simp [cylinderProbability, singletonTrees]

example (K : FiniteSubgraph) : cylinderProbability K {edge} {edge} = 0 :=
  cylinderProbability_eq_zero_of_mem_both K _ _ (Finset.mem_singleton_self edge)
    (Finset.mem_singleton_self edge)

example : edgeCylinder {edge} {edge} = ∅ := by
  ext x
  simp [edgeCylinder]

private def e01 : EdgeCode := ⟨(0, 1), by decide⟩
private def e02 : EdgeCode := ⟨(0, 2), by decide⟩
private def e12 : EdgeCode := ⟨(1, 2), by decide⟩

private def triangle : FiniteSubgraph := ⟨{0, 1, 2}, {e01, e02, e12}⟩

-- Each pair of distinct edges has a hub adjacent to both other vertices.
private theorem triangleTree_of_hub (T : Finset EdgeCode) (hT : T ⊆ triangle.edges)
    (hcard : T.card = 2) (c : ↥triangle.vertices)
    (hc : ∀ v : ↥triangle.vertices, v = c ∨ (graphOn triangle.vertices T).Adj v c) :
    triangle.TreeOn T := by
  refine ⟨hT, hcard ▸ rfl, ?_⟩
  have path (v : ↥triangle.vertices) : (graphOn triangle.vertices T).Reachable v c := by
    rcases hc v with rfl | hv
    · exact SimpleGraph.Reachable.refl _
    · exact hv.reachable
  exact fun u v => (path u).trans (path v).symm

private theorem triangle_hub_check (T : Finset EdgeCode) (c : ↥triangle.vertices)
    (h : ∀ k : Fin 3, (k : ℕ) = c.val ∨ ∃ e ∈ T,
      e.val = (min (k : ℕ) c.val, max (k : ℕ) c.val))
    (v : ↥triangle.vertices) : v = c ∨ (graphOn triangle.vertices T).Adj v c := by
  have hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by simpa [triangle] using v.property
  have hv' : v.val < 3 := by omega
  obtain hv | hv := h ⟨v.val, hv'⟩
  · exact Or.inl (Subtype.ext hv)
  · exact Or.inr hv

private theorem triangleTrees : triangle.spanningTrees = {{e01, e02}, {e01, e12}, {e02, e12}} := by
  classical
  ext T
  simp only [FiniteSubgraph.mem_spanningTrees, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hT, hcard, _⟩
    have htwo : T.card = 2 := by
      have hn : triangle.vertices.card = 3 := by decide
      omega
    have h : T ∈ triangle.edges.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hT, htwo⟩
    have hp : triangle.edges.powersetCard 2 = {{e01, e02}, {e01, e12}, {e02, e12}} := by
      decide
    simpa only [hp, Finset.mem_insert, Finset.mem_singleton] using h
  · rintro (rfl | rfl | rfl)
    · apply triangleTree_of_hub _ (by decide) (by decide) ⟨0, by decide⟩
      exact triangle_hub_check _ _ (by decide)
    · apply triangleTree_of_hub _ (by decide) (by decide) ⟨1, by decide⟩
      exact triangle_hub_check _ _ (by decide)
    · apply triangleTree_of_hub _ (by decide) (by decide) ⟨2, by decide⟩
      exact triangle_hub_check _ _ (by decide)

example : triangle.spanningTrees.card = 3 := by
  rw [triangleTrees]
  decide

example : cylinderProbability triangle {e01} ∅ = (2 : ℝ≥0∞) / 3 := by
  classical
  unfold cylinderProbability
  rw [triangleTrees]
  let includes (T : Finset EdgeCode) : Prop :=
    (∀ e ∈ ({e01} : Finset EdgeCode), e ∈ T) ∧ ∀ e ∈ (∅ : Finset EdgeCode), e ∉ T
  have h (d : DecidablePred includes) : @Finset.filter _ includes d
      {{e01, e02}, {e01, e12}, {e02, e12}} = {{e01, e02}, {e01, e12}} := by
    have ha : e01 ∈ ({e01, e02} : Finset EdgeCode) := by decide
    have hb : e01 ∈ ({e01, e12} : Finset EdgeCode) := by decide
    have hc : e01 ∉ ({e02, e12} : Finset EdgeCode) := by decide
    ext T
    simp only [Finset.mem_filter, includes, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, false_implies, implies_true, and_true, forall_eq]
    constructor
    · rintro ⟨(rfl | rfl | rfl), h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hc h).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ha⟩
      · exact ⟨Or.inr (Or.inl rfl), hb⟩
  dsimp only
  rw [h]
  have h₂ : ({{e01, e02}, {e01, e12}} : Finset (Finset EdgeCode)).card = 2 := by decide
  have h₃ : ({{e01, e02}, {e01, e12}, {e02, e12}} : Finset (Finset EdgeCode)).card = 3 := by decide
  rw [h₂, h₃]
  rfl

-- Two disjoint edges cannot both occur in a finite connected stage supported on these edges.
private def separatedEdges (u v : ℕ) : Prop :=
  (min u v = 0 ∧ max u v = 1) ∨ (min u v = 2 ∧ max u v = 3)

private instance (u v : ℕ) : Decidable (separatedEdges u v) :=
  inferInstanceAs (Decidable
    ((min u v = 0 ∧ max u v = 1) ∨ (min u v = 2 ∧ max u v = 3)))

private def splitCode : GraphCode := by
  refine ⟨fun u v => decide (separatedEdges u v), ?_, ?_⟩
  · intro u
    apply decide_eq_false
    simp only [separatedEdges, min_self, max_self]
    omega
  · intro u v
    simp [separatedEdges, min_comm u v, max_comm u v]

private theorem noExhaustion : ¬ ∃ H : ℕ → FiniteSubgraph, IsConnectedExhaustion splitCode H := by
  rintro ⟨H, hH⟩
  let e01 : EdgeCode := ⟨(0, 1), by decide⟩
  let e23 : EdgeCode := ⟨(2, 3), by decide⟩
  have hsep01 : splitCode.toSimpleGraph.Adj e01.1.1 e01.1.2 := by
    change decide (separatedEdges 0 1) = true
    decide
  have hsep23 : splitCode.toSimpleGraph.Adj e23.1.1 e23.1.2 := by
    change decide (separatedEdges 2 3) = true
    decide
  obtain ⟨i, hi⟩ := hH.2.2 e01 hsep01
  obtain ⟨j, hj⟩ := hH.2.2 e23 hsep23
  let n := max i j
  let K := H n
  have mon : Monotone (fun k => (H k).edges) :=
    monotone_nat_of_le_succ (fun k => (hH.2.1 k).2)
  have h01 : e01 ∈ K.edges := mon (le_max_left i j) hi
  have h23 : e23 ∈ K.edges := mon (le_max_right i j) hj
  have hK : K.ValidFor splitCode := hH.1 n
  let a : ↥K.vertices := ⟨0, (hK.1 e01 h01).1⟩
  let b : ↥K.vertices := ⟨2, (hK.1 e23 h23).1⟩
  have side {u v : ↥K.vertices} (huv : (graphOn K.vertices K.edges).Adj u v)
      (hu : u.1 < 2) : v.1 < 2 := by
    by_cases huv' : u.1 ≤ v.1
    · obtain ⟨e, he, eq⟩ := huv
      have he₁ : e.1.1 = u.1 := by
        simpa only [min_eq_left huv'] using congrArg Prod.fst eq
      have he₂ : e.1.2 = v.1 := by
        simpa only [max_eq_right huv'] using congrArg Prod.snd eq
      have hav := (hK.1 e he).2.2
      rw [he₁, he₂] at hav
      change decide (separatedEdges u.1 v.1) = true at hav
      have hp := of_decide_eq_true hav
      simp only [separatedEdges, min_eq_left huv', max_eq_right huv'] at hp
      omega
    · exact lt_of_le_of_lt (Nat.le_of_lt (Nat.lt_of_not_ge huv')) hu
  have along {u v : ↥K.vertices} (walk : (graphOn K.vertices K.edges).Walk u v) :
      u.1 < 2 → v.1 < 2 := by
    induction walk with
    | nil => exact id
    | cons huv _ ih => exact fun hu => ih (side huv hu)
  obtain ⟨walk⟩ := hK.2.preconnected a b
  have ha : a.1 < 2 := by
    change (0 : ℕ) < 2
    decide
  have hb := along walk ha
  change (2 : ℕ) < 2 at hb
  exact (by decide : ¬ (2 : ℕ) < 2) hb

-- A measurable constant and the zero measure do not acquire a cylinder law vacuously.
example {Ω : Type*} [MeasurableSpace Ω] :
    ¬ HasCylinderLaw splitCode (0 : Measure Ω) (fun _ _ => false) :=
  fun h => noExhaustion h.1

end MathlibExtTest.Probability.FreeSpanningForest
