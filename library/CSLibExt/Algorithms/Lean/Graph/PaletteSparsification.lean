/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ListColoringDefs
public import MathlibExt.ComputerScience.DegreePlusOneListColoring
public import CSLibExt.Probability.PMF
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset

/-!
# List-coloring instances and the palette sparsification experiment

Encode the graph by listing each edge once in increasing endpoint order. Removing edges
whose endpoint lists are disjoint preserves not only the valid assignments but the answer
of the canonical encoded decision problem. Independent sampling is uniform on the product
of the finite sets of permitted lists, including when a requested list is empty or full.
-/

@[expose] public section

namespace MathlibExt.ComputerScience.PaletteSparsificationWanted

open MetaMathlibExt.Complexity.NPComplete.ListColoring
open scoped ENNReal BigOperators

open Classical in
/-- Represent a graph and its lists in the existing LIST COLORING decision problem,
listing each undirected edge once, with its smaller endpoint first. -/
noncomputable def listInstance (n : ℕ) (G : SimpleGraph (Fin n))
    (L : Fin n → Finset ℕ) : ListColoringInstance :=
  (n, ((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ G.Adj e.1 e.2).toList.map
    fun e => (e.1.val, e.2.val)), (List.finRange n).map fun v => (L v).toList)


private theorem encEdge {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (a : ℕ × ℕ) :
    a ∈ (listInstance n G L).2.1 ↔
      ∃ u v : Fin n, u < v ∧ G.Adj u v ∧ (u.val, v.val) = a := by
  classical
  change a ∈ List.map _ _ ↔ _
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact exists_congr fun u ↦ exists_congr fun v ↦ and_assoc

private theorem encList {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (v : Fin n) :
    (listInstance n G L).2.2.getD v.val [] = (L v).toList := by
  change ((List.finRange n).map _).getD v.val [] = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

private theorem encValid {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) :
    WellFormed (listInstance n G L) := by
  classical
  refine ⟨List.Nodup.map (f := fun a : Fin n × Fin n ↦ (a.1.val, a.2.val)) ?_
    (Finset.nodup_toList _), ?_, by simp [listInstance]⟩
  · intro x y eq; exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  · intro a ha; obtain ⟨u, v, lt, _, rfl⟩ := (encEdge G L a).mp ha
    refine ⟨u.isLt, v.isLt, Fin.val_ne_of_ne lt.ne, ?_⟩
    intro rev; obtain ⟨x, y, hxy, _, eq⟩ := (encEdge G L _).mp rev
    obtain ⟨rfl, rfl⟩ : x = v ∧ y = u :=
      ⟨Fin.ext (congrArg Prod.fst eq), Fin.ext (congrArg Prod.snd eq)⟩
    exact lt.asymm hxy

private theorem encFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) :
    ListColoringFeasible (listInstance n G L) ↔ ∃ χ, IsListColoring n G L χ := by
  classical
  constructor
  · rintro ⟨c, _, mem, proper⟩
    refine ⟨fun i ↦ c.getD i.val 0, fun i ↦ ?_, fun u v adj ↦ ?_⟩
    · have hi := mem i.val i.isLt; rw [encList G L i] at hi; exact Finset.mem_toList.mp hi
    · have oriented {u v : Fin n} (lt : u < v) (uv : G.Adj u v) : c.getD u.val 0 ≠ c.getD v.val 0 :=
        proper _ ((encEdge G L _).mpr ⟨u, v, lt, uv, rfl⟩)
      rcases lt_or_gt_of_ne adj.ne with h | h
      · exact oriented h adj
      · exact (oriented h adj.symm).symm
  · rintro ⟨χ, mem, proper⟩
    have get (v : Fin n) : (List.ofFn χ).getD v.val 0 = χ v := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    refine ⟨List.ofFn χ, List.length_ofFn, fun i hi ↦ ?_, fun a ha ↦ ?_⟩
    · let v : Fin n := ⟨i, hi⟩
      rw [encList G L v, get v]; exact Finset.mem_toList.mpr (mem v)
    · obtain ⟨u, v, _, adj, rfl⟩ := (encEdge G L _).mp ha
      exact (get u) ▸ (get v) ▸ proper u v adj

/-- **List-coloring decision on the canonical encoding of a graph and its palettes.**
For a graph on $n$ labeled vertices with a finite color list at each vertex, its encoded
instance is accepted exactly when one can choose a color per vertex from its list and
separate adjacent vertices.

Source: [S. Assadi, Y. Chen and S. Khanna, *Sublinear Algorithms for (Δ + 1) Vertex Coloring*
(§4, ColoringAlgorithm and Lemma 4.1(1), pp. 13–14)][assadi2018sublinear],
for list coloring with specified palettes. The equivalence with this bitstring representation
is not stated there and is proved here. -/
theorem listColoringDec_encode_iff {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) :
    listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode (listInstance n G L)) = true ↔
      ∃ χ, IsListColoring n G L χ := by
  classical
  simp [listColoringDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, encValid,
    encFeasible]

open Classical in
/-- **Palette sparsification experiment and conflict graph.** For a finite simple undirected
graph on `n` vertices, finite palettes `palette v`, and requested sizes `ℓ v`, there is a joint law
of sampled lists. At each vertex it is uniform over the subsets of size
`min (ℓ v) (palette v).card`, and the joint masses are products, expressing independence across
all vertices. Empty palettes and zero requested sizes give the unique empty subset.

For every list family and every assignment, list coloring the original graph is equivalent
to list coloring its conflict graph. Their encoded instances therefore have the same answer
under the existing `listColoringDec`. In the `(Δ + 1)`-coloring instance, with
`Δ = G.maxDegree`, every palette is exactly `Finset.Icc 1 (Δ + 1)`.
Colors are natural numbers, as in the prerequisite LIST COLORING representation.

The cited experiments are special cases. Assadi, Chen and Khanna (§1.1, Result 1) sample
logarithmically many colours from the common palette `[Δ + 1]`. Assadi and Yazdanyar (§3,
Theorem 2) use palettes of `deg(v) + 1` colours and sizes chosen from a random permutation; in
the proof of their Lemma 3.3 the conditional sample is "a random $\ell(v)$-subset of the
$\deg(v)+1$ colors in $S(v)$". This statement allows arbitrary finite palettes and requested
sizes, clipped to the palette size.

Sources: S. Assadi, Y. Chen, and S. Khanna, "Sublinear Algorithms for (Delta + 1) Vertex
Coloring", SODA 2019, arXiv:1807.08886; S. Assadi and H. Yazdanyar, "Simple Sublinear
Algorithms for (Delta+1) Vertex Coloring via Asymmetric Palette Sparsification", SOSA 2025;
TheoretiCS 5 (2026), Article 3, arXiv:2502.17629. -/
theorem paletteSparsification (n : ℕ) (G : SimpleGraph (Fin n))
    (palette : Fin n → Finset ℕ) (ℓ : Fin n → ℕ) :
    ∃ μ : PMF (Fin n → Finset ℕ),
      (∀ L, μ L = ∏ v, if L v ∈ (palette v).powersetCard (min (ℓ v) (palette v).card)
        then ((palette v).card.choose (min (ℓ v) (palette v).card) : ℝ≥0∞)⁻¹ else 0) ∧
      (∀ L ∈ μ.support, ∀ v, L v ⊆ palette v ∧ (L v).card = min (ℓ v) (palette v).card) ∧
      (∀ L : Fin n → Finset ℕ,
        (∀ u v, (conflictGraph n G L).Adj u v ↔
          G.Adj u v ∧ (L u ∩ L v).Nonempty) ∧
        (∀ χ : Fin n → ℕ,
          IsListColoring n G L χ ↔ IsListColoring n (conflictGraph n G L) L χ) ∧
        listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode (listInstance n G L)) =
          listColoringDec (MetaMathlibExt.BitstringEncoding.bitEncode
            (listInstance n (conflictGraph n G L) L))) ∧
      ((∀ v, palette v = Finset.Icc 1 (G.maxDegree + 1)) →
        ∀ L ∈ μ.support, ∀ v, L v ⊆ Finset.Icc 1 (G.maxDegree + 1) ∧
          (L v).card = min (ℓ v) (G.maxDegree + 1)) := by
  classical
  let choices := fun v ↦ (palette v).powersetCard (min (ℓ v) (palette v).card)
  have ne (v) : (choices v).Nonempty := Finset.powersetCard_nonempty.mpr (min_le_right ..)
  obtain ⟨μ, mass, supp⟩ := Cslib.Probability.PMF.uniformPiFinset choices ne
  have legal {L} (h : L ∈ μ.support) (v) := Finset.mem_powersetCard.mp ((supp L).mp h v)
  refine ⟨μ, fun L ↦ ?_, fun _ h v ↦ legal h v, fun L ↦ ?_, ?_⟩
  · rw [mass]; simp only [Cslib.Probability.PMF.uniformOfFinset_apply, choices,
      Finset.card_powersetCard]
  · refine ⟨fun _ _ ↦ Iff.rfl, isListColoring_conflict_iff G L, ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [listColoringDec_encode_iff]
    exact exists_congr (isListColoring_conflict_iff G L)
  · intro uniform L h v
    simpa [uniform v, Nat.card_Icc] using legal h v

end MathlibExt.ComputerScience.PaletteSparsificationWanted
