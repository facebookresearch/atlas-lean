/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DiametersDecompositionMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to DIAMETERS DECOMPOSITION

This module reduces `Cslib.CookLevin.satDec` to `diametersDecompositionDec` via the
polynomial-time reduction `Cslib.Complexity.Karp.reduceCol` from SAT to 3-COLOR, whose output on
every bit string is a unary graph encoding `encodeE n es` with `e.1 < n`, `e.2 < n` and `e.1 ≠ e.2`
for all `e ∈ es` (`GraphColoring.Hardness.reduceCol_range`).

From `(n, es)`, the construction builds a DIAMETERS DECOMPOSITION instance `(N, E, 2)` with
`N = 12 + 4 * n + 3 * es.length` vertices, partitioned into three groups:

- a 9-vertex core `{0, …, 8}` consisting of a hub `0`, four hub-adjacent vertices `{1, 2, 3, 4}`
  that have no edges to test vertices, and four vertices `{5, 6, 7, 8}` non-adjacent to `0` that
  are joined to every spoke and every test vertex;
- `2 + 3 * n` spoke vertices `[9, 11 + 3 * n)`: two reference spokes `9` (false) and `10` (true),
  and three color spokes `11 + 3 * v + k` (`k ∈ {0, 1, 2}`) for each input vertex `v < n`, each
  joined to `{0, 1, 3, 5, 6, 7, 8}`;
- `1 + n + 3 * es.length` test vertices `[11 + 3 * n, N)`: a reference test vertex joined to
  `{9, 10}`, one test vertex per input vertex `v < n` joined to `{9, 11 + 3 * v, 11 + 3 * v + 1,
  11 + 3 * v + 2}`, and three test vertices per input edge `es[j] = (u, v)` (one per color `k`)
  joined to `{10, 11 + 3 * u + k, 11 + 3 * v + k}`, plus edges from `{5, 6, 7, 8}` to every test
  vertex.

This construction and proof are derived here. Compared with Plesník's Theorem 1 (which reduces
from hypergraph 2-colourability and places a clique on all spokes and hub neighbors), the
construction encodes 3-colorability directly into hypergraph 2-colourability constraints and omits
all edges within the spokes and between spokes and `{2, 4}`, yielding linearly many edges and a
self-contained 9-vertex core.

The bit-string encoding helpers (`unaryN`, `unaryM`, `edgeFrames`, `reduceGraph`) are total
polynomial-time maps whose decoding specification holds on unary graph encodings `encodeE n es` as
produced by `Cslib.Complexity.Karp.reduceCol`.

## References

- [J. Plesník, *Complexity of decomposing graphs into factors with given diameters or radii*
  (§3, Theorem 1; §5)][plesnik1982complexity]
- [P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000,
  MINIMUM DIAMETERS DECOMPOSITION (not read; unverified))][crescenzi2000compendium]
-/

namespace MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### The 9-vertex core -/

/-- All 32 unordered pairs `(u, v)` with `u < v < 9`, omitting `(0, 5), (0, 6), (0, 7), (0, 8)`. -/
private def coreEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4),
   (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8),
   (3, 4), (3, 5), (3, 6), (3, 7), (3, 8),
   (4, 5), (4, 6), (4, 7), (4, 8),
   (5, 6), (5, 7), (5, 8),
   (6, 7), (6, 8),
   (7, 8)]

/-- The 15 core edges assigned to the first factor `F₁` (`true`); the remaining 17 go to `F₂`. -/
private def coreRed (a b : ℕ) : Bool :=
  decide ((a, b) ∈
    [(0, 1), (0, 2), (3, 4), (1, 4), (2, 3), (7, 8), (5, 7), (6, 8),
     (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (3, 6), (4, 5)])

private def coreAdj (a b : Fin 9) : Bool :=
  decide ((min a.val b.val, max a.val b.val) ∈ coreEdges)

private def coreColorAdj (red : Bool) (a b : Fin 9) : Bool :=
  coreAdj a b && (coreRed (min a.val b.val) (max a.val b.val) == red)

private theorem coreEdges_good :
    coreEdges.Nodup ∧ ∀ e ∈ coreEdges, e.1 < e.2 ∧ e.2 < 9 := by
  decide

private theorem core_diam2 (red : Bool) :
    ∀ u v : Fin 9, u = v ∨ coreColorAdj red u v = true ∨
      ∃ w : Fin 9, coreColorAdj red u w = true ∧ coreColorAdj red w v = true := by
  cases red <;> decide

private theorem core_B_cross :
    (∀ b : Fin 9, (b.val = 5 ∨ b.val = 6) →
      ∃ b' : Fin 9, (b'.val = 7 ∨ b'.val = 8) ∧ coreColorAdj false b b' = true) ∧
    (∀ b : Fin 9, (b.val = 7 ∨ b.val = 8) →
      ∃ b' : Fin 9, (b'.val = 5 ∨ b'.val = 6) ∧ coreColorAdj true b b' = true) := by
  decide

private theorem core_A_to_B :
    ∀ a : Fin 9, 1 ≤ a.val ∧ a.val ≤ 4 →
      (∃ b : Fin 9, (b.val = 5 ∨ b.val = 6) ∧ coreColorAdj true a b = true) ∧
      (∃ b : Fin 9, (b.val = 7 ∨ b.val = 8) ∧ coreColorAdj false a b = true) := by
  decide

/-! ### The constructed graph instance -/

private def baseT (n : ℕ) : ℕ := 11 + 3 * n

private def numVerts (n m : ℕ) : ℕ := 12 + 4 * n + 3 * m

private def spokeEdges (s : ℕ) : List (ℕ × ℕ) :=
  [(0, s), (1, s), (3, s), (5, s), (6, s), (7, s), (8, s)]

private def refEdges (n : ℕ) : List (ℕ × ℕ) :=
  let t := baseT n
  [(5, t), (6, t), (7, t), (8, t), (9, t), (10, t)]

private def vertEdges (n v : ℕ) : List (ℕ × ℕ) :=
  let t := baseT n + 1 + v
  [(5, t), (6, t), (7, t), (8, t), (9, t),
   (11 + 3 * v, t), (11 + 3 * v + 1, t), (11 + 3 * v + 2, t)]

private def edgeColorEdges (n j k u v : ℕ) : List (ℕ × ℕ) :=
  let t := baseT n + 1 + n + 3 * j + k
  [(5, t), (6, t), (7, t), (8, t), (10, t), (11 + 3 * u + k, t), (11 + 3 * v + k, t)]

private def oneEdgeEdges (n j : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  edgeColorEdges n j 0 e.1 e.2 ++ edgeColorEdges n j 1 e.1 e.2 ++ edgeColorEdges n j 2 e.1 e.2

private def allSpokeEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 + 3 * n)).flatMap fun i => spokeEdges (9 + i)

private def allVertEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => vertEdges n v

private def allEdgeEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range es.length).flatMap fun j => oneEdgeEdges n j (es.getD j (0, 0))

private def allEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coreEdges ++ allSpokeEdges n ++ refEdges n ++ allVertEdges n ++ allEdgeEdges n es

private def inst (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoring.GraphColoringInstance :=
  (numVerts n es.length, allEdges n es, 2)

private theorem mem_allSpokeEdges {n a b : ℕ} :
    (a, b) ∈ allSpokeEdges n ↔
      9 ≤ b ∧ b < baseT n ∧ a ∈ ([0, 1, 3, 5, 6, 7, 8] : List ℕ) := by
  simp only [allSpokeEdges, List.mem_flatMap, List.mem_range, spokeEdges, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, baseT]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  · rintro ⟨h1, h2, ha⟩
    refine ⟨b - 9, by omega, ?_⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem mem_refEdges {n a b : ℕ} :
    (a, b) ∈ refEdges n ↔ b = baseT n ∧ a ∈ ([5, 6, 7, 8, 9, 10] : List ℕ) := by
  simp only [refEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  aesop

private theorem mem_allVertEdges {n a b : ℕ} :
    (a, b) ∈ allVertEdges n ↔
      ∃ v < n, b = baseT n + 1 + v ∧
        a ∈ ([5, 6, 7, 8, 9, 11 + 3 * v, 11 + 3 * v + 1, 11 + 3 * v + 2] : List ℕ) := by
  simp only [allVertEdges, List.mem_flatMap, List.mem_range, vertEdges, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · rintro ⟨v, hv, rfl, ha⟩
    exact ⟨v, hv, by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

private theorem mem_allEdgeEdges {n a b : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ allEdgeEdges n es ↔
      ∃ j < es.length, ∃ k < 3, b = baseT n + 1 + n + 3 * j + k ∧
        a ∈ ([5, 6, 7, 8, 10,
          11 + 3 * (es.getD j (0, 0)).1 + k,
          11 + 3 * (es.getD j (0, 0)).2 + k] : List ℕ) := by
  simp only [allEdgeEdges, List.mem_flatMap, List.mem_range, oneEdgeEdges, List.mem_append,
    edgeColorEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, (h | h) | h⟩
    · exact ⟨j, hj, 0, by omega, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · exact ⟨j, hj, 1, by omega, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · exact ⟨j, hj, 2, by omega, by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · rintro ⟨j, hj, k, hk, rfl, ha⟩
    refine ⟨j, hj, ?_⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · left; left; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · left; right; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · right; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem allEdges_lt {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e : ℕ × ℕ} (he : e ∈ allEdges n es) :
    e.1 < e.2 ∧ e.2 < numVerts n es.length := by
  obtain ⟨a, b⟩ := e
  simp only [allEdges, List.mem_append] at he
  rcases he with (((h | h) | h) | h) | h
  · have := coreEdges_good.2 _ h
    simp only [numVerts] at *
    omega
  · obtain ⟨h1, h2, ha⟩ := mem_allSpokeEdges.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [baseT, numVerts] at *
    omega
  · obtain ⟨rfl, ha⟩ := mem_refEdges.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [baseT, numVerts] at *
    omega
  · obtain ⟨v, hv, rfl, ha⟩ := mem_allVertEdges.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [baseT, numVerts] at *
    omega
  · obtain ⟨j, hj, k, hk, rfl, ha⟩ := mem_allEdgeEdges.mp h
    have hmem : es.getD j (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    have hbj := hb _ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [baseT, numVerts] at *
    omega

private theorem nodup_allEdges {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : (allEdges n es).Nodup := by
  have h1 : coreEdges.Nodup := coreEdges_good.1
  have h2 : (allSpokeEdges n).Nodup := by
    rw [allSpokeEdges, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, List.pairwise_lt_range.imp fun {i j} hij e hi hj => ?_⟩
    · simp [spokeEdges]
    · simp only [spokeEdges, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hj with h | h | h | h | h | h | h <;> simp at h <;> omega
  have h3 : (refEdges n).Nodup := by simp [refEdges]
  have h4 : (allVertEdges n).Nodup := by
    rw [allVertEdges, List.nodup_flatMap]
    refine ⟨fun v _ => ?_, List.pairwise_lt_range.imp fun {i j} hij e hi hj => ?_⟩
    · simp only [vertEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true, and_true]
      omega
    · simp only [vertEdges, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hj with h | h | h | h | h | h | h | h <;> simp at h <;> omega
  have h5 : (allEdgeEdges n es).Nodup := by
    have hblock : ∀ j ∈ List.range es.length, (oneEdgeEdges n j (es.getD j (0, 0))).Nodup := by
      intro j hj
      have hj' := List.mem_range.mp hj
      have hmem : es.getD j (0, 0) ∈ es := by
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem hj'
      have hne := (hb _ hmem).2.2
      have hcol : ∀ k < 3,
          (edgeColorEdges n j k (es.getD j (0, 0)).1 (es.getD j (0, 0)).2).Nodup := by
        intro k hk
        simp only [edgeColorEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true, and_true]
        omega
      have hdisj : ∀ k₁ k₂, k₁ < k₂ → k₂ < 3 →
          ∀ e ∈ edgeColorEdges n j k₁ (es.getD j (0, 0)).1 (es.getD j (0, 0)).2,
            e ∉ edgeColorEdges n j k₂ (es.getD j (0, 0)).1 (es.getD j (0, 0)).2 := by
        intro k₁ k₂ h12 _ e he1 he2
        simp only [edgeColorEdges, List.mem_cons, List.not_mem_nil, or_false] at he1 he2
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases he2 with h | h | h | h | h | h | h <;> simp at h <;> omega
      rw [oneEdgeEdges, List.nodup_append, List.nodup_append]
      refine ⟨⟨hcol 0 (by omega), hcol 1 (by omega), fun a ha b hb' h => by
        subst h; exact hdisj 0 1 (by omega) (by omega) a ha hb'⟩, hcol 2 (by omega),
        fun a ha b hb' h => by
          subst h
          rw [List.mem_append] at ha
          rcases ha with ha | ha
          · exact hdisj 0 2 (by omega) (by omega) a ha hb'
          · exact hdisj 1 2 (by omega) (by omega) a ha hb'⟩
    rw [allEdgeEdges, List.nodup_flatMap]
    refine ⟨hblock, List.pairwise_lt_range.imp fun {i j} hij e hi hj => ?_⟩
    have hi2 : baseT n + 1 + n + 3 * i ≤ e.2 ∧ e.2 < baseT n + 1 + n + 3 * i + 3 := by
      simp only [oneEdgeEdges, List.mem_append, edgeColorEdges, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with (h | h) | h <;>
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    have hj2 : baseT n + 1 + n + 3 * j ≤ e.2 ∧ e.2 < baseT n + 1 + n + 3 * j + 3 := by
      simp only [oneEdgeEdges, List.mem_append, edgeColorEdges, List.mem_cons,
        List.not_mem_nil, or_false] at hj
      rcases hj with (h | h) | h <;>
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    omega
  have sep (L₁ L₂ : List (ℕ × ℕ)) (lo : ℕ) (hL₁ : ∀ e ∈ L₁, e.2 < lo)
      (hL₂ : ∀ e ∈ L₂, lo ≤ e.2) : ∀ e₁ ∈ L₁, ∀ e₂ ∈ L₂, e₁ ≠ e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    subst heq
    exact absurd (hL₁ _ he₁) (not_lt.mpr (hL₂ _ he₂))
  simp only [allEdges, List.nodup_append]
  refine ⟨⟨⟨⟨h1, h2, sep _ _ 9 (fun e he => (coreEdges_good.2 e he).2)
    (fun e he => (mem_allSpokeEdges.mp he).1)⟩, h3,
    sep _ _ (baseT n) (fun e he => by
      rw [List.mem_append] at he
      rcases he with he | he
      · have := (coreEdges_good.2 e he).2; simp only [baseT]; omega
      · exact (mem_allSpokeEdges.mp he).2.1)
    (fun e he => by rw [(mem_refEdges.mp he).1])⟩, h4,
    sep _ _ (baseT n + 1) (fun e he => by
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · have := (coreEdges_good.2 e he).2; simp only [baseT]; omega
      · have := (mem_allSpokeEdges.mp he).2.1; omega
      · have := (mem_refEdges.mp he).1; omega)
    (fun e he => by obtain ⟨v, _, hv, _⟩ := mem_allVertEdges.mp he; omega)⟩, h5,
    sep _ _ (baseT n + 1 + n) (fun e he => by
      simp only [List.mem_append] at he
      rcases he with ((he | he) | he) | he
      · have := (coreEdges_good.2 e he).2; simp only [baseT]; omega
      · have := (mem_allSpokeEdges.mp he).2.1; omega
      · have := (mem_refEdges.mp he).1; omega
      · obtain ⟨v, hv, hev, _⟩ := mem_allVertEdges.mp he; omega)
    (fun e he => by obtain ⟨j, _, k, _, hek, _⟩ := mem_allEdgeEdges.mp he; omega)⟩

private theorem wellFormed_inst {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (inst n es) := by
  refine ⟨⟨nodup_allEdges hb, fun e he => ?_⟩, ?_, Nat.zero_lt_succ 1⟩
  · obtain ⟨h1, h2⟩ := allEdges_lt hb he
    refine ⟨h1.trans h2, h2, h1.ne, fun hrev => ?_⟩
    have := (allEdges_lt hb hrev).1
    dsimp only at this
    omega
  · simp [inst, numVerts]

private theorem adj_inst_of_lt {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {x y : Fin (numVerts n es.length)} (hxy : x.val < y.val) :
    (GraphColoring.Graph (inst n es)).Adj x y ↔ (x.val, y.val) ∈ allEdges n es := by
  change (x ≠ y ∧ ((x.val, y.val) ∈ allEdges n es ∨ (y.val, x.val) ∈ allEdges n es)) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · have := (allEdges_lt hb h).1
      dsimp only at this
      omega
  · intro h
    exact ⟨fun he => hxy.ne (congrArg Fin.val he), .inl h⟩

/-! ### Graph-theoretic equivalence -/

-- In any decomposition into two edge-disjoint spanning subgraphs `F₁, F₂` of diameter at most `2`,
-- the hub `0` has no direct edge to any test vertex `t`, and its only common neighbors with `t`
-- are the spoke neighbors of `t`. Thus `t`'s spoke neighbors must include both an `F₁`-neighbor
-- and an `F₂`-neighbor of `0`, which forces a valid 3-coloring of `(n, es)`. Conversely, a proper
-- 3-coloring extends a fixed 2-coloring of the 32 core edges so that both `F₁` and `F₂` have
-- diameter `2`.

private theorem edist_le_two_of_common {α : Type} {H : SimpleGraph α} {u v : α}
    (h : u = v ∨ H.Adj u v ∨ ∃ w, H.Adj u w ∧ H.Adj w v) : H.edist u v ≤ 2 := by
  rcases h with rfl | huv | ⟨w, huw, hwv⟩
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr huv).le.trans (by decide)
  · calc
      H.edist u v ≤ H.edist u w + H.edist w v := H.edist_triangle
      _ = 1 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr huw, SimpleGraph.edist_eq_one_iff_adj.mpr hwv]
      _ = 2 := by norm_num

private theorem ediam_eq_two_of_disjoint {α : Type} [Nontrivial α] {F₁ F₂ : SimpleGraph α}
    (hdisj : Disjoint F₁ F₂) (h1 : F₁.ediam ≤ 2) (h2 : F₂.ediam ≤ 2) :
    F₁.ediam = 2 := by
  have hne0 : F₁.ediam ≠ 0 := SimpleGraph.ediam_ne_zero
  have hne1 : F₁.ediam ≠ 1 := by
    intro heq
    have hbot : F₂ = ⊥ := by
      rw [SimpleGraph.ediam_eq_one.mp heq] at hdisj
      exact disjoint_top.mp hdisj.symm
    rw [hbot, SimpleGraph.ediam_bot] at h2
    exact absurd (top_unique h2) (by decide)
  cases h : F₁.ediam with
  | top => rw [h] at h1; exact absurd (top_unique h1) (by decide)
  | coe k =>
    rw [h] at h1 hne0 hne1
    have hk : k ≤ 2 := Nat.cast_le.mp h1
    have hk0 : k ≠ 0 := fun e => hne0 (by simp [e])
    have hk1 : k ≠ 1 := fun e => hne1 (by simp [e])
    have : k = 2 := by omega
    simp [this]

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {c : ℕ → Fin 3} (hc : ColProper c es) :
    DiametersDecompositionFeasible (inst n es) := by
  let N := numVerts n es.length
  let G := GraphColoring.Graph (inst n es)
  have hN : 12 ≤ N := by simp only [N, numVerts]; omega
  let f : ℕ → Bool := fun s =>
    if s = 9 then false
    else if s = 10 then true
    else decide ((c ((s - 11) / 3)).val = (s - 11) % 3)
  let isRed : ℕ → ℕ → Bool := fun a b =>
    if b < 9 then coreRed a b
    else if b < baseT n then
      if a = 0 then f b else decide (a = 1 ∨ a = 5 ∨ a = 6)
    else
      if a = 5 ∨ a = 6 then true
      else if a = 7 ∨ a = 8 then false
      else f a
  let F : Bool → SimpleGraph (Fin N) := fun red =>
    { Adj := fun x y => G.Adj x y ∧ isRed (min x.val y.val) (max x.val y.val) = red
      symm := ⟨fun x y ⟨hxy, hcol⟩ => ⟨hxy.symm, by simpa [min_comm, max_comm] using hcol⟩⟩
      loopless := ⟨fun x ⟨hxx, _⟩ => hxx.ne rfl⟩ }
  have hsup : F true ⊔ F false = G := by
    ext x y
    simp only [SimpleGraph.sup_adj, F]
    cases isRed (min x.val y.val) (max x.val y.val) <;> simp
  have hdisj : Disjoint (F true) (F false) :=
    SimpleGraph.disjoint_left.mpr fun _ _ h1 h2 => Bool.noConfusion (h1.2.symm.trans h2.2)
  have hadj_lt (red : Bool) {x y : Fin N} (hxy : x.val < y.val) :
      (F red).Adj x y ↔ (x.val, y.val) ∈ allEdges n es ∧ isRed x.val y.val = red := by
    change (G.Adj x y ∧ isRed (min x.val y.val) (max x.val y.val) = red) ↔ _
    rw [adj_inst_of_lt hb hxy, min_eq_left hxy.le, max_eq_right hxy.le]
  have hcore_adj (red : Bool) (u v : Fin 9) :
      coreColorAdj red u v = true →
        (F red).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ := by
    intro h
    simp only [coreColorAdj, coreAdj, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · rw [hadj_lt red hlt]
      refine ⟨?_, ?_⟩
      · simp only [allEdges, List.mem_append]; left; left; left; left
        simpa [min_eq_left hlt.le, max_eq_right hlt.le] using h.1
      · simpa [isRed, v.isLt, min_eq_left hlt.le, max_eq_right hlt.le] using h.2
    · have := (coreEdges_good.2 _ h.1).1
      simp [heq] at this
    · refine ((hadj_lt red hgt).mpr ⟨?_, ?_⟩).symm
      · simp only [allEdges, List.mem_append]; left; left; left; left
        simpa [min_eq_right hgt.le, max_eq_left hgt.le] using h.1
      · simpa [isRed, u.isLt, min_eq_right hgt.le, max_eq_left hgt.le] using h.2
  -- Edges from {5, 6} to S ∪ T are red, and from {7, 8} to S ∪ T are blue.
  have hB_to_ST (b : ℕ) (hb58 : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8)
      (x : Fin N) (hx : 9 ≤ x.val) :
      (F (decide (b = 5 ∨ b = 6))).Adj ⟨b, by omega⟩ x := by
    rw [hadj_lt _ (show b < x.val by omega)]
    have hmem : (b, x.val) ∈ allEdges n es := by
      by_cases hxt : x.val < baseT n
      · simp only [allEdges, List.mem_append]; left; left; left; right
        exact mem_allSpokeEdges.mpr ⟨hx, hxt, by rcases hb58 with rfl | rfl | rfl | rfl <;> simp⟩
      · by_cases hxeq : x.val = baseT n
        · simp only [allEdges, List.mem_append]; left; left; right
          exact mem_refEdges.mpr ⟨hxeq, by rcases hb58 with rfl | rfl | rfl | rfl <;> simp⟩
        · by_cases hxv : x.val < baseT n + 1 + n
          · simp only [allEdges, List.mem_append]; left; right
            refine mem_allVertEdges.mpr ⟨x.val - (baseT n + 1), by omega, by omega, ?_⟩
            rcases hb58 with rfl | rfl | rfl | rfl <;> simp
          · simp only [allEdges, List.mem_append]; right
            let off := x.val - (baseT n + 1 + n)
            refine mem_allEdgeEdges.mpr ⟨off / 3, ?_, off % 3, by omega, ?_, ?_⟩
            · have := x.isLt; simp only [N, numVerts, baseT, off] at *; omega
            · omega
            · rcases hb58 with rfl | rfl | rfl | rfl <;> simp
    refine ⟨hmem, ?_⟩
    by_cases hxt : x.val < baseT n
    · simp only [isRed, show ¬ x.val < 9 by omega, ite_false, hxt, ite_true]
      rcases hb58 with rfl | rfl | rfl | rfl <;> simp
    · simp only [isRed, show ¬ x.val < 9 by omega, ite_false, hxt]
      rcases hb58 with rfl | rfl | rfl | rfl <;> simp
  have hBR (b : ℕ) (hb56 : b = 5 ∨ b = 6) (x : Fin N) (hx : 9 ≤ x.val) :
      (F true).Adj ⟨b, by omega⟩ x := by
    rcases hb56 with rfl | rfl <;> exact hB_to_ST _ (by simp) x hx
  have hBB (b : ℕ) (hb78 : b = 7 ∨ b = 8) (x : Fin N) (hx : 9 ≤ x.val) :
      (F false).Adj ⟨b, by omega⟩ x := by
    rcases hb78 with rfl | rfl <;> exact hB_to_ST _ (by simp) x hx
  have h013_to_S (a : ℕ) (ha : a = 1 ∨ a = 3) (s : Fin N) (hs1 : 9 ≤ s.val)
      (hs2 : s.val < baseT n) :
      (F (decide (a = 1))).Adj ⟨a, by omega⟩ s := by
    rw [hadj_lt _ (show a < s.val by omega)]
    refine ⟨?_, ?_⟩
    · simp only [allEdges, List.mem_append]; left; left; left; right
      exact mem_allSpokeEdges.mpr ⟨hs1, hs2, by rcases ha with rfl | rfl <;> simp⟩
    · simp only [isRed, show ¬ s.val < 9 by omega, ite_false, hs2, ite_true]
      rcases ha with rfl | rfl <;> simp
  have h0_to_S (s : Fin N) (hs1 : 9 ≤ s.val) (hs2 : s.val < baseT n) :
      (F (f s.val)).Adj ⟨0, by omega⟩ s := by
    rw [hadj_lt _ (show 0 < s.val by omega)]
    refine ⟨?_, ?_⟩
    · simp only [allEdges, List.mem_append]; left; left; left; right
      exact mem_allSpokeEdges.mpr ⟨hs1, hs2, by simp⟩
    · simp only [isRed, show ¬ s.val < 9 by omega, ite_false, hs2, ite_true]
  have hS_to_T (s : Fin N) (t : Fin N) (hs1 : 9 ≤ s.val) (hs2 : s.val < baseT n)
      (ht : baseT n ≤ t.val) (hmem : (s.val, t.val) ∈ allEdges n es) :
      (F (f s.val)).Adj s t := by
    rw [hadj_lt _ (show s.val < t.val by omega)]
    refine ⟨hmem, ?_⟩
    simp only [isRed, show ¬ t.val < 9 by omega, show ¬ t.val < baseT n by omega, ite_false,
      show ¬ (s.val = 5 ∨ s.val = 6) by omega, show ¬ (s.val = 7 ∨ s.val = 8) by omega]
  have hdiam (red : Bool) : (F red).ediam ≤ 2 := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    suffices h : ∀ u v : Fin N, u.val ≤ v.val → (F red).edist u v ≤ 2 by
      rcases le_total x.val y.val with hle | hle
      · exact h x y hle
      · rw [SimpleGraph.edist_comm]; exact h y x hle
    intro u v huv
    apply edist_le_two_of_common
    by_cases hv9 : v.val < 9
    · -- Case 1: both u, v in Core
      rcases core_diam2 red ⟨u.val, by omega⟩ ⟨v.val, hv9⟩ with heq | hadj | ⟨w, hw1, hw2⟩
      · exact .inl (Fin.ext (congrArg (Fin.val (n := 9)) heq))
      · exact .inr (.inl (hcore_adj red _ _ hadj))
      · exact .inr (.inr ⟨⟨w.val, by omega⟩, hcore_adj red _ _ hw1, hcore_adj red _ _ hw2⟩)
    · by_cases hu9 : 9 ≤ u.val
      · -- Case 2: both u, v in S ∪ T
        cases red
        · exact .inr (.inr ⟨⟨7, by omega⟩,
            (hBB 7 (.inl rfl) u hu9).symm, hBB 7 (.inl rfl) v (by omega)⟩)
        · exact .inr (.inr ⟨⟨5, by omega⟩,
            (hBR 5 (.inl rfl) u hu9).symm, hBR 5 (.inl rfl) v (by omega)⟩)
      · -- u in Core (< 9), v in S ∪ T (≥ 9)
        have hv9' : 9 ≤ v.val := by omega
        by_cases hu5 : 5 ≤ u.val
        · -- Case 3: u in B = {5, 6, 7, 8}
          by_cases hu6 : u.val ≤ 6
          · have hu56 : u.val = 5 ∨ u.val = 6 := by omega
            cases red
            · obtain ⟨b', hb78, hcb⟩ := core_B_cross.1 ⟨u.val, by omega⟩ hu56
              exact .inr (.inr ⟨⟨b'.val, by omega⟩, hcore_adj false _ _ hcb,
                hBB b'.val hb78 v hv9'⟩)
            · exact .inr (.inl (hBR u.val hu56 v hv9'))
          · have hu78 : u.val = 7 ∨ u.val = 8 := by omega
            cases red
            · exact .inr (.inl (hBB u.val hu78 v hv9'))
            · obtain ⟨b', hb56, hcb⟩ := core_B_cross.2 ⟨u.val, by omega⟩ hu78
              exact .inr (.inr ⟨⟨b'.val, by omega⟩, hcore_adj true _ _ hcb,
                hBR b'.val hb56 v hv9'⟩)
        · by_cases hu0 : u.val = 0
          · -- u = 0
            have hu_eq : u = ⟨0, Nat.lt_of_lt_of_le (by omega) hN⟩ := Fin.ext hu0
            rw [hu_eq]
            by_cases hvt : v.val < baseT n
            · -- Case 5: u = 0, v ∈ S
              cases red
              · exact .inr (.inr ⟨⟨3, by omega⟩,
                  hcore_adj false (0 : Fin 9) (3 : Fin 9) (by decide),
                  by simpa using h013_to_S 3 (.inr rfl) v hv9' hvt⟩)
              · exact .inr (.inr ⟨⟨1, by omega⟩,
                  hcore_adj true (0 : Fin 9) (1 : Fin 9) (by decide),
                  by simpa using h013_to_S 1 (.inl rfl) v hv9' hvt⟩)
            · -- Case 6: u = 0, v ∈ T
              have hvt' : baseT n ≤ v.val := by omega
              have witness (s : ℕ) (hs1 : 9 ≤ s) (hs2 : s < baseT n) (hfs : f s = red)
                  (hmem : (s, v.val) ∈ allEdges n es) :
                  ∃ w : Fin N, (F red).Adj ⟨0, by omega⟩ w ∧ (F red).Adj w v := by
                have hsN : s < N := by simp only [N, numVerts, baseT] at *; omega
                refine ⟨⟨s, hsN⟩, hfs ▸ h0_to_S ⟨s, hsN⟩ hs1 hs2,
                  hfs ▸ hS_to_T ⟨s, hsN⟩ v hs1 hs2 hvt' hmem⟩
              by_cases hveq : v.val = baseT n
              · -- Reference test vertex
                cases red
                · exact .inr (.inr (witness 9 (by omega) (by simp only [baseT]; omega) rfl (by
                    simp only [allEdges, List.mem_append]; left; left; right
                    exact mem_refEdges.mpr ⟨hveq, by simp⟩)))
                · exact .inr (.inr (witness 10 (by omega) (by simp only [baseT]; omega) rfl (by
                    simp only [allEdges, List.mem_append]; left; left; right
                    exact mem_refEdges.mpr ⟨hveq, by simp⟩)))
              · by_cases hvv : v.val < baseT n + 1 + n
                · -- Vertex test vertex
                  let a := v.val - (baseT n + 1)
                  have ha : a < n := by omega
                  cases red
                  · exact .inr (.inr (witness 9 (by omega) (by simp only [baseT]; omega) rfl (by
                      simp only [allEdges, List.mem_append]; left; right
                      exact mem_allVertEdges.mpr ⟨a, ha, by omega, by simp⟩)))
                  · let s := 11 + 3 * a + (c a).val
                    have hfs : f s = true := by
                      have h1 : s ≠ 9 := by omega
                      have h2 : s ≠ 10 := by omega
                      have h3 : (s - 11) / 3 = a := by have := (c a).isLt; omega
                      have h4 : (s - 11) % 3 = (c a).val := by have := (c a).isLt; omega
                      simp [f, h1, h2, h3, h4]
                    exact .inr (.inr (witness s (by omega) (by
                      have := (c a).isLt; simp only [baseT]; omega) hfs (by
                      simp only [allEdges, List.mem_append]; left; right
                      refine mem_allVertEdges.mpr ⟨a, ha, by omega, ?_⟩
                      have hlt := (c a).isLt
                      have : (c a).val = 0 ∨ (c a).val = 1 ∨ (c a).val = 2 := by omega
                      rcases this with h | h | h <;> simp [s, h])))
                · -- Edge test vertex
                  let off := v.val - (baseT n + 1 + n)
                  let j := off / 3
                  let k := off % 3
                  have hj : j < es.length := by
                    have := v.isLt; simp only [N, numVerts, baseT, off, j] at *; omega
                  have hk : k < 3 := by omega
                  have hv_eq : v.val = baseT n + 1 + n + 3 * j + k := by omega
                  let e := es.getD j (0, 0)
                  have he_mem : e ∈ es := by
                    simp only [e, List.getD_eq_getElem _ _ hj]
                    exact List.getElem_mem hj
                  have hbe := hb e he_mem
                  cases red
                  · have hne : c e.1 ≠ c e.2 := hc e he_mem
                    have hpick : (c e.1).val ≠ k ∨ (c e.2).val ≠ k := by
                      by_contra h
                      push Not at h
                      exact hne (Fin.ext (h.1.trans h.2.symm))
                    rcases hpick with h1 | h2
                    · let s := 11 + 3 * e.1 + k
                      have hfs : f s = false := by
                        have hs9 : s ≠ 9 := by omega
                        have hs10 : s ≠ 10 := by omega
                        have hd : (s - 11) / 3 = e.1 := by omega
                        have hm : (s - 11) % 3 = k := by omega
                        simp [f, hs9, hs10, hd, hm, h1]
                      exact .inr (.inr (witness s (by omega)
                        (by simp only [baseT]; omega) hfs (by
                          simp only [allEdges, List.mem_append]; right
                          exact mem_allEdgeEdges.mpr ⟨j, hj, k, hk, hv_eq, by simp [s, e]⟩)))
                    · let s := 11 + 3 * e.2 + k
                      have hfs : f s = false := by
                        have hs9 : s ≠ 9 := by omega
                        have hs10 : s ≠ 10 := by omega
                        have hd : (s - 11) / 3 = e.2 := by omega
                        have hm : (s - 11) % 3 = k := by omega
                        simp [f, hs9, hs10, hd, hm, h2]
                      exact .inr (.inr (witness s (by omega)
                        (by simp only [baseT]; omega) hfs (by
                          simp only [allEdges, List.mem_append]; right
                          exact mem_allEdgeEdges.mpr ⟨j, hj, k, hk, hv_eq, by simp [s, e]⟩)))
                  · exact .inr (.inr (witness 10 (by omega) (by simp only [baseT]; omega) rfl (by
                      simp only [allEdges, List.mem_append]; right
                      exact mem_allEdgeEdges.mpr ⟨j, hj, k, hk, hv_eq, by simp⟩)))
          · -- Case 4: u ∈ A = {1, 2, 3, 4}
            have hu14 : 1 ≤ u.val ∧ u.val ≤ 4 := by omega
            cases red
            · obtain ⟨b, hb78, hcb⟩ := (core_A_to_B ⟨u.val, by omega⟩ hu14).2
              exact .inr (.inr ⟨⟨b.val, by omega⟩, hcore_adj false _ _ hcb, hBB b.val hb78 v hv9'⟩)
            · obtain ⟨b, hb56, hcb⟩ := (core_A_to_B ⟨u.val, by omega⟩ hu14).1
              exact .inr (.inr ⟨⟨b.val, by omega⟩, hcore_adj true _ _ hcb, hBR b.val hb56 v hv9'⟩)
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have he1 : (F true).ediam = 2 := ediam_eq_two_of_disjoint hdisj (hdiam true) (hdiam false)
  have he2 : (F false).ediam = 2 :=
    ediam_eq_two_of_disjoint hdisj.symm (hdiam false) (hdiam true)
  exact ⟨F true, F false, hsup, hdisj, he1.trans he2.symm, by simp [inst, he1]⟩

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : DiametersDecompositionFeasible (inst n es)) :
    ∃ c, ColProper c es := by
  classical
  let N := numVerts n es.length
  let G := GraphColoring.Graph (inst n es)
  have hN : 12 ≤ N := by simp only [N, numVerts]; omega
  obtain ⟨F₁, F₂, hsup, hdisj, heq, hle⟩ := hf
  change F₁ ⊔ F₂ = G at hsup
  change F₁.ediam ≤ (2 : ℕ∞) at hle
  have hle₂ : F₂.ediam ≤ 2 := heq ▸ hle
  let z : Fin N := ⟨0, by omega⟩
  have hF₁_le : F₁ ≤ G := le_sup_left.trans hsup.le
  have hF₂_le : F₂ ≤ G := le_sup_right.trans hsup.le
  have hzero_adj (w : Fin N) (hw : G.Adj z w) : w.val ≤ 4 ∨ (9 ≤ w.val ∧ w.val < baseT n) := by
    have hpos : 0 < w.val := Nat.pos_of_ne_zero fun h => hw.ne (Fin.ext h.symm)
    have hmem := (adj_inst_of_lt hb hpos).mp hw
    simp only [allEdges, List.mem_append] at hmem
    rcases hmem with (((h | h) | h) | h) | h
    · have : ∀ k : Fin 9, (0, k.val) ∈ coreEdges → k.val ≤ 4 := by decide
      exact .inl (this ⟨w.val, (coreEdges_good.2 _ h).2⟩ h)
    · obtain ⟨h1, h2, _⟩ := mem_allSpokeEdges.mp h
      exact .inr ⟨h1, h2⟩
    · obtain ⟨_, ha⟩ := mem_refEdges.mp h
      simp [z] at ha
    · obtain ⟨_, _, _, ha⟩ := mem_allVertEdges.mp h
      simp [z] at ha
      omega
    · obtain ⟨_, _, _, _, _, ha⟩ := mem_allEdgeEdges.mp h
      simp [z] at ha
      omega
  have hzero_not_adj_T (t : Fin N) (ht : baseT n ≤ t.val) : ¬ G.Adj z t := fun h => by
    rcases hzero_adj t h with h1 | ⟨_, h2⟩ <;> simp only [baseT] at * <;> omega
  let color (s : ℕ) : Prop := ∃ h : s < N, F₁.Adj z ⟨s, h⟩
  have test_mixed (t : Fin N) (ht : baseT n ≤ t.val) :
      (∃ s, 9 ≤ s ∧ s < baseT n ∧ (s, t.val) ∈ allEdges n es ∧ color s) ∧
      (∃ s, 9 ≤ s ∧ s < baseT n ∧ (s, t.val) ∈ allEdges n es ∧ ¬ color s) := by
    have hne : z ≠ t := fun h => by
      have := congrArg Fin.val h; simp only [z, baseT] at *; omega
    have hna := hzero_not_adj_T t ht
    have h1 : F₁.edist z t ≤ 2 := SimpleGraph.edist_le_ediam.trans hle
    have h2 : F₂.edist z t ≤ 2 := SimpleGraph.edist_le_ediam.trans hle₂
    have common_of_le_two (H : SimpleGraph (Fin N)) (hnadj : ¬ H.Adj z t) (hd : H.edist z t ≤ 2) :
        ∃ w, H.Adj z w ∧ H.Adj w t := by
      have hle1 : ¬ H.edist z t ≤ 1 := fun h => (H.edist_le_one_iff_adj_or_eq.mp h).elim hnadj hne
      have heq2 : H.edist z t = 2 := le_antisymm hd (Order.add_one_le_of_lt (not_le.mp hle1))
      obtain ⟨w, hw⟩ := (SimpleGraph.edist_eq_two_iff.mp heq2).2.2
      exact ⟨w, (H.mem_commonNeighbors.mp hw).1, (H.mem_commonNeighbors.mp hw).2.symm⟩
    obtain ⟨w₁, hw₁a, hw₁b⟩ := common_of_le_two F₁ (fun h => hna (hF₁_le h)) h1
    obtain ⟨w₂, hw₂a, hw₂b⟩ := common_of_le_two F₂ (fun h => hna (hF₂_le h)) h2
    have hcommon (w : Fin N) (ha : G.Adj z w) (hb' : G.Adj w t) :
        9 ≤ w.val ∧ w.val < baseT n ∧ (w.val, t.val) ∈ allEdges n es := by
      rcases hzero_adj w ha with hw4 | ⟨hw9, hwt⟩
      · have hmem :=
          (adj_inst_of_lt hb (show w.val < t.val by simp only [baseT] at *; omega)).mp hb'
        simp only [allEdges, List.mem_append] at hmem
        rcases hmem with (((h | h) | h) | h) | h
        · have := (coreEdges_good.2 _ h).2; simp only [baseT] at *; omega
        · have := (mem_allSpokeEdges.mp h).2.1; omega
        · obtain ⟨_, h'⟩ := mem_refEdges.mp h; simp at h'; omega
        · obtain ⟨_, _, _, h'⟩ := mem_allVertEdges.mp h; simp at h'; omega
        · obtain ⟨_, _, _, _, _, h'⟩ := mem_allEdgeEdges.mp h; simp at h'; omega
      · exact ⟨hw9, hwt, (adj_inst_of_lt hb (lt_of_lt_of_le hwt ht)).mp hb'⟩
    obtain ⟨a₁, b₁, c₁⟩ := hcommon w₁ (hF₁_le hw₁a) (hF₁_le hw₁b)
    obtain ⟨a₂, b₂, c₂⟩ := hcommon w₂ (hF₂_le hw₂a) (hF₂_le hw₂b)
    refine ⟨⟨w₁.val, a₁, b₁, c₁, w₁.isLt, hw₁a⟩, ⟨w₂.val, a₂, b₂, c₂, fun ⟨_, hc₂⟩ => ?_⟩⟩
    exact SimpleGraph.disjoint_left.mp hdisj z w₂ hc₂ hw₂a
  -- Step 1: color 9 ≠ color 10 from the reference test vertex.
  have href : color 9 ↔ ¬ color 10 := by
    let t : Fin N := ⟨baseT n, by simp only [N, numVerts, baseT]; omega⟩
    obtain ⟨⟨s₁, hs₁, _, hm₁, hc₁⟩, ⟨s₂, hs₂, _, hm₂, hc₂⟩⟩ := test_mixed t le_rfl
    have hmem_ref (s : ℕ) (hs : 9 ≤ s) (hm : (s, baseT n) ∈ allEdges n es) : s = 9 ∨ s = 10 := by
      simp only [allEdges, List.mem_append] at hm
      rcases hm with (((h | h) | h) | h) | h
      · have := (coreEdges_good.2 _ h).2; simp only [baseT] at *; omega
      · have := (mem_allSpokeEdges.mp h).2.1; omega
      · obtain ⟨_, ha⟩ := mem_refEdges.mp h; simp at ha; omega
      · obtain ⟨_, _, hv, _⟩ := mem_allVertEdges.mp h; omega
      · obtain ⟨_, _, _, _, hv, _⟩ := mem_allEdgeEdges.mp h; omega
    rcases hmem_ref s₁ hs₁ hm₁ with rfl | rfl <;> rcases hmem_ref s₂ hs₂ hm₂ with rfl | rfl
    · exact absurd hc₁ hc₂
    · exact ⟨fun _ => hc₂, fun _ => hc₁⟩
    · exact ⟨fun h => absurd h hc₂, fun h => absurd hc₁ h⟩
    · exact absurd hc₁ hc₂
  let hasColor (s : ℕ) : Prop := color s ↔ color 10
  have h10 : hasColor 10 := Iff.rfl
  have h9 : ¬ hasColor 9 := fun h => by
    by_cases h10c : color 10
    · exact (href.mp (h.mpr h10c)) h10c
    · exact h10c (h.mp (href.mpr h10c))
  -- Step 2: every input vertex v < n receives at least one color k : Fin 3.
  have hvert (v : ℕ) (hv : v < n) : ∃ k : Fin 3, hasColor (11 + 3 * v + k.val) := by
    let t : Fin N := ⟨baseT n + 1 + v, by simp only [N, numVerts, baseT]; omega⟩
    obtain ⟨⟨s₁, hs₁, _, hm₁, hc₁⟩, ⟨s₂, hs₂, _, hm₂, hc₂⟩⟩ := test_mixed t (by dsimp [t]; omega)
    have hmem_v (s : ℕ) (hs : 9 ≤ s) (hm : (s, baseT n + 1 + v) ∈ allEdges n es) :
        s = 9 ∨ s = 11 + 3 * v ∨ s = 11 + 3 * v + 1 ∨ s = 11 + 3 * v + 2 := by
      simp only [allEdges, List.mem_append] at hm
      rcases hm with (((h | h) | h) | h) | h
      · have := (coreEdges_good.2 _ h).2; simp only [baseT] at *; omega
      · have := (mem_allSpokeEdges.mp h).2.1; omega
      · have := (mem_refEdges.mp h).1; omega
      · obtain ⟨v', _, hv', ha⟩ := mem_allVertEdges.mp h
        have : v' = v := by omega
        subst this
        simp at ha; omega
      · obtain ⟨_, _, _, _, hv', _⟩ := mem_allEdgeEdges.mp h; omega
    have hex : ∃ s, (s = 9 ∨ s = 11 + 3 * v ∨ s = 11 + 3 * v + 1 ∨ s = 11 + 3 * v + 2) ∧
        hasColor s := by
      by_cases h10c : color 10
      · exact ⟨s₁, hmem_v s₁ hs₁ hm₁, iff_of_true hc₁ h10c⟩
      · exact ⟨s₂, hmem_v s₂ hs₂ hm₂, iff_of_false hc₂ h10c⟩
    obtain ⟨s, hs, hcs⟩ := hex
    rcases hs with rfl | rfl | rfl | rfl
    · exact absurd hcs h9
    · exact ⟨0, hcs⟩
    · exact ⟨1, hcs⟩
    · exact ⟨2, hcs⟩
  let col : ℕ → Fin 3 := fun v => if h : v < n then (hvert v h).choose else 0
  have hcol_spec (v : ℕ) (hv : v < n) : hasColor (11 + 3 * v + (col v).val) := by
    simpa [col, hv] using (hvert v hv).choose_spec
  -- Step 3: adjacent input vertices cannot receive the same color.
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp he
  intro heq
  let k := col e.1
  have hbe := hb e he
  have hcu : hasColor (11 + 3 * e.1 + k.val) := hcol_spec e.1 hbe.1
  have hcv : hasColor (11 + 3 * e.2 + k.val) := by
    simpa [k, heq] using hcol_spec e.2 hbe.2.1
  let t : Fin N := ⟨baseT n + 1 + n + 3 * j + k.val, by
    have := k.isLt; simp only [N, numVerts, baseT]; omega⟩
  obtain ⟨⟨s₁, hs₁, _, hm₁, hc₁⟩, ⟨s₂, hs₂, _, hm₂, hc₂⟩⟩ := test_mixed t (by dsimp [t]; omega)
  have hmem_e (s : ℕ) (hs : 9 ≤ s) (hm : (s, baseT n + 1 + n + 3 * j + k.val) ∈ allEdges n es) :
      s = 10 ∨ s = 11 + 3 * e.1 + k.val ∨ s = 11 + 3 * e.2 + k.val := by
    simp only [allEdges, List.mem_append] at hm
    rcases hm with (((h | h) | h) | h) | h
    · have := (coreEdges_good.2 _ h).2; simp only [baseT] at *; omega
    · have := (mem_allSpokeEdges.mp h).2.1; omega
    · have := (mem_refEdges.mp h).1; omega
    · obtain ⟨v', hv', hv'', _⟩ := mem_allVertEdges.mp h; omega
    · obtain ⟨j', _, k', hk', hek, ha⟩ := mem_allEdgeEdges.mp h
      have hjk : j' = j ∧ k' = k.val := by have := k.isLt; omega
      rw [hjk.1, hjk.2] at ha
      have hget : es.getD j (0, 0) = e := by rw [List.getD_eq_getElem _ _ hj, hej]
      rw [hget] at ha
      simp at ha
      omega
  have hall (s : ℕ) (hs : 9 ≤ s) (hm : (s, baseT n + 1 + n + 3 * j + k.val) ∈ allEdges n es) :
      hasColor s := by
    rcases hmem_e s hs hm with rfl | rfl | rfl
    · exact h10
    · exact hcu
    · exact hcv
  exact hc₂ ((hall s₂ hs₂ hm₂).mpr ((hall s₁ hs₁ hm₁).mp hc₁))

/-! ### Polynomial-time encoding of the reduction -/

private abbrev Bits := List Bool

private theorem polyEncLen : IsPolyTime fun x : Bits => encodeNat x.length := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  convert h using 2 with x
  simpa [Function.comp_def] using (firstFrame_delimit (encodeNat x.length) []).symm

private def pairBit (a b : Bits) : Bits :=
  delimit (delimit a ++ b)

private theorem polyPairBit {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => pairBit (a s) (b s) :=
  (polyPack ha hb).comp polyDelimit

private theorem pairBit_encode (u v : ℕ) :
    pairBit (encodeNat u) (encodeNat v) = delimit (bitEncode (u, v)) := by
  change delimit (delimit (encodeNat u) ++ encodeNat v) =
    delimit (delimit (bitEncode u) ++ bitEncode v)
  simp only [BinaryNatEncoding.bitEncode_nat]

private def unaryN : Bits → Bits :=
  scan (fun q b => if q then if b then (true, [false]) else (false, []) else (false, []))
    (fun _ => []) true

private theorem polyUnaryN : IsPolyTime unaryN := polyScan _ _ _

private theorem unaryN_all_false (x : Bits) :
    unaryN x = List.replicate (unaryN x).length false := by
  suffices ∀ (q : Bool) (y : Bits),
      let r := scan (fun q b => if q then if b then (true, [false]) else (false, [])
        else (false, [])) (fun _ => []) q y
      r = List.replicate r.length false from this true x
  intro q y
  induction y generalizing q with
  | nil => rfl
  | cons b y ih =>
    cases q with
    | false => simpa [scan] using ih false
    | true =>
      cases b with
      | false => simpa [scan] using ih false
      | true =>
        simp only [scan, ite_true, List.singleton_append, List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) (ih true)

private theorem unaryN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unaryN (encodeE n es) = List.replicate n false := by
  have hzero (y : Bits) :
      scan (fun q b => if q then if b then (true, [false]) else (false, []) else (false, []))
        (fun _ => []) false y = [] := by
    induction y with
    | nil => rfl
    | cons b y ih => simpa [scan] using ih
  rw [encodeE_eq]
  induction n with
  | zero => simpa [unaryN, scan] using hzero (edgeBits es)
  | succ n ih =>
    simpa [unaryN, List.replicate_succ, scan] using ih

private def unaryMStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [false])

private def unaryM : Bits → Bits := scan unaryMStep (fun _ => []) 0

private theorem polyUnaryM : IsPolyTime unaryM := polyScan _ _ _

private theorem unaryM_all_false (x : Bits) :
    unaryM x = List.replicate (unaryM x).length false := by
  suffices ∀ (q : Fin 3) (y : Bits),
      let r := scan unaryMStep (fun _ => []) q y
      r = List.replicate r.length false from this 0 x
  intro q y
  induction y generalizing q with
  | nil => rfl
  | cons b y ih =>
    fin_cases q <;> cases b <;>
      first
      | (simpa [scan, unaryMStep] using ih _)
      | (simp only [scan, unaryMStep, List.singleton_append, List.length_cons, List.replicate_succ];
         exact congrArg (false :: ·) (ih 1))

private theorem unaryM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unaryM (encodeE n es) = List.replicate es.length false := by
  have hskip (q : Fin 3) (u : ℕ) (r : Bits) (hq : unaryMStep q true = (q, [])) :
      scan unaryMStep (fun _ => []) q (List.replicate u true ++ r) =
        scan unaryMStep (fun _ => []) q r := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, scan, hq] using ih
  have hedges (l : List (ℕ × ℕ)) :
      scan unaryMStep (fun _ => []) 1 (edgeBits l) = List.replicate l.length false := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have he : edgeBits (e :: l) =
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits l) := by
        simp [edgeBits, List.append_assoc]
      rw [he, hskip 1 e.1 _ rfl]
      simp only [scan, unaryMStep, List.nil_append]
      rw [hskip 2 e.2 _ rfl]
      simp only [scan, unaryMStep, List.singleton_append, List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) ih
  rw [encodeE_eq, unaryM, hskip 0 n _ rfl]
  simpa [scan, unaryMStep] using hedges es

private def edgeFrameStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

private def edgeFrames : Bits → Bits := scan edgeFrameStep (fun _ => []) 0

private theorem polyEdgeFrames : IsPolyTime edgeFrames := polyScan _ _ _

private theorem edgeFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeFrames (encodeE n es) =
      ((es.map fun e => delimit (List.replicate e.1 false) ++ List.replicate e.2 false).map
        delimit).flatten := by
  have h0 (u : ℕ) (r : Bits) :
      scan edgeFrameStep (fun _ => []) 0 (List.replicate u true ++ r) =
        scan edgeFrameStep (fun _ => []) 0 r := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [List.replicate_succ, scan, edgeFrameStep] using ih
  have h2 (v : ℕ) (r : Bits) :
      scan edgeFrameStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        delimit (List.replicate v false) ++ scan edgeFrameStep (fun _ => []) 1 r := by
    induction v with
    | zero => simp [scan, edgeFrameStep, delimit]
    | succ v ih =>
      simp only [List.replicate_succ, List.cons_append, List.nil_append, scan, edgeFrameStep,
        delimit]
      rw [ih]
  have h1 (u v : ℕ) (r : Bits) :
      scan edgeFrameStep (fun _ => []) 1
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (delimit (List.replicate u false) ++ List.replicate v false) ++
          scan edgeFrameStep (fun _ => []) 1 r := by
    induction u with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, scan, edgeFrameStep, delimit,
        List.cons_append]
      rw [h2]
    | succ u ih =>
      simp only [List.replicate_succ, List.cons_append, List.nil_append, scan, edgeFrameStep,
        delimit]
      rw [ih]
  have hedges (l : List (ℕ × ℕ)) :
      scan edgeFrameStep (fun _ => []) 1 (edgeBits l) =
        ((l.map fun e => delimit (List.replicate e.1 false) ++ List.replicate e.2 false).map
          delimit).flatten := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have he : edgeBits (e :: l) =
          List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits l) := by
        simp [edgeBits, List.append_assoc]
      rw [he, h1, ih]
      simp
  rw [encodeE_eq, edgeFrames, h0]
  simpa [scan, edgeFrameStep] using hedges es

private def unarySpokes (x : Bits) : Bits :=
  [false, false] ++ unaryN x ++ unaryN x ++ unaryN x

private theorem polyUnarySpokes : IsPolyTime unarySpokes :=
  polyAppend (polyAppend (polyAppend (polyConst [false, false]) polyUnaryN) polyUnaryN) polyUnaryN

private theorem unarySpokes_all_false (x : Bits) :
    unarySpokes x = List.replicate (unarySpokes x).length false := by
  have h := unaryN_all_false x
  have h2 : ([false, false] : Bits) = List.replicate 2 false := rfl
  unfold unarySpokes
  conv_lhs => rw [h, h2]
  simp only [← List.replicate_add, List.length_append, List.length_cons, List.length_nil]

private theorem unarySpokes_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    (unarySpokes (encodeE n es)).length = 2 + 3 * n := by
  simp [unarySpokes, unaryN_encodeE]; omega

private def spokeBody (_ : Bits) (i : ℕ) : Bits :=
  let s := encodeNat (9 + i)
  pairBit (encodeNat 0) s ++ pairBit (encodeNat 1) s ++ pairBit (encodeNat 3) s ++
    pairBit (encodeNat 5) s ++ pairBit (encodeNat 6) s ++ pairBit (encodeNat 7) s ++
    pairBit (encodeNat 8) s

private theorem polyEmitSpokes :
    IsPolyTime fun x => (List.range (unarySpokes x).length).flatMap (spokeBody x) := by
  apply polyFlatMapRange (n := fun x => (unarySpokes x).length)
  · convert polyUnarySpokes using 2 with x
    exact (unarySpokes_all_false x).symm
  · have hs : IsPolyTime fun s => encodeNat (9 + (firstFrame s).length) := by
      have h := polyEncodeAdd (polyConst (encodeNat 9)) (polyFirstFrame.comp polyEncLen)
      convert h using 2 with s
      simp
    have p (c : ℕ) :
        IsPolyTime fun s => pairBit (encodeNat c) (encodeNat (9 + (firstFrame s).length)) :=
      polyPairBit (polyConst (encodeNat c)) hs
    exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      (p 0) (p 1)) (p 3)) (p 5)) (p 6)) (p 7)) (p 8)

private theorem spokeBody_eq (x : Bits) (i : ℕ) :
    spokeBody x i = bitEncode (spokeEdges (9 + i)) := by
  simp only [spokeBody, spokeEdges, pairBit_encode, bitEncode_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private def emitRef (x : Bits) : Bits :=
  let t := encodeNat (11 + 3 * (unaryN x).length)
  pairBit (encodeNat 5) t ++ pairBit (encodeNat 6) t ++ pairBit (encodeNat 7) t ++
    pairBit (encodeNat 8) t ++ pairBit (encodeNat 9) t ++ pairBit (encodeNat 10) t

private theorem polyEmitRef : IsPolyTime emitRef := by
  have ht : IsPolyTime fun x => encodeNat (11 + 3 * (unaryN x).length) := by
    have h3n := polyEncodeMul (polyConst (encodeNat 3)) (polyUnaryN.comp polyEncLen)
    have h := polyEncodeAdd (polyConst (encodeNat 11)) h3n
    convert h using 2 with x
    simp
  have p (c : ℕ) := polyPairBit (polyConst (encodeNat c)) ht
  exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
    (p 5) (p 6)) (p 7)) (p 8)) (p 9)) (p 10)

private theorem emitRef_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    emitRef (encodeE n es) = bitEncode (refEdges n) := by
  have hn : (unaryN (encodeE n es)).length = n := by simp [unaryN_encodeE]
  simp only [emitRef, hn, refEdges, baseT, pairBit_encode, bitEncode_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private def vertBody (x : Bits) (v : ℕ) : Bits :=
  let t := encodeNat (12 + 3 * (unaryN x).length + v)
  let s0 := encodeNat (11 + 3 * v)
  let s1 := encodeNat (11 + 3 * v + 1)
  let s2 := encodeNat (11 + 3 * v + 2)
  pairBit (encodeNat 5) t ++ pairBit (encodeNat 6) t ++ pairBit (encodeNat 7) t ++
    pairBit (encodeNat 8) t ++ pairBit (encodeNat 9) t ++
    pairBit s0 t ++ pairBit s1 t ++ pairBit s2 t

private theorem polyEmitVerts :
    IsPolyTime fun x => (List.range (unaryN x).length).flatMap (vertBody x) := by
  apply polyFlatMapRange (n := fun x => (unaryN x).length)
  · convert polyUnaryN using 2 with x
    exact (unaryN_all_false x).symm
  · have hn : IsPolyTime fun s => encodeNat (unaryN (afterFrame s)).length :=
      (polyAfterFrame.comp polyUnaryN).comp polyEncLen
    have hv : IsPolyTime fun s => encodeNat (firstFrame s).length := polyFirstFrame.comp polyEncLen
    have ht : IsPolyTime fun s => encodeNat (12 + 3 * (unaryN (afterFrame s)).length +
        (firstFrame s).length) := by
      have h3n := polyEncodeMul (polyConst (encodeNat 3)) hn
      have h12 := polyEncodeAdd (polyConst (encodeNat 12)) h3n
      have h := polyEncodeAdd h12 hv
      convert h using 2 with s
      simp
    have hs0 : IsPolyTime fun s => encodeNat (11 + 3 * (firstFrame s).length) := by
      have h := polyEncodeAdd (polyConst (encodeNat 11))
        (polyEncodeMul (polyConst (encodeNat 3)) hv)
      convert h using 2 with s
      simp
    have hs1 : IsPolyTime fun s => encodeNat (11 + 3 * (firstFrame s).length + 1) := by
      have h := polyEncodeAdd hs0 (polyConst (encodeNat 1))
      convert h using 2 with s
      simp
    have hs2 : IsPolyTime fun s => encodeNat (11 + 3 * (firstFrame s).length + 2) := by
      have h := polyEncodeAdd hs0 (polyConst (encodeNat 2))
      convert h using 2 with s
      simp
    have p (c : ℕ) := polyPairBit (polyConst (encodeNat c)) ht
    exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      (p 5) (p 6)) (p 7)) (p 8)) (p 9)) (polyPairBit hs0 ht)) (polyPairBit hs1 ht))
      (polyPairBit hs2 ht)

private theorem vertBody_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    vertBody (encodeE n es) v = bitEncode (vertEdges n v) := by
  have hn : (unaryN (encodeE n es)).length = n := by simp [unaryN_encodeE]
  have h12 : 11 + 3 * n + 1 = 12 + 3 * n := by omega
  simp only [vertBody, hn, vertEdges, baseT, h12, pairBit_encode, bitEncode_eq_flatMap,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private def edgeColorBody (x : Bits) (j k : ℕ) : Bits :=
  let ep := frameAt (encodeNat j) (edgeFrames x)
  let u := (firstFrame ep).length
  let v := (afterFrame ep).length
  let t := encodeNat (12 + 4 * (unaryN x).length + 3 * j + k)
  let su := encodeNat (11 + 3 * u + k)
  let sv := encodeNat (11 + 3 * v + k)
  pairBit (encodeNat 5) t ++ pairBit (encodeNat 6) t ++ pairBit (encodeNat 7) t ++
    pairBit (encodeNat 8) t ++ pairBit (encodeNat 10) t ++ pairBit su t ++ pairBit sv t

private def edgeBody (x : Bits) (j : ℕ) : Bits :=
  edgeColorBody x j 0 ++ edgeColorBody x j 1 ++ edgeColorBody x j 2

private theorem polyEmitEdges :
    IsPolyTime fun x => (List.range (unaryM x).length).flatMap (edgeBody x) := by
  apply polyFlatMapRange (n := fun x => (unaryM x).length)
  · convert polyUnaryM using 2 with x
    exact (unaryM_all_false x).symm
  · have hn : IsPolyTime fun s => encodeNat (unaryN (afterFrame s)).length :=
      (polyAfterFrame.comp polyUnaryN).comp polyEncLen
    have hj : IsPolyTime fun s => encodeNat (firstFrame s).length := polyFirstFrame.comp polyEncLen
    have hep : IsPolyTime fun s =>
        frameAt (encodeNat (firstFrame s).length) (edgeFrames (afterFrame s)) :=
      polyFrameAt hj (polyAfterFrame.comp polyEdgeFrames)
    have hu : IsPolyTime fun s =>
        encodeNat (firstFrame (frameAt (encodeNat (firstFrame s).length)
          (edgeFrames (afterFrame s)))).length :=
      (hep.comp polyFirstFrame).comp polyEncLen
    have hv : IsPolyTime fun s =>
        encodeNat (afterFrame (frameAt (encodeNat (firstFrame s).length)
          (edgeFrames (afterFrame s)))).length :=
      (hep.comp polyAfterFrame).comp polyEncLen
    have hcolor (k : ℕ) :
        IsPolyTime fun s => edgeColorBody (afterFrame s) (firstFrame s).length k := by
      have ht : IsPolyTime fun s => encodeNat (12 + 4 * (unaryN (afterFrame s)).length +
          3 * (firstFrame s).length + k) := by
        have h4n := polyEncodeMul (polyConst (encodeNat 4)) hn
        have h3j := polyEncodeMul (polyConst (encodeNat 3)) hj
        have h := polyEncodeAdd (polyEncodeAdd (polyEncodeAdd (polyConst (encodeNat 12)) h4n) h3j)
          (polyConst (encodeNat k))
        convert h using 2 with s
        simp
      have hsu : IsPolyTime fun s =>
          encodeNat (11 + 3 * (firstFrame (frameAt (encodeNat (firstFrame s).length)
            (edgeFrames (afterFrame s)))).length + k) := by
        have h := polyEncodeAdd (polyEncodeAdd (polyConst (encodeNat 11))
          (polyEncodeMul (polyConst (encodeNat 3)) hu)) (polyConst (encodeNat k))
        convert h using 2 with s
        simp
      have hsv : IsPolyTime fun s =>
          encodeNat (11 + 3 * (afterFrame (frameAt (encodeNat (firstFrame s).length)
            (edgeFrames (afterFrame s)))).length + k) := by
        have h := polyEncodeAdd (polyEncodeAdd (polyConst (encodeNat 11))
          (polyEncodeMul (polyConst (encodeNat 3)) hv)) (polyConst (encodeNat k))
        convert h using 2 with s
        simp
      have p (c : ℕ) := polyPairBit (polyConst (encodeNat c)) ht
      exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
        (p 5) (p 6)) (p 7)) (p 8)) (p 10)) (polyPairBit hsu ht)) (polyPairBit hsv ht)
    exact polyAppend (polyAppend (hcolor 0) (hcolor 1)) (hcolor 2)

private theorem edgeBody_encodeE (n : ℕ) (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    edgeBody (encodeE n es) j = bitEncode (oneEdgeEdges n j (es.getD j (0, 0))) := by
  have hn : (unaryN (encodeE n es)).length = n := by simp [unaryN_encodeE]
  let bs := es.map fun e => delimit (List.replicate e.1 false) ++ List.replicate e.2 false
  have hep : frameAt (encodeNat j) (edgeFrames (encodeE n es)) =
      delimit (List.replicate (es.getD j (0, 0)).1 false) ++
        List.replicate (es.getD j (0, 0)).2 false := by
    rw [edgeFrames_encodeE]
    change (match undelimitBlocks (bs.map delimit).flatten with
      | some cs => cs.getD (decodeNat (encodeNat j)) [] | none => []) = _
    rw [undelimitBlocks_flatten_delimit, decode_encodeNat]
    dsimp only
    rw [List.getD_eq_getElem bs [] (by simp only [bs, List.length_map]; exact hj),
      List.getD_eq_getElem es (0, 0) hj]
    simp [bs]
  have hcol (k : ℕ) : edgeColorBody (encodeE n es) j k =
      bitEncode (edgeColorEdges n j k (es.getD j (0, 0)).1 (es.getD j (0, 0)).2) := by
    have hbase : 11 + 3 * n + 1 + n = 12 + 4 * n := by omega
    simp only [edgeColorBody, hep, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
      hn, edgeColorEdges, baseT, hbase, pairBit_encode, bitEncode_eq_flatMap, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
  simp only [edgeBody, oneEdgeEdges, hcol, bitEncode_eq_flatMap, List.flatMap_append]

private def reduceGraph (x : Bits) : Bits :=
  let N := encodeNat (12 + 4 * (unaryN x).length + 3 * (unaryM x).length)
  let E := bitEncode coreEdges ++
    (List.range (unarySpokes x).length).flatMap (spokeBody x) ++
    emitRef x ++
    (List.range (unaryN x).length).flatMap (vertBody x) ++
    (List.range (unaryM x).length).flatMap (edgeBody x)
  delimit N ++ (delimit E ++ encodeNat 2)

private theorem polyReduceGraph : IsPolyTime reduceGraph := by
  have hN : IsPolyTime fun x => encodeNat (12 + 4 * (unaryN x).length + 3 * (unaryM x).length) := by
    have h4n := polyEncodeMul (polyConst (encodeNat 4)) (polyUnaryN.comp polyEncLen)
    have h3m := polyEncodeMul (polyConst (encodeNat 3)) (polyUnaryM.comp polyEncLen)
    have h := polyEncodeAdd (polyEncodeAdd (polyConst (encodeNat 12)) h4n) h3m
    convert h using 2 with x
    simp
  have hE := polyAppend (polyAppend (polyAppend (polyAppend
    (polyConst (bitEncode coreEdges)) polyEmitSpokes) polyEmitRef) polyEmitVerts) polyEmitEdges
  exact polyPack hN (polyPack hE (polyConst (encodeNat 2)))

private theorem reduceGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceGraph (encodeE n es) = bitEncode (inst n es) := by
  have hn : (unaryN (encodeE n es)).length = n := by simp [unaryN_encodeE]
  have hm : (unaryM (encodeE n es)).length = es.length := by simp [unaryM_encodeE]
  have hs : (unarySpokes (encodeE n es)).length = 2 + 3 * n := unarySpokes_encodeE n es
  have h1 : (List.range (unarySpokes (encodeE n es)).length).flatMap (spokeBody (encodeE n es)) =
      bitEncode (allSpokeEdges n) := by
    rw [hs, allSpokeEdges, bitEncode_eq_flatMap, List.flatMap_assoc]
    exact List.flatMap_congr fun i _ => (spokeBody_eq _ i).trans (bitEncode_eq_flatMap _)
  have h2 : (List.range (unaryN (encodeE n es)).length).flatMap (vertBody (encodeE n es)) =
      bitEncode (allVertEdges n) := by
    rw [hn, allVertEdges, bitEncode_eq_flatMap, List.flatMap_assoc]
    exact List.flatMap_congr fun v _ => (vertBody_encodeE n es v).trans (bitEncode_eq_flatMap _)
  have h3 : (List.range (unaryM (encodeE n es)).length).flatMap (edgeBody (encodeE n es)) =
      bitEncode (allEdgeEdges n es) := by
    rw [hm, allEdgeEdges, bitEncode_eq_flatMap, List.flatMap_assoc]
    exact List.flatMap_congr fun j hj =>
      (edgeBody_encodeE n es (List.mem_range.mp hj)).trans (bitEncode_eq_flatMap _)
  have hi : bitEncode (inst n es) =
      delimit (bitEncode (numVerts n es.length)) ++
        (delimit (bitEncode (allEdges n es)) ++ bitEncode (2 : ℕ)) := rfl
  unfold reduceGraph
  rw [hi, h1, emitRef_encodeE, h2, h3, hn, hm]
  simp only [BinaryNatEncoding.bitEncode_nat, numVerts, allEdges, bitEncode_eq_flatMap,
    List.flatMap_append]

/-! ### Main theorem -/

/-- **SAT reduces to DIAMETERS DECOMPOSITION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Plesník (1982), Theorem 1 and Section 5; Crescenzi and
Kann, MINIMUM DIAMETERS DECOMPOSITION. -/
public theorem satDec_polyManyOneRed_diametersDecomposition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec diametersDecompositionDec := by
  classical
  refine ⟨reduceGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyReduceGraph, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [hx, reduceGraph_encodeE, diametersDecompositionDec, bitDecode_bitEncode]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, decide_eq_true_eq,
    and_iff_right (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩),
    and_iff_right (wellFormed_inst hb),
    colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨_, hc⟩ => feasible_of_colProper hb hc, colProper_of_feasible hb⟩

end MetaMathlibExt.Complexity.NPComplete.DiametersDecomposition
