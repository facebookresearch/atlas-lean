/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijnJunctions
public meta import CSLibExt.Bioinformatics.Assembly.DeBruijnJunctions
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for junction positions and the compacted de Bruijn graph

Executed fixtures, over the alphabet `Fin 4` (`A, C, G, T` as `0, 1, 2, 3`): the two genomes of
Figure 1 of Minkin, Pham and Medvedev (TwoPaCo) with `k = 2`, whose junctions are `TG`, `AC` and
`TC` and whose compacted graph has the three edges spelled `TGGCAC`, `ACGTC` and `ACTTC`; an
overlap of `2`-mers that is no edge of the edge-centric graph; a cycle
through a junction; a substring that occurs twice, which gives one edge; a string of exactly `k`
letters (one isolated vertex) and one of fewer; a self-loop; the two passes of Filter-Junctions,
the first with a filter that answers every query positively; the degrees of the links; and the
boundary `k = 0`, where two junction-flanked substrings have the same walk. Closed checks: the
theorem instantiated, and a model of independent coins that satisfies the hypotheses of the
false-junction clause for every `q` in `[0, 1]`, so that the clause holds for Figure 1. Each run
throws on a disagreement.
-/

namespace Cslib.Bioinformatics.Assembly.DeBruijnJunctions

open Cslib.Bioinformatics.Assembly.DeBruijn MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.BloomFilter (expApprox expApprox_nonneg_le_one)

/-- A DNA string over `Fin 4`: `A, C, G, T` as `0, 1, 2, 3`. -/
def dna (s : String) : List (Fin 4) :=
  s.toList.map fun c => if c = 'A' then 0 else if c = 'C' then 1 else if c = 'G' then 2 else 3

/-- The two genomes of Figure 1 of TwoPaCo. -/
def S₁ : Finset (List (Fin 4)) := {dna "TGGCACGTC", dna "TGGCACTTC"}

-- `AC` has two outgoing and `TC` two incoming edges; `TG` and `TC` are sentinels.
#guard outDeg S₁ 2 (dna "AC") = 2 ∧ inDeg S₁ 2 (dna "TC") = 2 ∧ IsSentinel S₁ 2 (dna "TG")
#guard (vertices S₁ 2).filter (IsJunction S₁ 2) = {dna "TG", dna "AC", dna "TC"}
#guard junctionPositions S₁ 2 = {(dna "TGGCACGTC", 0), (dna "TGGCACGTC", 4),
  (dna "TGGCACGTC", 7), (dna "TGGCACTTC", 0), (dna "TGGCACTTC", 4), (dna "TGGCACTTC", 7)}
-- The graph that the junction positions imply.
#guard positionVertices 2 (junctionPositions S₁ 2) = {dna "TG", dna "AC", dna "TC"}
#guard positionEdges 2 (junctionPositions S₁ 2) =
  {kmers 2 (dna "TGGCAC"), kmers 2 (dna "ACGTC"), kmers 2 (dna "ACTTC")}
-- Its edges are the maximal non-branching paths, spelled by the junction-flanked substrings.
#guard ∀ p ∈ positionEdges 2 (junctionPositions S₁ 2), IsMaximalNonBranchingPath S₁ 2 p
#guard IsJunctionFlanked S₁ 2 (dna "TGGCAC") ∧ IsJunctionFlanked S₁ 2 (dna "ACGTC") ∧
  IsJunctionFlanked S₁ 2 (dna "ACTTC")
-- A single junction `k`-mer is not junction-flanked; nor is a window whose ends are links.
#guard ¬IsJunctionFlanked S₁ 2 (dna "AC") ∧ ¬IsJunctionFlanked S₁ 2 (dna "GGCA")
-- A non-branching path that is not maximal, and a path through the junction `AC`.
#guard IsNonBranchingPath S₁ 2 (kmers 2 (dna "GGCA")) ∧
  ¬IsMaximalNonBranchingPath S₁ 2 (kmers 2 (dna "GGCA"))
#guard IsPath S₁ 2 (kmers 2 (dna "CACG")) ∧ ¬IsNonBranchingPath S₁ 2 (kmers 2 (dna "CACG"))
-- The links, each with one incoming and one outgoing edge and three absent words on each side.
#guard links S₁ 2 = {dna "GG", dna "GC", dna "CA", dna "CG", dna "GT", dna "CT", dna "TT"}
#guard ∀ v ∈ links S₁ 2, inDeg S₁ 2 v = 1 ∧ outDeg S₁ 2 v = 1 ∧
  (Finset.univ.filter fun c => c :: v ∉ edgeWords S₁ 2).card = 3 ∧
  (Finset.univ.filter fun c => v ++ [c] ∉ edgeWords S₁ 2).card = 3
#guard (edgeWords S₁ 2).card = 10 ∧ (edges S₁ 2).card = 10

-- Filter-Junctions with exact answers keeps the junction positions only.
#guard filterJunctions S₁ 2 (exactAnswers S₁ 2) (positions S₁ 2) = junctionPositions S₁ 2
-- A filter that answers every query positively keeps every position in the first pass; the
-- second pass removes the false candidates.
#guard filterJunctions S₁ 2 (fun _ _ => true) (positions S₁ 2) = positions S₁ 2
#guard filterJunctions S₁ 2 (exactAnswers S₁ 2)
  (filterJunctions S₁ 2 (fun _ _ => true) (positions S₁ 2)) = junctionPositions S₁ 2
-- With such a filter every link is a false-positive junction.
#guard falseJunctions S₁ 2 (fun _ _ => true) = links S₁ 2

-- `G(S, k)` is edge-centric: `GA` and `AC` overlap in `A`, an edge of the node-centric graph of the
-- `2`-mers of `ACGA`, but `GAC` does not occur in `ACGA`.
#guard CompactedDeBruijn.deBruijnAdj (vertices {dna "ACGA"} 2) (dna "GA") (dna "AC") ∧
  (dna "GA", dna "AC") ∉ edges {dna "ACGA"} 2

-- A cycle through the junction `A` (the first and last `1`-mer of `ACGA`).
#guard positionEdges 1 (junctionPositions {dna "ACGA"} 1) = {kmers 1 (dna "ACGA")}
#guard IsMaximalNonBranchingPath {dna "ACGA"} 1 (kmers 1 (dna "ACGA"))
-- A substring that occurs twice gives one edge.
#guard (junctionPositions {dna "ACGACGA"} 1).card = 3 ∧
  positionEdges 1 (junctionPositions {dna "ACGACGA"} 1) = {kmers 1 (dna "ACGA")}
-- A string of exactly `k` letters is an isolated vertex, a junction with no edge.
#guard positionVertices 3 (junctionPositions {dna "ACG"} 3) = {dna "ACG"} ∧
  edges {dna "ACG"} 3 = ∅ ∧ positionEdges 3 (junctionPositions {dna "ACG"} 3) = ∅
-- A string of fewer than `k` letters contributes nothing.
#guard vertices {dna "AC"} 3 = ∅ ∧ junctionPositions {dna "AC"} 3 = ∅
-- A self-loop at the sentinel `AA`.
#guard edges {dna "AAAA"} 2 = {(dna "AA", dna "AA")} ∧
  positionEdges 2 (junctionPositions {dna "AAAA"} 2) = {[dna "AA", dna "AA"]} ∧
  IsMaximalNonBranchingPath {dna "AAAA"} 2 [dna "AA", dna "AA"]

-- For `k = 0` the bijection fails: `A` and `C` are junction-flanked substrings of `AC` with the
-- same walk of `0`-mers.
#guard IsJunctionFlanked {dna "AC"} 0 (dna "A") ∧ IsJunctionFlanked {dna "AC"} 0 (dna "C") ∧
  kmers 0 (dna "A") = kmers 0 (dna "C")

-- The theorem, instantiated.
example : compactedEdges S₁ 2 = ↑(positionEdges 2 (junctionPositions S₁ 2)) :=
  (junctionPositions_determine_compacted.{0, 0} S₁ (by decide)).2.2.1

example : Set.BijOn (kmers 2) {t | IsJunctionFlanked S₁ 2 t}
    {p | IsMaximalNonBranchingPath S₁ 2 p} :=
  (junctionPositions_determine_compacted.{0, 0} S₁ (by decide)).1

section Coins

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- One independent coin, `true` with probability `q`, for each query at each link. -/
noncomputable def coinMeasure (S : Finset (List α)) (k : ℕ) (q : unitInterval) :
    Measure ((↥(links S k) × (α ⊕ α)) → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false q

instance (S : Finset (List α)) (k : ℕ) (q : unitInterval) :
    IsProbabilityMeasure (coinMeasure S k q) := by
  unfold coinMeasure
  infer_instance

/-- Answers `true` for each `(k + 1)`-mer of `S`, the coin of the query at a link otherwise, and
`false` at the other vertices. -/
def coinAnswers (S : Finset (List α)) (k : ℕ) (ω : (↥(links S k) × (α ⊕ α)) → Bool)
    (v : List α) (x : α ⊕ α) : Bool :=
  if queryWord v x ∈ edgeWords S k then true else if h : v ∈ links S k then ω (⟨v, h⟩, x) else false

/-- The coins satisfy the hypotheses of the false-junction clause. -/
theorem coinAnswers_model (S : Finset (List α)) (k : ℕ) (q : unitInterval) :
    (∀ v x, Measurable fun ω => coinAnswers S k ω v x) ∧
      (∀ ω v x, queryWord v x ∈ edgeWords S k → coinAnswers S k ω v x = true) ∧
      (∀ v ∈ links S k, ∀ x, queryWord v x ∉ edgeWords S k →
        coinMeasure S k q {ω | coinAnswers S k ω v x = true} = ENNReal.ofReal q) ∧
      ∀ v ∈ links S k, iIndepFun (fun x ω => coinAnswers S k ω v x) (coinMeasure S k q) := by
  refine ⟨fun v x => ?_, fun ω v x hx => by simp [coinAnswers, hx], fun v hv x hx => ?_,
    fun v hv => ?_⟩
  · unfold coinAnswers
    split_ifs
    exacts [measurable_const, measurable_pi_apply _, measurable_const]
  · have hset : {ω | coinAnswers S k ω v x = true} =
        (fun ω : (↥(links S k) × (α ⊕ α)) → Bool => ω (⟨v, hv⟩, x)) ⁻¹' {true} := by
      ext ω
      simp [coinAnswers, hx, hv]
    have hpres := (measurePreserving_eval (fun _ : ↥(links S k) × (α ⊕ α) =>
      bernoulliMeasure true false q) (⟨v, hv⟩, x)).measure_preimage
      (s := ({true} : Set Bool)) (measurableSet_singleton true).nullMeasurableSet
    rw [hset, coinMeasure]
    refine hpres.trans ?_
    rw [bernoulliMeasure_apply q (measurableSet_singleton true)]
    simp only [Set.mem_singleton_iff, ite_true, Bool.false_eq_true, ite_false]
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg q.2.1]
    rfl
  · have hcoords : iIndepFun (fun i ω => ω i) (coinMeasure S k q) :=
      iIndepFun_pi (X := fun _ (b : Bool) => b) fun _ => measurable_id.aemeasurable
    have hsub := (hcoords.precomp (g := fun x : α ⊕ α => ((⟨v, hv⟩ : ↥(links S k)), x))
      (fun x y h => (Prod.mk.inj h).2)).comp
      (fun x b => if queryWord v x ∈ edgeWords S k then true else b)
      (fun _ => measurable_of_countable _)
    convert hsub using 1
    funext x ω
    simp [coinAnswers, hv]

end Coins

-- The false-junction clause for Figure 1: the coins model its hypotheses, so the expected
-- number of false-positive junctions is `7 (1 - (1 - q) ^ 6)` for the seven links.
example (b h : ℕ) :
    ∫ ω, ((falseJunctions S₁ 2 (coinAnswers S₁ 2 ω)).card : ℝ) ∂(coinMeasure S₁ 2
      ⟨expApprox b (edges S₁ 2).card h, expApprox_nonneg_le_one (Nat.cast_nonneg _) _ _⟩) =
      (links S₁ 2).card * (1 - (1 - expApprox b (edges S₁ 2).card h) ^ 6) := by
  obtain ⟨hmeas, hsound, hrate, hindep⟩ := coinAnswers_model S₁ 2
    ⟨expApprox b (edges S₁ 2).card h, expApprox_nonneg_le_one (Nat.cast_nonneg _) _ _⟩
  exact ((junctionPositions_determine_compacted.{0, 0} S₁ (by decide)).2.2.2.2.2 (by decide)).2 b h
    |>.2 _ _ hmeas hsound hrate hindep

end Cslib.Bioinformatics.Assembly.DeBruijnJunctions
