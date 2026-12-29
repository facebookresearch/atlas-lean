/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage

/-!
# INDEPENDENT SET on banner-free graphs belongs to NP

A graph on `Fin n` has an independent set of at least `K` vertices exactly when the graph on `K`
vertices with no edges embeds into it as an induced subgraph. So on a decodable bit string
`(n, E, K)`, the question is the INDUCED SUBGRAPH ISOMORPHISM question for the instance
`(n, E, K, [])`. That instance is written from the input by copying its three fields, with no
arithmetic on the binary numbers `n` and `K`; `inducedSubgraphIsomorphism_mem_NP` and
`MetaMathlibExt.ComplexityTheory.comp_mem_NP` then give a verifier for it. The well-formedness of
that instance is the simplicity of the edge list `E`. The remaining conditions are tested in
polynomial time: the input decodes, `K ≠ 0` (the field of `K` is not empty), and the graph has no
induced banner. Every vertex of the banner has a neighbour, so
`GraphColoring.exists_isPolyTime_isIndContained` decides the last condition on well-formed
instances, taking the five vertices of a candidate copy only among the endpoints of listed edges.
The condition `K ≤ n` follows from the independent set.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification.Top (decode_delimit_append)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open InducedSubgraphIsomorphism (InducedSubgraphIsomorphismInstance
  InducedSubgraphIsomorphismFeasible inducedSubgraphIsomorphismDec)

-- Every vertex of the banner has a neighbour.
private theorem graphP_adj_exists : ∀ a, ∃ b, graphP.Adj a b := by
  unfold graphP Cslib.Complexity.Karp.edgeGraph
  decide

-- The bit string of the INDUCED SUBGRAPH ISOMORPHISM instance `(n, E, K, [])`, written from the
-- three fields of an input `(n, E, K)`.
private def pattern (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
    delimit (afterFrame (afterFrame x)))

private theorem polyPattern : IsPolyTime pattern :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit))

-- On a decodable input, `pattern` writes the instance `(n, E, K, [])`, and the field of `K` is
-- empty exactly when `K = 0`.
private theorem decode_pattern {x : List Bool} {i : TriangleFreeIndependentSetInstance}
    (hd : bitDecode x = some i) :
    bitDecode (α := InducedSubgraphIsomorphismInstance) (pattern x) =
      some (i.1, i.2.1, i.2.2, []) ∧
    (afterFrame (afterFrame x)).isEmpty = decide (i.2.2 = 0) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  have h₅ : bitDecode (α := List (ℕ × ℕ)) ([] : List Bool) = some [] := rfl
  have h₆ : bitDecode (α := ℕ × List (ℕ × ℕ)) (delimit (afterFrame (afterFrame x))) =
      some (K, []) := by
    rw [← List.append_nil (delimit _), decode_delimit_append, h₄, h₅]
    rfl
  refine ⟨by simp [pattern, decode_delimit_append, h₁, h₃, h₆], ?_⟩
  change some (decodeNat (afterFrame (afterFrame x))) = some K at h₄
  rw [Option.some.injEq] at h₄
  rw [← h₄]
  dsimp only
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, decodeNat_eq_zero_iff]

-- The graph on `K` vertices with no edges.
private theorem pattern_not_adj (n K : ℕ) (E : List (ℕ × ℕ)) (a b : Fin K) :
    ¬ (InducedSubgraphIsomorphism.GraphPattern (n, E, K, [])).Adj a b := by
  simp [InducedSubgraphIsomorphism.GraphPattern, Cslib.Complexity.Karp.edgeGraph]

-- An independent set of at least `K` vertices contains an induced copy of the edgeless graph
-- on `K` vertices. Conversely, the image of such a copy is independent.
private theorem feasible_iff (n K : ℕ) (E : List (ℕ × ℕ)) :
    TriangleFreeIndependentSetFeasible (n, E, K) ↔
      InducedSubgraphIsomorphismFeasible (n, E, K, []) := by
  constructor
  · rintro ⟨s, hs, hind⟩
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hs
    refine ⟨fun a => t.orderEmbOfFin htc a, (t.orderEmbOfFin htc).injective, fun a b => ?_⟩
    refine iff_of_false (pattern_not_adj n K E a b) fun h => ?_
    have ha := hts (t.orderEmbOfFin_mem htc a)
    have hb := hts (t.orderEmbOfFin_mem htc b)
    exact hind ha hb h.ne h
  · rintro ⟨f, hf, hadj⟩
    refine ⟨Finset.univ.map ⟨f, hf⟩, by simp, ?_⟩
    intro u hu v hv _ h
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact pattern_not_adj n K E a b ((hadj a b).mpr h)

-- An independent set of at least `K` vertices has `K ≤ n`.
private theorem le_of_feasible {n K : ℕ} {E : List (ℕ × ℕ)}
    (h : TriangleFreeIndependentSetFeasible (n, E, K)) : K ≤ n := by
  obtain ⟨s, hs, -⟩ := h
  simpa using hs.trans (Finset.card_le_univ s)

-- On every bit string, the problem is INDUCED SUBGRAPH ISOMORPHISM on the re-encoded instance,
-- together with a polynomial-time test.
private theorem restriction :
    ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x, independentSetBannerFreeDec x = true ↔
      (inducedSubgraphIsomorphismDec ∘ pattern) x = true ∧ t x = true := by
  classical
  obtain ⟨c, hc, hcP⟩ := GraphColoring.exists_isPolyTime_isIndContained graphP graphP_adj_exists
  refine ⟨fun x => (bitDecode (α := TriangleFreeIndependentSetInstance) x).isSome &&
      !(afterFrame (afterFrame x)).isEmpty && !c x, ?_, fun x => ?_⟩
  · have hid : IsPolyTime (fun x : List Bool => x) := isPolyTime_dup.comp isPolyTime_fst
    have hdec := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat) _ hid
    exact combine Bool.and (combine Bool.and hdec
      (polyNotB ((polyAfterFrame.comp polyAfterFrame).comp polyIsEmpty))) (polyNotB hc)
  · cases hd : bitDecode (α := TriangleFreeIndependentSetInstance) x with
    | none => simp [independentSetBannerFreeDec, hd]
    | some i =>
      obtain ⟨n, E, K⟩ := i
      obtain ⟨hp, hk⟩ := decode_pattern hd
      simp only [independentSetBannerFreeDec, Function.comp_apply, inducedSubgraphIsomorphismDec,
        hd, hp, hk, decide_eq_true_eq, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, ← feasible_iff]
      by_cases hw : GraphColoring.WellFormed (n, E, K)
      · have hG : GraphColoring.Graph (n, E, K) = Graph (n, E, K) := rfl
        have hcx := hcP x (n, E, K) hd hw
        rw [hG] at hcx
        simp only [WellFormed, InducedSubgraphIsomorphism.WellFormed, ← Bool.not_eq_true, hcx]
        obtain ⟨hw₁, hw₂⟩ := hw
        constructor
        · rintro ⟨⟨-, hP, hK, -⟩, hf⟩
          exact ⟨⟨⟨hw₁, hw₂, List.nodup_nil, by simp⟩, hf⟩, by omega, hP⟩
        · rintro ⟨⟨-, hf⟩, hK, hP⟩
          exact ⟨⟨⟨hw₁, hw₂⟩, hP, by omega, le_of_feasible hf⟩, hf⟩
      · simp only [GraphColoring.WellFormed] at hw
        simp only [WellFormed, InducedSubgraphIsomorphism.WellFormed]
        constructor
        · rintro ⟨⟨h, -⟩, -⟩
          exact absurd h hw
        · rintro ⟨⟨⟨h₁, h₂, -⟩, -⟩, -⟩
          exact absurd ⟨h₁, h₂⟩ hw

/-- **INDEPENDENT SET on `P`-free (banner-free) graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetBannerFree_mem_NP :
    independentSetBannerFreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, h⟩ := restriction
  obtain ⟨p, R, hR, hiff⟩ :=
    comp_mem_NP InducedSubgraphIsomorphism.inducedSubgraphIsomorphism_mem_NP polyPattern
  refine ⟨p, fun q => R q && t q.1, polyCombinePair hR (isPolyTime_fst.comp ht), fun x => ?_⟩
  rw [h x, hiff x]
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
