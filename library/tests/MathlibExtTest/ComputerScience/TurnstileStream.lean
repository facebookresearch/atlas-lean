/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TurnstileStream
import Mathlib.Tactic.NormNum

@[expose] public section

open MathlibExt.Probability.Streaming

namespace MathlibExtTest.ComputerScience.TurnstileStream

/-! ## A non-degenerate instance: the stream `0, 1, 0` over `Fin 3`

Each update inserts `+1`, so the frequency vector is `![2, 1, 0]`: a repeated element, a
singleton, and an absent coordinate. The support size is `F₀ = 2` and the moment is
`Fₚ = 2 ^ p + 1 ^ p + 0 ^ p = 2 ^ p + 1` for `p > 0`. -/

/-- The test stream over `Fin 3`: elements `0, 1, 0`, each inserted once. -/
def testStream : List (Fin 3 × ℤ) :=
  [((0 : Fin 3), (1 : ℤ)), ((1 : Fin 3), (1 : ℤ)), ((0 : Fin 3), (1 : ℤ))]

theorem testStream_map : testStream.map Prod.fst = [0, 1, 0] := rfl

theorem testStream_insertionOnly : IsInsertionOnly testStream := by
  simp only [IsInsertionOnly]
  decide

theorem testStream_freq_zero : AMS.freq (testStream.map Prod.fst) 0 = 2 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 0 = 2 := by decide
  simp [AMS.freq, testStream_map, hcount]

theorem testStream_freq_one : AMS.freq (testStream.map Prod.fst) 1 = 1 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 1 = 1 := by decide
  simp [AMS.freq, testStream_map, hcount]

theorem testStream_freq_two : AMS.freq (testStream.map Prod.fst) 2 = 0 := by
  have hcount : ([0, 1, 0] : List (Fin 3)).count 2 = 0 := by decide
  simp [AMS.freq, testStream_map, hcount]

-- A repeated element: the `0`-th coordinate is `2`.
example {p : ℝ} (hp : 0 < p) : (frequencyVector testStream 0 : ℝ) = 2 := by
  have h1 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).1 0
  rwa [testStream_freq_zero] at h1

-- An absent element: the `2`-nd coordinate is `0`.
example {p : ℝ} (hp : 0 < p) : frequencyVector testStream 2 = 0 := by
  have h1 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).1 2
  rw [testStream_freq_two] at h1
  exact_mod_cast h1

-- The support size is `F₀ = 2`, the number of distinct elements.
example {p : ℝ} (hp : 0 < p) : supportSize (frequencyVector testStream) = 2 := by
  have h2 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).2.1
  have hcard : (testStream.map Prod.fst).toFinset.card = 2 := by
    rw [testStream_map]
    decide
  rwa [hcard] at h2

-- The moment is `Fₚ = 2 ^ p + 1 ^ p + 0 ^ p = 2 ^ p + 1` for `p > 0`.
example {p : ℝ} (hp : 0 < p) : momentPow (frequencyVector testStream) p = 2 ^ p + 1 := by
  have h3 := (insertionOnly_correspondence hp testStream testStream_insertionOnly).2.2
  rw [h3, Fin.sum_univ_three, testStream_freq_zero, testStream_freq_one, testStream_freq_two,
    Real.one_rpow, Real.zero_rpow (ne_of_gt hp), add_zero]

end MathlibExtTest.ComputerScience.TurnstileStream

namespace GraphStreamExamples

open MathlibExt.Probability.Streaming.Graph

private def a : Edge (Fin 3) := ⟨s(0, 1), by decide⟩
private def b : Edge (Fin 3) := ⟨s(1, 2), by decide⟩
private def G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {a.val, b.val}
private def ins (e : Edge (Fin 3)) : Update (Fin 3) := (e, true)
private def del (e : Edge (Fin 3)) : Update (Fin 3) := (e, false)

private theorem ab_valid : Graph.IsInsertionOnly G [a, b] := by
  refine ⟨by decide, fun e ↦ ?_⟩
  simp [G, SimpleGraph.edgeSet_fromEdgeSet, e.property, Sym2.mem_diagSet, Subtype.ext_iff]

-- A history can insert the same label twice, provided there is an intervening deletion.
example : IsDynamic [ins a, del a, ins a] := by
  have nil : IsDynamic ([] : List (Update (Fin 3))) := by simp [IsDynamic, Graph.multiplicity]
  have first := (isDynamic_append_iff [] (ins a)).2 ⟨nil, by simp [ins, Graph.multiplicity]⟩
  have second := (isDynamic_append_iff [ins a] (del a)).2
    ⟨first, by simp [ins, del, Graph.multiplicity]⟩
  exact (isDynamic_append_iff [ins a, del a] (ins a)).2
    ⟨second, by simp [ins, del, Graph.multiplicity]⟩

-- The final multiplicity is legitimate but the first prefix deletes an absent edge.
example : Graph.multiplicity [del a, ins a] a.val = 0 ∧ ¬ IsDynamic [del a, ins a] := by
  constructor
  · simp [ins, del, Graph.multiplicity]
  · intro h
    have h₁ := h 1 (by decide) a.val
    simp [Graph.multiplicity, del] at h₁

-- A one-bit deterministic machine flags just the orders ending in a. It uses no random bits.
private def lastA : PassAlgorithm (Update (Fin 3)) 1 1 0 where
  init _ := 0
  step _ q input _ := match input with
    | none => q
    | some u => if u.1 = a then 1 else 0
  out q := (q.val : ℝ)

open scoped Classical in
private theorem seed_unique {α R : Type*} [Fintype R] [Unique R] {s : ℕ}
    (A : StreamingAlgorithm α R s) (r : R) (l : List α) (ok : List α → ℝ → Prop) :
    A.failProb ok l = if ok l (A.output r l) then 0 else 1 := by
  classical
  have univ : (Finset.univ : Finset R) = {r} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x r
  rw [StreamingAlgorithm.failProb, Fintype.card_unique, Nat.cast_one, div_one, univ,
    Finset.filter_singleton]
  split_ifs <;> simp_all

open scoped Classical in
private theorem failure_no_coins (A : PassAlgorithm (Update (Fin 3)) 1 1 0)
    (l : List (Update (Fin 3))) (ok : ℝ → Prop) :
    failureProbability A l ok =
      let inputs := passInputs 1 l
      if ok ((streamingImplementation A inputs.length).output (fun _ ↦ 0)
        (inputs.mapIdx fun j a ↦ (a, j))) then 0 else 1 := by
  let _ : Unique (Fin (2 ^ 0)) := (inferInstance : Unique (Fin 1))
  exact seed_unique (streamingImplementation A (passInputs 1 l).length) (fun _ ↦ 0)
    ((passInputs 1 l).mapIdx fun j x ↦ (x, j)) (fun _ y ↦ ok y)

private theorem good_order : failureProbability lastA [ins a, ins b] (· = 0) = 0 := by
  rw [failure_no_coins]; apply ite_eq_left
  have h : b ≠ a := by decide
  norm_num [passInputs, List.finRange_succ, StreamingAlgorithm.output, streamingImplementation,
    lastA, ins, h, List.mapIdx_cons]

private theorem bad_order : failureProbability lastA [ins b, ins a] (· = 0) = 1 := by
  rw [failure_no_coins]; apply ite_eq_right
  have h : b ≠ a := by decide
  norm_num [passInputs, List.finRange_succ, StreamingAlgorithm.output, streamingImplementation,
    lastA, ins, h, List.mapIdx_cons]

-- Average failure is exactly 1/2; picking the bad order gives failure 1. Thus the
-- factorial factor is attained already on this two-edge graph.
example : randomOrderFailure lastA G (· = 0) = 1 / 2 := by
  rw [randomOrderFailure_eq lastA ab_valid]
  have perms : [a,b].permutations = [[a,b],[b,a]] := by
    simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
      List.permutationsAux2]
  rw [perms]
  change ((failureProbability lastA [ins a, ins b] (· = 0) +
    (failureProbability lastA [ins b, ins a] (· = 0) + 0)) / (2 : ℝ)) = _
  rw [good_order, bad_order]; norm_num

-- Re-reading a stream does not reshuffle it. Even an empty update list produces one marker
-- on each pass, while zero passes produce no marker or update.
example : passInputs 2 [false, true] =
    [(0, none), (0, some false), (0, some true), (1, none), (1, some false), (1, some true)] := by
  decide

example : passInputs 3 ([] : List Bool) = [(0, none), (1, none), (2, none)] := by decide

example : passInputs 0 [true] = [] := by decide

-- Independent coins in the initial state and the empty pass's start marker: the one-bit
-- machine accepts equal bits, so exactly two out of four tapes fail.
private def compareCoins : PassAlgorithm (Update (Fin 3)) 1 1 1 where
  init coin := coin
  step _ q _ coin := if q = coin then 0 else 1
  out q := q.val

private theorem two_bad_tapes : failingTapes compareCoins [] (· = 0) = 2 := by
  classical
  simp only [failingTapes, passInputs, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.append_nil,
    List.length_cons, List.length_nil, List.mapIdx_cons, List.mapIdx_nil, streamingImplementation,
    StreamingAlgorithm.output, compareCoins, List.foldl_cons, List.foldl_nil]
  let tapes := Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 0 ≠ x 1)
  calc
    _ = tapes.card := by
      congr 1; apply Finset.filter_congr; intro x _
      change (¬ ((if x 0 = x 1 then 0 else 1 : Fin 2).val : ℝ) = 0) ↔ x 0 ≠ x 1
      by_cases h : x 0 = x 1 <;> simp [h]
    _ = 2 := by decide +revert

example : randomOrderFailure compareCoins (⊥ : SimpleGraph (Fin 3)) (· = 0) = 1 / 2 := by
  have empty : Graph.IsInsertionOnly (⊥ : SimpleGraph (Fin 3)) [] := by simp [Graph.IsInsertionOnly]
  rw [randomOrderFailure_joint compareCoins empty]
  simp [List.permutations_nil, two_bad_tapes]; norm_num

end GraphStreamExamples
