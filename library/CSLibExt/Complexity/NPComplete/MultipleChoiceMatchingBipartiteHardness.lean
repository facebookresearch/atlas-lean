/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, K = |V|/2)

This module proves the polynomial-time many-one reduction
`MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite`:
`satDec_polyManyOneRed_multipleChoiceMatchingBipartite`, reducing SAT to MULTIPLE CHOICE MATCHING
restricted to bipartite graphs, edge classes of size at most `2`, and `K = |V|/2`.

The reduction first applies `Cslib.Complexity.Karp.reduceCol`, producing a loopless 3-COLOR
instance `(n, es)` with `n ≥ 3` and `m = es.length ≥ 3`. From `(n, es)` it builds a bipartite
instance on `6 * n * (m + 2)` vertices with `K = 3 * n * (m + 2)`, where every edge connects an
even vertex to an odd vertex:

* For each source vertex `u < n`, a 6-vertex selector gadget on `{6u, ..., 6u + 5}` with three
  choice edges `(6u, 6u + 1)`, `(6u, 6u + 3)`, `(6u, 6u + 5)` and four dummy edges in unique
  singleton classes; any perfect matching matches `6u` to `6u + 2k + 1` for a unique `k < 3`,
  recording the color `k` of `u`, and can complete the remaining four vertices regardless of `k`.
* For each source vertex `u < n` and color `k < 3`, an even cycle of length `2(m + 1)` alternating
  `m + 1` true edges `T(u, k, j)` and `m + 1` false edges `F(u, k, j)`. The wrap-around false edge
  `F(u, k, m)` shares a 2-edge class `4(3u + k)` with the selector choice edge `(6u, 6u + 2k + 1)`,
  so choosing color `k` at `u` forces every true edge `T(u, k, j)` into the matching.
* For each source edge `e_j = (u_j, v_j)` (`j < m`) and each color `k < 3`, the two true edges
  `T(u_j, k, j)` and `T(v_j, k, j)` share the 2-edge class `4(3j + k) + 1`, forbidding `u_j` and
  `v_j` from both receiving color `k`. Every remaining edge gets a unique singleton class.

The bitstring map is assembled in polynomial time without custom Turing machines, from
`PHCollapse.polySize`, `PHCollapse.polyLengthLe`, `StreamScan.polyScan`, `FrameLoop`,
`ClosestBinarySucc.incBits`, and `IsPolyTime.iterate`.

For the underlying NP-hardness result:
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT55] MULTIPLE CHOICE MATCHING, p. 203
  (comment) (not read; unverified);
* A. Itai, M. Rodeh and S. L. Tanimoto, "Some matching problems for bipartite graphs",
  Journal of the ACM 25 (1978), 517-525, doi:10.1145/322092.322093 (not read; unverified);
* A. Itai and M. Rodeh, "Some matching problems", Automata, Languages and Programming (ICALP
  1977), Lecture Notes in Computer Science 52, Springer (1977), 258-268,
  doi:10.1007/3-540-08342-1_20 (not read; unverified).

The reduction through 3-COLOR constructed in this module is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite

open MultipleChoiceMatching (MultipleChoiceMatchingInstance Graph MultipleChoiceMatchingFeasible
  edgeList)
open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

/-! ### The graph construction from 3-COLOR -/

/-- The seven edges of the selector gadget for source vertex `u`, on vertices `6u, ..., 6u + 5`.
Every edge runs from an even vertex to an odd vertex. -/
private def selEdgesOf (u : ℕ) : List (ℕ × ℕ × ℕ) :=
  [ (6 * u,     6 * u + 1, 4 * (3 * u)),
    (6 * u,     6 * u + 3, 4 * (3 * u + 1)),
    (6 * u,     6 * u + 5, 4 * (3 * u + 2)),
    (6 * u + 2, 6 * u + 1, 4 * (4 * u) + 2),
    (6 * u + 2, 6 * u + 3, 4 * (4 * u + 1) + 2),
    (6 * u + 4, 6 * u + 3, 4 * (4 * u + 2) + 2),
    (6 * u + 4, 6 * u + 5, 4 * (4 * u + 3) + 2) ]

/-- All selector gadget edges for source vertices `0, ..., n - 1`. -/
private def selEdges (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap selEdgesOf

/-- Base vertex of the cycle for source vertex `u` and color `k`. -/
private def cycBase (n m u k : ℕ) : ℕ :=
  6 * n + (3 * u + k) * (2 * m + 2)

/-- The non-wrap edges of cycle `(u, k)` starting at vertex `a` and source-edge index `j`. -/
private def cycStepEdges (u k : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, _, [] => []
  | a, j, (uj, vj) :: rest =>
    let b := a + 1
    let aNext := a + 2
    let cT := if u = uj ∨ u = vj then 4 * (3 * j + k) + 1 else 4 * a + 3
    let cF := 4 * b + 3
    (a, b, cT) :: (aNext, b, cF) :: cycStepEdges u k aNext (j + 1) rest

/-- The wrap-around pair of edges closing a cycle of length `2(m + 1)` based at `B`. -/
private def cycWrapEdges (B m u k : ℕ) : List (ℕ × ℕ × ℕ) :=
  let a := B + 2 * m
  let b := a + 1
  [(a, b, 4 * a + 3), (B, b, 4 * (3 * u + k))]

/-- All edges of the cycle for source vertex `u` and color `k`. -/
private def cycEdgesOf (n : ℕ) (es : List (ℕ × ℕ)) (u k : ℕ) : List (ℕ × ℕ × ℕ) :=
  let B := cycBase n es.length u k
  cycStepEdges u k B 0 es ++ cycWrapEdges B es.length u k

/-- All cycle edges for source vertices `0, ..., n - 1` and colors `0, 1, 2`. -/
private def cycEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    cycEdgesOf n es u 0 ++ cycEdgesOf n es u 1 ++ cycEdgesOf n es u 2

/-- The MULTIPLE CHOICE MATCHING instance built from a 3-COLOR graph `(n, es)`. -/
private def target (n : ℕ) (es : List (ℕ × ℕ)) : MultipleChoiceMatchingInstance :=
  (6 * n * (es.length + 2), selEdges n ++ cycEdges n es, 3 * n * (es.length + 2))

/-! ### Membership characterization and well-formedness -/

private theorem mem_cycStepEdges {u k : ℕ} :
    ∀ {a j : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ × ℕ},
      e ∈ cycStepEdges u k a j es →
        ∃ (t : ℕ) (ht : t < es.length),
          (e = (a + 2 * t, a + 2 * t + 1,
              if u = es[t].1 ∨ u = es[t].2 then 4 * (3 * (j + t) + k) + 1
              else 4 * (a + 2 * t) + 3)) ∨
          e = (a + 2 * t + 2, a + 2 * t + 1, 4 * (a + 2 * t + 1) + 3)
  | _, _, [], _, h => by simp [cycStepEdges] at h
  | a, j, (uj, vj) :: rest, e, h => by
    simp only [cycStepEdges, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨0, Nat.zero_lt_succ _, Or.inl (by simp)⟩
    · exact ⟨0, Nat.zero_lt_succ _, Or.inr (by simp)⟩
    · obtain ⟨t, ht, h⟩ := mem_cycStepEdges h
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
      rcases h with rfl | rfl
      · left; simp only [List.getElem_cons_succ]; ring_nf
      · right; ring_nf

private theorem cycStepEdges_mem_true {u k : ℕ} :
    ∀ {a j : ℕ} {es : List (ℕ × ℕ)} {t : ℕ} (ht : t < es.length),
      (a + 2 * t, a + 2 * t + 1,
        if u = es[t].1 ∨ u = es[t].2 then 4 * (3 * (j + t) + k) + 1
        else 4 * (a + 2 * t) + 3) ∈ cycStepEdges u k a j es
  | _, _, [], _, ht => absurd ht (Nat.not_lt_zero _)
  | a, j, (uj, vj) :: rest, 0, _ => by simp [cycStepEdges]
  | a, j, (uj, vj) :: rest, t + 1, ht => by
    simp only [cycStepEdges, List.mem_cons]
    right; right
    have ih := cycStepEdges_mem_true (u := u) (k := k) (a := a + 2) (j := j + 1)
      (Nat.lt_of_succ_lt_succ ht)
    have h1 : a + 2 + 2 * t = a + 2 * (t + 1) := by omega
    have h2 : j + 1 + t = j + (t + 1) := by omega
    simpa only [h1, h2, List.getElem_cons_succ] using ih

private theorem cycStepEdges_mem_false {u k : ℕ} :
    ∀ {a j : ℕ} {es : List (ℕ × ℕ)} {t : ℕ}, t < es.length →
      (a + 2 * t + 2, a + 2 * t + 1, 4 * (a + 2 * t + 1) + 3) ∈ cycStepEdges u k a j es
  | _, _, [], _, ht => absurd ht (Nat.not_lt_zero _)
  | a, j, (uj, vj) :: rest, 0, _ => by simp [cycStepEdges]
  | a, j, (uj, vj) :: rest, t + 1, ht => by
    simp only [cycStepEdges, List.mem_cons]
    right; right
    have ih := cycStepEdges_mem_false (u := u) (k := k) (a := a + 2) (j := j + 1)
      (Nat.lt_of_succ_lt_succ ht)
    have h1 : a + 2 + 2 * t = a + 2 * (t + 1) := by omega
    simpa only [h1] using ih

private theorem cycBase_even (n m u k : ℕ) : cycBase n m u k % 2 = 0 := by
  unfold cycBase
  have hm : (2 * m + 2) % 2 = 0 := by omega
  simp [Nat.add_mod, Nat.mul_mod, hm]

private theorem cycBase_lt {n m u k : ℕ} (hu : u < n) (hk : k < 3) :
    cycBase n m u k + (2 * m + 2) ≤ 6 * n * (m + 2) := by
  unfold cycBase
  have h1 : 3 * u + k + 1 ≤ 3 * n := by omega
  have h2 : (3 * u + k + 1) * (2 * m + 2) ≤ 3 * n * (2 * m + 2) :=
    Nat.mul_le_mul_right _ h1
  nlinarith

private theorem mem_selEdges_props {n : ℕ} {e : ℕ × ℕ × ℕ} (h : e ∈ selEdges n) :
    e.1 < 6 * n ∧ e.2.1 < 6 * n ∧ e.1 % 2 = 0 ∧ e.2.1 % 2 = 1 ∧
      (e.2.2 % 4 = 0 ∨ e.2.2 % 4 = 2) := by
  simp only [selEdges, List.mem_flatMap, List.mem_range] at h
  obtain ⟨u, hu, he⟩ := h
  simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem mem_cycEdgesOf_props {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ} {e : ℕ × ℕ × ℕ}
    (h : e ∈ cycEdgesOf n es u k) :
    cycBase n es.length u k ≤ e.1 ∧ e.1 < cycBase n es.length u k + (2 * es.length + 2) ∧
      cycBase n es.length u k ≤ e.2.1 ∧ e.2.1 < cycBase n es.length u k + (2 * es.length + 2) ∧
      e.1 % 2 = 0 ∧ e.2.1 % 2 = 1 ∧
      (e.2.2 % 4 = 0 ∨ e.2.2 % 4 = 1 ∨ e.2.2 % 4 = 3) := by
  have hev := cycBase_even n es.length u k
  simp only [cycEdgesOf, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨t, ht, h | h⟩ := mem_cycStepEdges h
    · subst h
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      split_ifs <;> omega
    · subst h
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> dsimp only <;> omega

private theorem mem_cycEdges_iff {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ × ℕ} :
    e ∈ cycEdges n es ↔ ∃ u < n, ∃ k < 3, e ∈ cycEdgesOf n es u k := by
  simp only [cycEdges, List.mem_flatMap, List.mem_range, List.mem_append]
  constructor
  · rintro ⟨u, hu, (h | h) | h⟩
    · exact ⟨u, hu, 0, by omega, h⟩
    · exact ⟨u, hu, 1, by omega, h⟩
    · exact ⟨u, hu, 2, by omega, h⟩
  · rintro ⟨u, hu, k, hk, h⟩
    refine ⟨u, hu, ?_⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [h]

private theorem mem_target_props {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (h : e ∈ (target n es).2.1) :
    e.1 < (target n es).1 ∧ e.2.1 < (target n es).1 ∧ e.1 % 2 = 0 ∧ e.2.1 % 2 = 1 := by
  simp only [target, List.mem_append] at h ⊢
  rcases h with h | h
  · obtain ⟨h1, h2, h3, h4, -⟩ := mem_selEdges_props h
    exact ⟨by nlinarith, by nlinarith, h3, h4⟩
  · obtain ⟨u, hu, k, hk, he⟩ := mem_cycEdges_iff.mp h
    obtain ⟨_, h1, _, h2, h3, h4, -⟩ := mem_cycEdgesOf_props he
    have hb := cycBase_lt (m := es.length) hu hk
    exact ⟨by omega, by omega, h3, h4⟩

private theorem selEdges_edgeList_nodup (n : ℕ) :
    ((selEdges n).map fun e => (e.1, e.2.1)).Nodup := by
  simp only [selEdges, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · simp only [selEdgesOf, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true,
      and_true]
    omega
  · refine List.nodup_range.imp_of_mem fun {u u'} _ _ hne p hp hp' => ?_
    simp only [selEdgesOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hp hp'
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp' with h | h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega

private theorem cycStepEdges_edgeList_nodup (u k : ℕ) :
    ∀ (a j : ℕ) (es : List (ℕ × ℕ)),
      ((cycStepEdges u k a j es).map fun e => (e.1, e.2.1)).Nodup
  | _, _, [] => List.nodup_nil
  | a, j, (uj, vj) :: rest => by
    have ih := cycStepEdges_edgeList_nodup u k (a + 2) (j + 1) rest
    simp only [cycStepEdges, List.map_cons, List.nodup_cons, List.mem_cons, Prod.mk.injEq,
      List.mem_map, not_or]
    refine ⟨⟨by omega, fun ⟨e, he, hEq⟩ => ?_⟩, fun ⟨e, he, hEq⟩ => ?_, ih⟩
    · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges he <;> dsimp only at hEq <;> omega
    · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges he <;> dsimp only at hEq <;> omega

private theorem cycEdgesOf_edgeList_nodup {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    (u k : ℕ) : ((cycEdgesOf n es u k).map fun e => (e.1, e.2.1)).Nodup := by
  simp only [cycEdgesOf, List.map_append]
  rw [List.nodup_append]
  refine ⟨cycStepEdges_edgeList_nodup u k _ 0 es, ?_, ?_⟩
  · simp only [cycWrapEdges, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      Prod.mk.injEq, List.nodup_nil, and_true]
    exact ⟨by omega, List.not_mem_nil⟩
  · intro p hp q hq hpq
    subst hpq
    simp only [List.mem_map] at hp hq
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨e', he', hEq⟩ := hq
    obtain ⟨t, ht, rfl | rfl⟩ := mem_cycStepEdges he <;>
      simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he' <;>
      rcases he' with rfl | rfl <;>
      simp only [Prod.mk.injEq] at hEq <;> omega

private theorem cycBase_disjoint {n m u k u' k' : ℕ} (hk : k < 3) (hk' : k' < 3)
    (hne : (u, k) ≠ (u', k')) {x : ℕ}
    (hx : cycBase n m u k ≤ x ∧ x < cycBase n m u k + (2 * m + 2))
    (hx' : cycBase n m u' k' ≤ x ∧ x < cycBase n m u' k' + (2 * m + 2)) : False := by
  have hneq : 3 * u + k ≠ 3 * u' + k' := fun h => hne (Prod.ext (by omega) (by omega))
  unfold cycBase at hx hx'
  rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
  · have : (3 * u + k + 1) * (2 * m + 2) ≤ (3 * u' + k') * (2 * m + 2) :=
      Nat.mul_le_mul_right _ hlt
    nlinarith
  · have : (3 * u' + k' + 1) * (2 * m + 2) ≤ (3 * u + k) * (2 * m + 2) :=
      Nat.mul_le_mul_right _ hgt
    nlinarith

private theorem cycEdges_edgeList_nodup {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length) :
    ((cycEdges n es).map fun e => (e.1, e.2.1)).Nodup := by
  have hdisj : ∀ {u k u' k'}, u < n → u' < n → k < 3 → k' < 3 → (u, k) ≠ (u', k') →
      ∀ p ∈ (cycEdgesOf n es u k).map fun e => (e.1, e.2.1),
        p ∉ (cycEdgesOf n es u' k').map fun e => (e.1, e.2.1) := by
    intro u k u' k' hu hu' hk hk' hne p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', hEq⟩ := List.mem_map.mp hp'
    have h1 := mem_cycEdgesOf_props he
    have h2 := mem_cycEdgesOf_props he'
    have hx : e.1 = e'.1 := (Prod.mk.inj hEq).1.symm
    exact cycBase_disjoint hk hk' hne ⟨h1.1, h1.2.1⟩ ⟨hx ▸ h2.1, hx ▸ h2.2.1⟩
  simp only [cycEdges, List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨fun u hu => ?_, ?_⟩
  · have hu' : u < n := List.mem_range.mp hu
    simp only [List.map_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨cycEdgesOf_edgeList_nodup hm u 0, cycEdgesOf_edgeList_nodup hm u 1,
        fun p hp q hq hpq => hdisj hu' hu' (by omega) (by omega) (by simp) p hp (hpq ▸ hq)⟩,
      cycEdgesOf_edgeList_nodup hm u 2, fun p hp q hq hpq => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact hdisj hu' hu' (by omega) (by omega) (by simp) p hp (hpq ▸ hq)
    · exact hdisj hu' hu' (by omega) (by omega) (by simp) p hp (hpq ▸ hq)
  · refine List.nodup_range.imp_of_mem fun {u u'} hu hu' hne p hp hp' => ?_
    have hu1 : u < n := List.mem_range.mp hu
    have hu2 : u' < n := List.mem_range.mp hu'
    simp only [List.map_append, List.mem_append] at hp hp'
    rcases hp with (hp | hp) | hp <;> rcases hp' with (hp' | hp') | hp' <;>
      exact hdisj hu1 hu2 (by omega) (by omega) (by simp [hne]) p hp hp'

private theorem target_edgeList_nodup {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length) :
    (edgeList (target n es)).Nodup := by
  simp only [edgeList, target, List.map_append]
  rw [List.nodup_append]
  refine ⟨selEdges_edgeList_nodup n, cycEdges_edgeList_nodup hm, fun p hp q hq hpq => ?_⟩
  subst hpq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  obtain ⟨e', he', hEq⟩ := List.mem_map.mp hq
  have h1 := (mem_selEdges_props he).1
  obtain ⟨u, hu, k, hk, he'⟩ := mem_cycEdges_iff.mp he'
  have h2 := (mem_cycEdgesOf_props he').1
  have hB : 6 * n ≤ cycBase n es.length u k := Nat.le_add_right _ _
  have hx : e.1 = e'.1 := (Prod.mk.inj hEq).1.symm
  omega

private theorem target_class_le_two {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length) (c : ℕ) :
    ((target n es).2.1.filter fun e => e.2.2 = c).length ≤ 2 := by
  have hnd : ((target n es).2.1.filter fun e => e.2.2 = c).Nodup :=
    (List.Nodup.of_map _ (target_edgeList_nodup hm)).filter _
  have le_two : ∀ x y : ℕ × ℕ × ℕ,
      (∀ e ∈ ((target n es).2.1.filter fun e => e.2.2 = c), e = x ∨ e = y) →
      ((target n es).2.1.filter fun e => e.2.2 = c).length ≤ 2 := fun x y h => by
    classical
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Finset.card_le_card (t := ({x, y} : Finset (ℕ × ℕ × ℕ))) fun e he => ?_).trans
      (Finset.card_le_two (a := x) (b := y))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h e (List.mem_toFinset.mp he)
  have hmod : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · -- Class `4 * r`: selector choice edge `(u, k)` and wrap-around false edge `(u, k)`.
    let u := (c / 4) / 3
    let k := (c / 4) % 3
    let B := cycBase n es.length u k
    refine le_two (6 * u, 6 * u + 2 * k + 1, c) (B, B + 2 * es.length + 1, c) fun e he => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, hc⟩ := he
    simp only [target, List.mem_append] at he
    rcases he with he | he
    · simp only [selEdges, List.mem_flatMap, List.mem_range] at he
      obtain ⟨u', _, he⟩ := he
      simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hc; left; simp only [Prod.mk.injEq]; omega)
    · obtain ⟨u', hu', k', hk', he⟩ := mem_cycEdges_iff.mp he
      simp only [cycEdgesOf, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges he
        · dsimp only at hc; split_ifs at hc <;> omega
        · dsimp only at hc; omega
      · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · dsimp only at hc; omega
        · dsimp only at hc
          right
          have huEq : u' = u := by omega
          have hkEq : k' = k := by omega
          subst huEq hkEq
          exact Prod.ext rfl (Prod.ext rfl hc)
  · -- Class `4 * r + 1`: true edges `T(u_j, k, j)` and `T(v_j, k, j)`.
    let j := (c / 4) / 3
    let k := (c / 4) % 3
    by_cases hj : j < es.length
    · let u1 := es[j].1
      let u2 := es[j].2
      let B1 := cycBase n es.length u1 k
      let B2 := cycBase n es.length u2 k
      refine le_two (B1 + 2 * j, B1 + 2 * j + 1, c) (B2 + 2 * j, B2 + 2 * j + 1, c) fun e he => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨he, hc⟩ := he
      simp only [target, List.mem_append] at he
      rcases he with he | he
      · have := (mem_selEdges_props he).2.2.2.2; omega
      · obtain ⟨u', _, k', hk', he⟩ := mem_cycEdges_iff.mp he
        simp only [cycEdgesOf, List.mem_append] at he
        rcases he with he | he
        · obtain ⟨t, ht, rfl | rfl⟩ := mem_cycStepEdges he
          · dsimp only at hc
            split_ifs at hc with hor
            · have htEq : t = j := by omega
              have hkEq : k' = k := by omega
              subst htEq hkEq
              rcases hor with rfl | rfl
              · left
                simp only [B1, u1, true_or, ↓reduceIte, Prod.mk.injEq]
                exact ⟨trivial, trivial, by omega⟩
              · right
                simp only [B2, u2, or_true, ↓reduceIte, Prod.mk.injEq]
                exact ⟨trivial, trivial, by omega⟩
            · omega
          · dsimp only at hc; omega
        · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> (dsimp only at hc; omega)
    · refine le_two (0, 0, 0) (0, 0, 0) fun e he => ?_
      exfalso
      simp only [List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨he, hc⟩ := he
      simp only [target, List.mem_append] at he
      rcases he with he | he
      · have := (mem_selEdges_props he).2.2.2.2; omega
      · obtain ⟨u', _, k', hk', he⟩ := mem_cycEdges_iff.mp he
        simp only [cycEdgesOf, List.mem_append] at he
        rcases he with he | he
        · obtain ⟨t, ht, rfl | rfl⟩ := mem_cycStepEdges he
          · dsimp only at hc; split_ifs at hc <;> omega
          · dsimp only at hc; omega
        · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> (dsimp only at hc; omega)
  · -- Class `4 * r + 2`: at most one dummy selector edge.
    let u := (c / 4) / 4
    let d := (c / 4) % 4
    let a := if d < 2 then 6 * u + 2 else 6 * u + 4
    let b := if d = 0 then 6 * u + 1 else if d = 3 then 6 * u + 5 else 6 * u + 3
    refine le_two (a, b, c) (a, b, c) fun e he => ?_
    left
    simp only [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, hc⟩ := he
    simp only [target, List.mem_append] at he
    rcases he with he | he
    · simp only [selEdges, List.mem_flatMap, List.mem_range] at he
      obtain ⟨u', _, he⟩ := he
      simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at hc; simp only [a, b, d, u, Prod.mk.injEq]; split_ifs <;> omega)
    · obtain ⟨u', _, k', _, he⟩ := mem_cycEdges_iff.mp he
      have := (mem_cycEdgesOf_props he).2.2.2.2.2.2; omega
  · -- Class `4 * r + 3`: at most one singleton cycle edge, uniquely determined by `r = c / 4`.
    let r := c / 4
    let eT : ℕ × ℕ × ℕ := (r, r + 1, c)
    let eF : ℕ × ℕ × ℕ := (r + 1, r, c)
    refine le_two eT eF fun e he => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he, hc⟩ := he
    simp only [target, List.mem_append] at he
    rcases he with he | he
    · have := (mem_selEdges_props he).2.2.2.2; omega
    · obtain ⟨u', _, k', _, he⟩ := mem_cycEdges_iff.mp he
      simp only [cycEdgesOf, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges he
        · dsimp only at hc
          split_ifs at hc with hif
          · omega
          · left; simp only [eT, r, hif, ↓reduceIte, Prod.mk.injEq]; omega
        · dsimp only at hc; right; simp only [eF, r, Prod.mk.injEq]; omega
      · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · dsimp only at hc; left; simp only [eT, r, Prod.mk.injEq]; omega
        · dsimp only at hc; omega

private theorem target_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 ≤ n) (hm : 1 ≤ es.length) :
    WellFormed (target n es) := by
  refine ⟨⟨target_edgeList_nodup hm, fun e he => ?_,
      by change 0 < 3 * n * (es.length + 2); nlinarith⟩,
    ?_, target_class_le_two hm,
    by change 2 * (3 * n * (es.length + 2)) = 6 * n * (es.length + 2); ring⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, h3, h4⟩ := mem_target_props ht
    refine ⟨h1, h2, by omega, fun hrev => ?_⟩
    obtain ⟨t', ht', hEq⟩ := List.mem_map.mp hrev
    have h3' := (mem_target_props ht').2.2.1
    have : t'.1 = t.2.1 := congrArg Prod.fst hEq
    omega
  · refine ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) fun {a b} h => ?_⟩
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
    · obtain ⟨t, ht, hEq⟩ := List.mem_map.mp h
      obtain ⟨-, -, h3, h4⟩ := mem_target_props ht
      have ha : (a : ℕ) = t.1 := congrArg Prod.fst hEq.symm
      have hb : (b : ℕ) = t.2.1 := congrArg Prod.snd hEq.symm
      simp only [ne_eq, Fin.ext_iff]; omega
    · obtain ⟨t, ht, hEq⟩ := List.mem_map.mp h
      obtain ⟨-, -, h3, h4⟩ := mem_target_props ht
      have hb : (b : ℕ) = t.1 := congrArg Prod.fst hEq.symm
      have ha : (a : ℕ) = t.2.1 := congrArg Prod.snd hEq.symm
      simp only [ne_eq, Fin.ext_iff]; omega

/-! ### Correctness: 3-colorability iff multiple-choice matching feasibility -/

/-- Local matching involution inside a 6-vertex selector gadget for color `k < 3`. -/
private def selMate : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 5 | 0, _ => 4
  | 1, 0 => 3 | 1, 3 => 0 | 1, 2 => 1 | 1, 1 => 2 | 1, 4 => 5 | 1, _ => 4
  | _, 0 => 5 | _, 5 => 0 | _, 2 => 1 | _, 1 => 2 | _, 4 => 3 | _, _ => 4

private theorem selMate_lt : ∀ k : Fin 3, ∀ r : Fin 6, selMate k.val r.val < 6 := by decide

private theorem selMate_invol :
    ∀ k : Fin 3, ∀ r : Fin 6, selMate k.val (selMate k.val r.val) = r.val := by decide

private theorem selMate_zero : ∀ k : Fin 3, selMate k.val 0 = 2 * k.val + 1 := by decide

private theorem selMate_mem : ∀ k : Fin 3, ∀ r : Fin 6,
    (r.val, selMate k.val r.val) ∈ [(0, 1), (0, 3), (0, 5), (2, 1), (2, 3), (4, 3), (4, 5)] ∨
    (selMate k.val r.val, r.val) ∈ [(0, 1), (0, 3), (0, 5), (2, 1), (2, 3), (4, 3), (4, 5)] := by
  decide

/-- Mate of a vertex `v` in the perfect matching induced by a 3-coloring `col`. -/
private def mateNat (n m : ℕ) (col : ℕ → Fin 3) (v : ℕ) : ℕ :=
  if v < 6 * n then
    6 * (v / 6) + selMate (col (v / 6) : ℕ) (v % 6)
  else
    let blk := 2 * m + 2
    let idx := (v - 6 * n) / blk
    let off := (v - 6 * n) % blk
    let B := 6 * n + idx * blk
    let u := idx / 3
    let k := idx % 3
    if (col u : ℕ) = k then
      if off % 2 = 0 then B + off + 1 else B + off - 1
    else
      if off = 0 then B + 2 * m + 1
      else if off = 2 * m + 1 then B
      else if off % 2 = 0 then B + off - 1
      else B + off + 1

private theorem mateNat_lt {n m : ℕ} (col : ℕ → Fin 3) {v : ℕ} (hv : v < 6 * n * (m + 2)) :
    mateNat n m col v < 6 * n * (m + 2) := by
  unfold mateNat
  by_cases h1 : v < 6 * n
  · simp only [h1, ↓reduceIte]
    have hu : v / 6 < n := by omega
    have hr : v % 6 < 6 := Nat.mod_lt _ (by omega)
    have hsm : selMate (col (v / 6) : ℕ) (v % 6) < 6 := selMate_lt (col (v / 6)) ⟨v % 6, hr⟩
    have h6 : 6 * (v / 6) + 6 ≤ 6 * n := by omega
    have hN : 6 * n ≤ 6 * n * (m + 2) := by nlinarith
    omega
  · simp only [h1, ↓reduceIte]
    set blk := 2 * m + 2 with hblkDef
    have hblk : 0 < blk := by omega
    have htot : 6 * n * (m + 2) = 6 * n + 3 * n * blk := by rw [hblkDef]; ring
    have hidx : (v - 6 * n) / blk < 3 * n := by
      have : v - 6 * n < 3 * n * blk := by omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm blk (3 * n)]; exact this)
    have hoff : (v - 6 * n) % blk < blk := Nat.mod_lt _ hblk
    have hB : 6 * n + (v - 6 * n) / blk * blk + blk ≤ 6 * n * (m + 2) := by
      have : ((v - 6 * n) / blk + 1) * blk ≤ 3 * n * blk := Nat.mul_le_mul_right _ hidx
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    split_ifs <;> omega

private theorem mateNat_invol {n m : ℕ} (col : ℕ → Fin 3) {v : ℕ} :
    mateNat n m col (mateNat n m col v) = v := by
  unfold mateNat
  by_cases h1 : v < 6 * n
  · simp only [h1, ↓reduceIte]
    set u := v / 6
    set r := v % 6
    have hv_eq : 6 * u + r = v := Nat.div_add_mod v 6
    have hu : u < n := by omega
    have hr : r < 6 := Nat.mod_lt _ (by omega)
    have hsm : selMate (col u : ℕ) r < 6 := selMate_lt (col u) ⟨r, hr⟩
    have hlt : 6 * u + selMate (col u : ℕ) r < 6 * n := by omega
    have hdiv : (6 * u + selMate (col u : ℕ) r) / 6 = u := by omega
    have hmod : (6 * u + selMate (col u : ℕ) r) % 6 = selMate (col u : ℕ) r := by omega
    simp only [hlt, ↓reduceIte, hdiv, hmod, selMate_invol (col u) ⟨r, hr⟩, hv_eq]
  · simp only [h1, ↓reduceIte]
    set blk := 2 * m + 2 with hblkDef
    set idx := (v - 6 * n) / blk
    set off := (v - 6 * n) % blk
    set B := 6 * n + idx * blk with hBDef
    have hblk : 0 < blk := by omega
    have hoff : off < blk := Nat.mod_lt _ hblk
    have hmulComm : idx * blk = blk * idx := Nat.mul_comm _ _
    have hv_eq : B + off = v := by
      have hdm : blk * idx + off = v - 6 * n := Nat.div_add_mod (v - 6 * n) blk
      omega
    have hdiv (o : ℕ) (ho : o < blk) : (B + o - 6 * n) / blk = idx := by
      have : B + o - 6 * n = o + blk * idx := by omega
      rw [this, Nat.add_mul_div_left _ _ hblk, Nat.div_eq_of_lt ho, Nat.zero_add]
    have hmod (o : ℕ) (ho : o < blk) : (B + o - 6 * n) % blk = o := by
      have : B + o - 6 * n = o + blk * idx := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
    have hge (o : ℕ) : ¬ (B + o < 6 * n) := by omega
    by_cases hc : (col (idx / 3) : ℕ) = idx % 3
    · simp only [hc, ↓reduceIte]
      by_cases hev : off % 2 = 0
      · have ho : off + 1 < blk := by omega
        have h1' : B + off + 1 = B + (off + 1) := by omega
        simp only [hev, ↓reduceIte, h1', hge, hdiv _ ho, hmod _ ho, hc,
          show ¬ (off + 1) % 2 = 0 by omega]
        omega
      · have ho : off - 1 < blk := by omega
        have h1' : B + off - 1 = B + (off - 1) := by omega
        simp only [hev, ↓reduceIte, h1', hge, hdiv _ ho, hmod _ ho, hc,
          show (off - 1) % 2 = 0 by omega]
        omega
    · simp only [hc, ↓reduceIte]
      by_cases h0 : off = 0
      · have ho : 2 * m + 1 < blk := by omega
        have h1' : B + 2 * m + 1 = B + (2 * m + 1) := by omega
        simp only [h0, ↓reduceIte, h1', hge, hdiv _ ho, hmod _ ho, hc,
          show ¬ (2 * m + 1) = 0 by omega]
        omega
      · by_cases hlast : off = 2 * m + 1
        · have ho : 0 < blk := hblk
          have hge0 : ¬ B < 6 * n := by omega
          have hdiv0 : (B - 6 * n) / blk = idx := by simpa only [Nat.add_zero] using hdiv 0 ho
          have hmod0 : (B - 6 * n) % blk = 0 := by simpa only [Nat.add_zero] using hmod 0 ho
          simp only [hlast, ↓reduceIte, show ¬ 2 * m + 1 = 0 by omega, hge0, hdiv0, hmod0, hc]
          omega
        · by_cases hev : off % 2 = 0
          · have ho : off - 1 < blk := by omega
            have h1' : B + off - 1 = B + (off - 1) := by omega
            simp only [h0, hlast, hev, ↓reduceIte, h1', hge, hdiv _ ho, hmod _ ho, hc,
              show ¬ (off - 1) = 0 by omega, show ¬ (off - 1) = 2 * m + 1 by omega,
              show ¬ (off - 1) % 2 = 0 by omega]
            omega
          · have ho : off + 1 < blk := by omega
            have h1' : B + off + 1 = B + (off + 1) := by omega
            simp only [h0, hlast, hev, ↓reduceIte, h1', hge, hdiv _ ho, hmod _ ho, hc,
              show ¬ (off + 1) = 0 by omega, show ¬ (off + 1) = 2 * m + 1 by omega,
              show (off + 1) % 2 = 0 by omega]
            omega

private theorem mateNat_adj {n : ℕ} {es : List (ℕ × ℕ)} (col : ℕ → Fin 3)
    {v : Fin (target n es).1} :
    (Graph (target n es)).Adj v ⟨mateNat n es.length col v, mateNat_lt col v.isLt⟩ := by
  have hv : (v : ℕ) < 6 * n * (es.length + 2) := v.isLt
  have mem_graph {a b c : ℕ} (h : (a, b, c) ∈ (target n es).2.1)
      (hva : (v : ℕ) = a ∧ mateNat n es.length col v = b ∨
             (v : ℕ) = b ∧ mateNat n es.length col v = a) :
      (Graph (target n es)).Adj v ⟨mateNat n es.length col v, mateNat_lt col v.isLt⟩ := by
    have hp := mem_target_props h
    dsimp only at hp
    rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun hEq => by have := congrArg Fin.val hEq; dsimp only at this; omega, ?_⟩
    have hm : (a, b) ∈ edgeList (target n es) := List.mem_map.mpr ⟨(a, b, c), h, rfl⟩
    rcases hva with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; dsimp only; rw [h2, h1]; exact hm
    · right; dsimp only; rw [h2, h1]; exact hm
  by_cases h1 : (v : ℕ) < 6 * n
  · set u := (v : ℕ) / 6
    set r := (v : ℕ) % 6
    have hu : u < n := by omega
    have hr : r < 6 := Nat.mod_lt _ (by omega)
    have hv_eq : 6 * u + r = v := Nat.div_add_mod v 6
    have hm_eq : mateNat n es.length col v = 6 * u + selMate (col u : ℕ) r := by
      simp [mateNat, h1, u, r]
    have hsel : ∀ a b, (a, b) ∈ [(0, 1), (0, 3), (0, 5), (2, 1), (2, 3), (4, 3), (4, 5)] →
        ∃ c, (6 * u + a, 6 * u + b, c) ∈ (target n es).2.1 := by
      intro a b hab
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      have hmem : ∀ e ∈ selEdgesOf u, e ∈ (target n es).2.1 := fun e he =>
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, he⟩)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨4 * (3 * u), hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (3 * u + 1), hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (3 * u + 2), hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (4 * u) + 2, hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (4 * u + 1) + 2, hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (4 * u + 2) + 2, hmem _ (by simp [selEdgesOf])⟩
      · exact ⟨4 * (4 * u + 3) + 2, hmem _ (by simp [selEdgesOf])⟩
    rcases selMate_mem (col u) ⟨r, hr⟩ with hpair | hpair
    · obtain ⟨c, hc⟩ := hsel _ _ hpair
      exact mem_graph hc (Or.inl ⟨hv_eq.symm, hm_eq⟩)
    · obtain ⟨c, hc⟩ := hsel _ _ hpair
      exact mem_graph hc (Or.inr ⟨hv_eq.symm, hm_eq⟩)
  · set m := es.length
    set blk := 2 * m + 2 with hblkDef
    set idx := ((v : ℕ) - 6 * n) / blk
    set off := ((v : ℕ) - 6 * n) % blk
    set u := idx / 3
    set k := idx % 3
    have hblk : 0 < blk := by omega
    have htot : 6 * n * (m + 2) = 6 * n + 3 * n * blk := by rw [hblkDef]; ring
    have hidx : idx < 3 * n := by
      have : (v : ℕ) - 6 * n < 3 * n * blk := by omega
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm blk (3 * n)]; exact this)
    have hu : u < n := by omega
    have hk : k < 3 := by omega
    have hoff : off < blk := Nat.mod_lt _ hblk
    have hBeq : 6 * n + idx * blk = cycBase n m u k := by
      unfold cycBase
      have : 3 * u + k = idx := Nat.div_add_mod idx 3
      rw [this, hblkDef]
    have hmulComm : idx * blk = blk * idx := Nat.mul_comm _ _
    have hv_eq : cycBase n m u k + off = v := by
      rw [← hBeq]
      have hdm : blk * idx + off = (v : ℕ) - 6 * n := Nat.div_add_mod ((v : ℕ) - 6 * n) blk
      omega
    have hcyc : ∀ e ∈ cycEdgesOf n es u k, e ∈ (target n es).2.1 := fun e he =>
      List.mem_append_right _ (mem_cycEdges_iff.mpr ⟨u, hu, k, hk, he⟩)
    have hwrap1 : (cycBase n m u k + 2 * m, cycBase n m u k + 2 * m + 1,
        4 * (cycBase n m u k + 2 * m) + 3) ∈ (target n es).2.1 :=
      hcyc _ (List.mem_append_right _ (List.mem_cons_self))
    have hwrap2 : (cycBase n m u k, cycBase n m u k + 2 * m + 1,
        4 * (3 * u + k)) ∈ (target n es).2.1 :=
      hcyc _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hmate_def : mateNat n m col v =
        if (col u : ℕ) = k then
          if off % 2 = 0 then cycBase n m u k + off + 1 else cycBase n m u k + off - 1
        else
          if off = 0 then cycBase n m u k + 2 * m + 1
          else if off = 2 * m + 1 then cycBase n m u k
          else if off % 2 = 0 then cycBase n m u k + off - 1
          else cycBase n m u k + off + 1 := by
      unfold mateNat
      simp only [h1, ↓reduceIte]
      change (if (col u : ℕ) = k then _ else _) = _
      rw [hBeq]
    by_cases hc : (col u : ℕ) = k
    · by_cases hev : off % 2 = 0
      · have hm_eq : mateNat n es.length col v = cycBase n m u k + off + 1 := by
          change mateNat n m col v = _; simp only [hmate_def, hc, hev, ↓reduceIte]
        by_cases ht : off / 2 < m
        · exact mem_graph (hcyc _ (List.mem_append_left _
              (cycStepEdges_mem_true (a := cycBase n m u k) (j := 0) (t := off / 2) ht)))
            (Or.inl ⟨by omega, by omega⟩)
        · exact mem_graph hwrap1 (Or.inl ⟨by omega, by omega⟩)
      · have hm_eq : mateNat n es.length col v = cycBase n m u k + off - 1 := by
          change mateNat n m col v = _; simp only [hmate_def, hc, hev, ↓reduceIte]
        by_cases ht : off / 2 < m
        · exact mem_graph (hcyc _ (List.mem_append_left _
              (cycStepEdges_mem_true (a := cycBase n m u k) (j := 0) (t := off / 2) ht)))
            (Or.inr ⟨by omega, by omega⟩)
        · exact mem_graph hwrap1 (Or.inr ⟨by omega, by omega⟩)
    · by_cases h0 : off = 0
      · have hm_eq : mateNat n es.length col v = cycBase n m u k + 2 * m + 1 := by
          change mateNat n m col v = _; simp only [hmate_def, hc, h0, ↓reduceIte]
        exact mem_graph hwrap2 (Or.inl ⟨by omega, by omega⟩)
      · by_cases hlast : off = 2 * m + 1
        · have hm_eq : mateNat n es.length col v = cycBase n m u k := by
            change mateNat n m col v = _
            simp only [hmate_def, hc, hlast, show ¬ 2 * m + 1 = 0 by omega, ↓reduceIte]
          exact mem_graph hwrap2 (Or.inr ⟨by omega, by omega⟩)
        · by_cases hev : off % 2 = 0
          · have hm_eq : mateNat n es.length col v = cycBase n m u k + off - 1 := by
              change mateNat n m col v = _; simp only [hmate_def, hc, h0, hlast, hev, ↓reduceIte]
            have ht : off / 2 - 1 < m := by omega
            exact mem_graph (hcyc _ (List.mem_append_left _
                (cycStepEdges_mem_false (a := cycBase n m u k) (j := 0) (t := off / 2 - 1) ht)))
              (Or.inl ⟨by omega, by omega⟩)
          · have hm_eq : mateNat n es.length col v = cycBase n m u k + off + 1 := by
              change mateNat n m col v = _; simp only [hmate_def, hc, h0, hlast, hev, ↓reduceIte]
            have ht : off / 2 < m := by omega
            exact mem_graph (hcyc _ (List.mem_append_left _
                (cycStepEdges_mem_false (a := cycBase n m u k) (j := 0) (t := off / 2) ht)))
              (Or.inr ⟨by omega, by omega⟩)

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)} (hm : 1 ≤ es.length)
    {col : ℕ → Fin 3} (hcol : ColProper col es) :
    MultipleChoiceMatchingFeasible (target n es) := by
  let mate : Fin (target n es).1 → Fin (target n es).1 :=
    fun v => ⟨mateNat n es.length col v, mateNat_lt col v.isLt⟩
  have hinvol : ∀ v, mate (mate v) = v := fun v => Fin.ext (mateNat_invol col)
  let M : (Graph (target n es)).Subgraph := {
    verts := Set.univ
    Adj := fun v w => w = mate v
    adj_sub := fun {v w} h => h ▸ mateNat_adj col
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun {v w} h => by rw [h, hinvol]⟩
  }
  have hMatch : M.IsMatching := fun v _ => ⟨mate v, rfl, fun _ hw => hw⟩
  have h2K : 2 * (target n es).2.2 = (target n es).1 := by
    change 2 * (3 * n * (es.length + 2)) = 6 * n * (es.length + 2); ring
  have hCard : (target n es).2.2 ≤ M.edgeSet.ncard := by
    let f : Fin (target n es).2.2 → Sym2 (Fin (target n es).1) :=
      fun t => s(⟨2 * t, by omega⟩, mate ⟨2 * t, by omega⟩)
    have hsub : Set.range f ⊆ M.edgeSet := by
      rintro _ ⟨t, rfl⟩
      exact rfl
    have hpar : ∀ v : Fin (target n es).1, (v : ℕ) % 2 = 0 → (mate v : ℕ) % 2 = 1 := by
      intro v hv
      have hadj := mateNat_adj (n := n) (es := es) col (v := v)
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
      · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
        have hp := mem_target_props he
        have : (mate v : ℕ) = e.2.1 := (Prod.mk.inj hEq).2.symm
        omega
      · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
        have hp := mem_target_props he
        have : (v : ℕ) = e.2.1 := (Prod.mk.inj hEq).2.symm
        omega
    have hinj : Function.Injective f := by
      intro t₁ t₂ hEq
      have h' := Sym2.eq_iff.mp hEq
      rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
      · have hodd := hpar ⟨2 * t₂, by omega⟩ (by simp)
        have := congrArg Fin.val h1
        dsimp only at this
        omega
    calc (target n es).2.2
        = Nat.card (Fin (target n es).2.2) := (Nat.card_fin _).symm
      _ = (Set.range f).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ M.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨M, hMatch, hCard, ?_⟩
  intro e he e' he' hcls ⟨hu1, hv1, hadj1⟩ ⟨hu2, hv2, hadj2⟩
  have h1 : e.2.1 = mateNat n es.length col e.1 := congrArg Fin.val hadj1
  have h2 : e'.2.1 = mateNat n es.length col e'.1 := congrArg Fin.val hadj2
  have hmod : e.2.2 % 4 = 0 ∨ e.2.2 % 4 = 1 ∨ e.2.2 % 4 = 2 ∨ e.2.2 % 4 = 3 := by omega
  rcases hmod with hc0 | hc1 | hc2 | hc3
  · -- Class `4 * (3 * u + k)`: selector edge holds iff `col u = k`, wrap false iff `col u ≠ k`.
    have check_sel_or_wrap : ∀ {x : ℕ × ℕ × ℕ}, x ∈ (target n es).2.1 → x.2.2 = e.2.2 →
        x.2.1 = mateNat n es.length col x.1 →
        (∃ u k, k < 3 ∧ x = (6 * u, 6 * u + 2 * k + 1, 4 * (3 * u + k)) ∧ (col u : ℕ) = k) ∨
        (∃ u k, k < 3 ∧ x = (cycBase n es.length u k, cycBase n es.length u k + 2 * es.length + 1,
          4 * (3 * u + k)) ∧ (col u : ℕ) ≠ k) := by
      intro x hx hxc hxm
      simp only [target, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [selEdges, List.mem_flatMap, List.mem_range] at hx
        obtain ⟨u, hu, hx⟩ := hx
        simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hlt6 : 6 * u < 6 * n := by omega
        have hmate6 : mateNat n es.length col (6 * u) = 6 * u + 2 * (col u : ℕ) + 1 := by
          simp only [mateNat, hlt6, ↓reduceIte, show (6 * u) / 6 = u by omega,
            show (6 * u) % 6 = 0 by omega, selMate_zero (col u)]
          omega
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only at hxm; rw [hmate6] at hxm; left; exact ⟨u, 0, by omega, rfl, by omega⟩
        · dsimp only at hxm; rw [hmate6] at hxm; left; exact ⟨u, 1, by omega, rfl, by omega⟩
        · dsimp only at hxm; rw [hmate6] at hxm; left; exact ⟨u, 2, by omega, rfl, by omega⟩
        · dsimp only at hxc; omega
        · dsimp only at hxc; omega
        · dsimp only at hxc; omega
        · dsimp only at hxc; omega
      · obtain ⟨u, hu, k, hk, hx⟩ := mem_cycEdges_iff.mp hx
        simp only [cycEdgesOf, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges hx
          · dsimp only at hxc; split_ifs at hxc <;> omega
          · dsimp only at hxc; omega
        · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · dsimp only at hxc; omega
          · dsimp only at hxm
            right
            refine ⟨u, k, hk, rfl, ?_⟩
            intro hcolEq
            set B := cycBase n es.length u k
            have hge : ¬ B < 6 * n := by unfold B cycBase; omega
            have hblk : 0 < 2 * es.length + 2 := by omega
            have hdiv : (B - 6 * n) / (2 * es.length + 2) = 3 * u + k := by
              have : B - 6 * n = (3 * u + k) * (2 * es.length + 2) := by unfold B cycBase; omega
              rw [this, Nat.mul_div_cancel _ hblk]
            have hmod : (B - 6 * n) % (2 * es.length + 2) = 0 := by
              have : B - 6 * n = (3 * u + k) * (2 * es.length + 2) := by unfold B cycBase; omega
              rw [this, Nat.mul_mod_left]
            simp only [mateNat, hge, ↓reduceIte, hdiv, hmod, show (3 * u + k) / 3 = u by omega,
              show (3 * u + k) % 3 = k by omega, hcolEq] at hxm
            unfold B cycBase at hxm
            omega
    rcases check_sel_or_wrap he rfl h1 with ⟨u1, k1, hk1, rfl, hc1'⟩ | ⟨u1, k1, hk1, rfl, hc1'⟩ <;>
    rcases check_sel_or_wrap he' hcls.symm h2 with
      ⟨u2, k2, hk2, he'Eq, hc2'⟩ | ⟨u2, k2, hk2, he'Eq, hc2'⟩
    · rw [he'Eq] at hcls ⊢
      have : u1 = u2 ∧ k1 = k2 := by dsimp only at hcls; omega
      rw [this.1, this.2]
    · rw [he'Eq] at hcls
      have : u1 = u2 ∧ k1 = k2 := by dsimp only at hcls; omega
      exact absurd (this.1 ▸ this.2 ▸ hc1') hc2'
    · rw [he'Eq] at hcls
      have : u1 = u2 ∧ k1 = k2 := by dsimp only at hcls; omega
      exact absurd (this.1 ▸ this.2 ▸ hc2') hc1'
    · rw [he'Eq] at hcls ⊢
      have : u1 = u2 ∧ k1 = k2 := by dsimp only at hcls; omega
      rw [this.1, this.2]
  · -- Class `4 * (3 * j + k) + 1`: true edge holds iff `col u = k`; `ColProper` forbids both.
    have check_edge : ∀ {x : ℕ × ℕ × ℕ}, x ∈ (target n es).2.1 → x.2.2 = e.2.2 →
        x.2.1 = mateNat n es.length col x.1 →
        ∃ (u k t : ℕ) (ht : t < es.length), k < 3 ∧ (u = es[t].1 ∨ u = es[t].2) ∧
          x = (cycBase n es.length u k + 2 * t, cycBase n es.length u k + 2 * t + 1,
            4 * (3 * t + k) + 1) ∧ (col u : ℕ) = k := by
      intro x hx hxc hxm
      simp only [target, List.mem_append] at hx
      rcases hx with hx | hx
      · have := (mem_selEdges_props hx).2.2.2.2; omega
      · obtain ⟨u, hu, k, hk, hx⟩ := mem_cycEdges_iff.mp hx
        simp only [cycEdgesOf, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨t, ht, rfl | rfl⟩ := mem_cycStepEdges hx
          · dsimp only at hxc hxm
            split_ifs at hxc with hor
            · refine ⟨u, k, t, ht, hk, hor, ?_, ?_⟩
              · simp [hor]
              · by_contra hne
                set B := cycBase n es.length u k
                have hge : ¬ B + 2 * t < 6 * n := by unfold B cycBase; omega
                have hblk : 0 < 2 * es.length + 2 := by omega
                have hBsub : B + 2 * t - 6 * n = 2 * t + (2 * es.length + 2) * (3 * u + k) := by
                  have h1 : B = 6 * n + (2 * es.length + 2) * (3 * u + k) := by
                    unfold B cycBase; ring
                  omega
                have hdiv : (B + 2 * t - 6 * n) / (2 * es.length + 2) = 3 * u + k := by
                  rw [hBsub, Nat.add_mul_div_left _ _ hblk, Nat.div_eq_of_lt (by omega),
                    Nat.zero_add]
                have hmod : (B + 2 * t - 6 * n) % (2 * es.length + 2) = 2 * t := by
                  rw [hBsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                simp only [mateNat, hge, ↓reduceIte, hdiv, hmod, show (3 * u + k) / 3 = u by omega,
                  show (3 * u + k) % 3 = k by omega, hne] at hxm
                unfold B cycBase at hxm
                split_ifs at hxm <;> omega
            · omega
          · dsimp only at hxc; omega
        · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> (dsimp only at hxc; omega)
    obtain ⟨u1, k1, t1, ht1, hk1, hor1, rfl, hcu1⟩ := check_edge he rfl h1
    obtain ⟨u2, k2, t2, ht2, hk2, hor2, he'Eq, hcu2⟩ := check_edge he' hcls.symm h2
    rw [he'Eq] at hcls ⊢
    have htEq : t1 = t2 := by dsimp only at hcls; omega
    have hkEq : k1 = k2 := by dsimp only at hcls; omega
    subst htEq hkEq
    have huEq : u1 = u2 := by
      have hne : col es[t1].1 ≠ col es[t1].2 := hcol es[t1] (List.getElem_mem ht1)
      rcases hor1 with rfl | rfl <;> rcases hor2 with rfl | rfl
      · rfl
      · exact absurd (Fin.ext (hcu1.trans hcu2.symm)) hne
      · exact absurd (Fin.ext (hcu2.trans hcu1.symm)) hne
      · rfl
    subst huEq
    rfl
  · -- Class `4 * r + 2`: singleton class.
    have check_dummy : ∀ {x : ℕ × ℕ × ℕ}, x ∈ (target n es).2.1 → x.2.2 = e.2.2 →
        let u := (e.2.2 / 4) / 4
        let d := (e.2.2 / 4) % 4
        x = (if d < 2 then 6 * u + 2 else 6 * u + 4,
             if d = 0 then 6 * u + 1 else if d = 3 then 6 * u + 5 else 6 * u + 3, e.2.2) := by
      intro x hx hxc
      simp only [target, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [selEdges, List.mem_flatMap, List.mem_range] at hx
        obtain ⟨u', _, hx⟩ := hx
        simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only at hxc; simp only [Prod.mk.injEq]; split_ifs <;> omega)
      · obtain ⟨u', _, k', _, hx⟩ := mem_cycEdges_iff.mp hx
        have := (mem_cycEdgesOf_props hx).2.2.2.2.2.2; omega
    exact (check_dummy he rfl).trans (check_dummy he' hcls.symm).symm
  · -- Class `4 * r + 3`: singleton class (`r` even iff true edge, `r` odd iff false edge).
    have check_sing : ∀ {x : ℕ × ℕ × ℕ}, x ∈ (target n es).2.1 → x.2.2 = e.2.2 →
        let r := e.2.2 / 4
        x = if r % 2 = 0 then (r, r + 1, e.2.2) else (r + 1, r, e.2.2) := by
      intro x hx hxc
      simp only [target, List.mem_append] at hx
      rcases hx with hx | hx
      · have := (mem_selEdges_props hx).2.2.2.2; omega
      · obtain ⟨u', _, k', _, hx⟩ := mem_cycEdges_iff.mp hx
        have hev := cycBase_even n es.length u' k'
        simp only [cycEdgesOf, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨t, _, rfl | rfl⟩ := mem_cycStepEdges hx
          · dsimp only at hxc
            split_ifs at hxc with hif
            · omega
            · have hr : (e.2.2 / 4) % 2 = 0 := by omega
              simp only [hr, ↓reduceIte, hif, Prod.mk.injEq]; omega
          · dsimp only at hxc
            have hr : ¬ (e.2.2 / 4) % 2 = 0 := by omega
            simp only [hr, ↓reduceIte, Prod.mk.injEq]; omega
        · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · dsimp only at hxc
            have hr : (e.2.2 / 4) % 2 = 0 := by omega
            simp only [hr, ↓reduceIte, Prod.mk.injEq]; omega
          · dsimp only at hxc; omega
    exact (check_sing he rfl).trans (check_sing he' hcls.symm).symm

/-- Every even vertex is saturated by any matching of size at least `K = |V|/2` in `target n es`. -/
private theorem even_mem_verts_of_matching {n : ℕ} {es : List (ℕ × ℕ)}
    {M : (Graph (target n es)).Subgraph} (hM : M.IsMatching)
    (hcard : (target n es).2.2 ≤ M.edgeSet.ncard)
    (v : Fin (target n es).1) (hv : (v : ℕ) % 2 = 0) : v ∈ M.verts := by
  classical
  have h2K : 2 * (target n es).2.2 = (target n es).1 := by
    change 2 * (3 * n * (es.length + 2)) = 6 * n * (es.length + 2); ring
  let E : Set (Fin (target n es).1) := {w | (w : ℕ) % 2 = 0}
  have hEcard : E.ncard = (target n es).2.2 := by
    let g : Fin (target n es).2.2 → Fin (target n es).1 :=
      fun t => ⟨2 * t, by omega⟩
    have hEq : E = Set.range g := by
      ext w
      simp only [E, Set.mem_ofPred_eq, Set.mem_range, g]
      constructor
      · intro hw
        exact ⟨⟨(w : ℕ) / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, rfl⟩
        simp
    have hinj : Function.Injective g := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only [g] at this; omega)
    rw [hEq, Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hsub : M.edgeSet ⊆ (fun w : Fin (target n es).1 =>
      if hw : w ∈ M.verts then (hM.toEdge ⟨w, hw⟩ : Sym2 (Fin (target n es).1)) else s(w, w)) ''
      (M.verts ∩ E) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : M.Adj a b := he
      have hG : (Graph (target n es)).Adj a b := M.adj_sub hab
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hG
      · obtain ⟨t, ht, hEq⟩ := List.mem_map.mp h
        have ha : (a : ℕ) % 2 = 0 := by
          have := (mem_target_props ht).2.2.1
          have : (a : ℕ) = t.1 := congrArg Prod.fst hEq.symm
          omega
        refine ⟨a, ⟨hab.fst_mem, ha⟩, ?_⟩
        simp [hab.fst_mem, hM.toEdge_eq_of_adj hab]
      · obtain ⟨t, ht, hEq⟩ := List.mem_map.mp h
        have hb : (b : ℕ) % 2 = 0 := by
          have := (mem_target_props ht).2.2.1
          have : (b : ℕ) = t.1 := congrArg Prod.fst hEq.symm
          omega
        refine ⟨b, ⟨hab.snd_mem, hb⟩, ?_⟩
        simp [hab.snd_mem, hM.toEdge_eq_of_adj hab.symm, Sym2.eq_swap]
  have hle : E.ncard ≤ (M.verts ∩ E).ncard := by
    calc E.ncard = (target n es).2.2 := hEcard
      _ ≤ M.edgeSet.ncard := hcard
      _ ≤ ((fun w : Fin (target n es).1 =>
            if hw : w ∈ M.verts then (hM.toEdge ⟨w, hw⟩ : Sym2 (Fin (target n es).1))
            else s(w, w)) '' (M.verts ∩ E)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (M.verts ∩ E).ncard := Set.ncard_image_le (Set.toFinite _)
  have hEq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right hle (Set.toFinite _)
  have : v ∈ M.verts ∩ E := hEq.symm ▸ hv
  exact this.1

/-- Neighbors of a selector vertex `6 * u` in `Graph (target n es)`. -/
private theorem target_adj_sel {n : ℕ} {es : List (ℕ × ℕ)} {u : ℕ} (hu : u < n)
    {a b : Fin (target n es).1} (ha : (a : ℕ) = 6 * u) (hab : (Graph (target n es)).Adj a b) :
    (b : ℕ) = 6 * u + 1 ∨ (b : ℕ) = 6 * u + 3 ∨ (b : ℕ) = 6 * u + 5 := by
  obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
  · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
    have he1 : e.1 = 6 * u := (congrArg Prod.fst hEq).trans ha
    have he2 : e.2.1 = b := congrArg Prod.snd hEq
    simp only [target, List.mem_append] at he
    rcases he with he | he
    · simp only [selEdges, List.mem_flatMap, List.mem_range] at he
      obtain ⟨u', _, he⟩ := he
      simp only [selEdgesOf, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only at he1 he2; omega)
    · obtain ⟨u', _, k', _, he⟩ := mem_cycEdges_iff.mp he
      have := (mem_cycEdgesOf_props he).1
      have : 6 * n ≤ cycBase n es.length u' k' := Nat.le_add_right _ _
      omega
  · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
    have h4 := (mem_target_props he).2.2.2
    have : e.2.1 = 6 * u := (congrArg Prod.snd hEq).trans ha
    omega

/-- Neighbors of an even cycle vertex `B + 2 * t` in `Graph (target n es)`. -/
private theorem target_adj_cyc {n : ℕ} {es : List (ℕ × ℕ)} {u k t : ℕ}
    (hk : k < 3) (ht : t ≤ es.length)
    {a b : Fin (target n es).1} (ha : (a : ℕ) = cycBase n es.length u k + 2 * t)
    (hab : (Graph (target n es)).Adj a b) :
    (b : ℕ) = cycBase n es.length u k + 2 * t + 1 ∨
      (t = 0 ∧ (b : ℕ) = cycBase n es.length u k + 2 * es.length + 1) ∨
      (0 < t ∧ (b : ℕ) = cycBase n es.length u k + 2 * t - 1) := by
  set B := cycBase n es.length u k
  obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
  · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
    have he1 : e.1 = B + 2 * t := (congrArg Prod.fst hEq).trans ha
    have he2 : e.2.1 = b := congrArg Prod.snd hEq
    simp only [target, List.mem_append] at he
    rcases he with he | he
    · have := (mem_selEdges_props he).1
      have : 6 * n ≤ B := Nat.le_add_right _ _
      omega
    · obtain ⟨u', _, k', hk', he⟩ := mem_cycEdges_iff.mp he
      have hp := mem_cycEdgesOf_props he
      have huk : (u', k') = (u, k) := by
        by_contra hne
        exact cycBase_disjoint hk' hk hne ⟨hp.1, hp.2.1⟩ ⟨by omega, by omega⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj huk
      simp only [cycEdgesOf, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨s, hs, rfl | rfl⟩ := mem_cycStepEdges he <;> (dsimp only at he1 he2; omega)
      · simp only [cycWrapEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> (dsimp only at he1 he2; omega)
  · obtain ⟨e, he, hEq⟩ := List.mem_map.mp h
    have h4 := (mem_target_props he).2.2.2
    have hev := cycBase_even n es.length u k
    have : e.2.1 = B + 2 * t := (congrArg Prod.snd hEq).trans ha
    omega

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : MultipleChoiceMatchingFeasible (target n es)) :
    ∃ col : ℕ → Fin 3, ColProper col es := by
  classical
  obtain ⟨M, hM, hcard, hcls⟩ := hf
  have heven : ∀ (x : ℕ) (hx : x < (target n es).1), x % 2 = 0 →
      ∃ w : Fin (target n es).1, M.Adj ⟨x, hx⟩ w := by
    intro x hx hev
    obtain ⟨w, hw, -⟩ := hM (even_mem_verts_of_matching hM hcard ⟨x, hx⟩ hev)
    exact ⟨w, hw⟩
  -- For each `u < n`, read off the color `k` selected by vertex `6 * u`.
  have hsel : ∀ u < n, ∃ k : Fin 3,
      ∃ (ha : 6 * u < (target n es).1) (hb' : 6 * u + 2 * k.val + 1 < (target n es).1),
        M.Adj ⟨6 * u, ha⟩ ⟨6 * u + 2 * k.val + 1, hb'⟩ := by
    intro u hu
    have ha : 6 * u < (target n es).1 := by
      change 6 * u < 6 * n * (es.length + 2); nlinarith
    obtain ⟨w, hw⟩ := heven (6 * u) ha (by omega)
    rcases target_adj_sel hu rfl (M.adj_sub hw) with h0 | h1 | h2
    · have hw' : w = ⟨6 * u + 2 * (0 : Fin 3).val + 1, h0 ▸ w.isLt⟩ := Fin.ext h0
      exact ⟨0, ha, h0 ▸ w.isLt, hw' ▸ hw⟩
    · have hw' : w = ⟨6 * u + 2 * (1 : Fin 3).val + 1, h1 ▸ w.isLt⟩ := Fin.ext h1
      exact ⟨1, ha, h1 ▸ w.isLt, hw' ▸ hw⟩
    · have hw' : w = ⟨6 * u + 2 * (2 : Fin 3).val + 1, h2 ▸ w.isLt⟩ := Fin.ext h2
      exact ⟨2, ha, h2 ▸ w.isLt, hw' ▸ hw⟩
  -- If `u < n` selects color `k`, then every true edge `T(u, k, j)` lies in `M`.
  have htrue : ∀ (u : ℕ) (hu : u < n) (k : Fin 3),
      (∃ (ha : 6 * u < (target n es).1) (hb' : 6 * u + 2 * k.val + 1 < (target n es).1),
        M.Adj ⟨6 * u, ha⟩ ⟨6 * u + 2 * k.val + 1, hb'⟩) →
      ∀ (j : ℕ) (hj : j ≤ es.length),
        ∃ (ha : cycBase n es.length u k.val + 2 * j < (target n es).1)
          (hb' : cycBase n es.length u k.val + 2 * j + 1 < (target n es).1),
          M.Adj ⟨cycBase n es.length u k.val + 2 * j, ha⟩
            ⟨cycBase n es.length u k.val + 2 * j + 1, hb'⟩ := by
    intro u hu k ⟨ha0, hb0, hselM⟩ j hj
    set B := cycBase n es.length u k.val
    have hBbound := cycBase_lt (m := es.length) hu k.isLt
    have hBeven := cycBase_even n es.length u k.val
    have hnowrap : ∀ (hB : B < (target n es).1) (hBl : B + 2 * es.length + 1 < (target n es).1),
        ¬ M.Adj ⟨B, hB⟩ ⟨B + 2 * es.length + 1, hBl⟩ := by
      intro hB hBl hwrap
      have hselMem : (6 * u, 6 * u + 2 * k.val + 1, 4 * (3 * u + k.val)) ∈ (target n es).2.1 := by
        apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, ?_⟩
        fin_cases k <;> simp [selEdgesOf]
      have hwrapMem : (B, B + 2 * es.length + 1, 4 * (3 * u + k.val)) ∈ (target n es).2.1 := by
        apply List.mem_append_right
        refine mem_cycEdges_iff.mpr ⟨u, hu, k.val, k.isLt, ?_⟩
        exact List.mem_append_right _ (by simp [cycWrapEdges, B])
      have hEq := hcls _ hselMem _ hwrapMem rfl ⟨ha0, hb0, hselM⟩ ⟨hB, hBl, hwrap⟩
      have h1 : 6 * u = B := congrArg Prod.fst hEq
      have : 6 * n ≤ B := Nat.le_add_right _ _
      omega
    induction j with
    | zero =>
      have ha : B + 2 * 0 < (target n es).1 := by change B + 0 < 6 * n * (es.length + 2); omega
      obtain ⟨w, hw⟩ := heven (B + 2 * 0) ha (by omega)
      rcases target_adj_cyc k.isLt hj rfl (M.adj_sub hw) with h1 | ⟨-, h2⟩ | ⟨hpos, _⟩
      · have hw' : w = ⟨B + 2 * 0 + 1, h1 ▸ w.isLt⟩ := Fin.ext h1
        exact ⟨ha, h1 ▸ w.isLt, hw' ▸ hw⟩
      · exfalso
        have hw' : w = ⟨B + 2 * es.length + 1, h2 ▸ w.isLt⟩ := Fin.ext h2
        exact hnowrap ha (h2 ▸ w.isLt) (hw' ▸ hw)
      · omega
    | succ j ih =>
      obtain ⟨haPrev, hbPrev, hPrev⟩ := ih (by omega)
      have ha : B + 2 * (j + 1) < (target n es).1 := by
        change B + 2 * (j + 1) < 6 * n * (es.length + 2); omega
      obtain ⟨w, hw⟩ := heven (B + 2 * (j + 1)) ha (by omega)
      rcases target_adj_cyc k.isLt hj rfl (M.adj_sub hw) with h1 | ⟨h0, _⟩ | ⟨_, h2⟩
      · have hw' : w = ⟨B + 2 * (j + 1) + 1, h1 ▸ w.isLt⟩ := Fin.ext h1
        exact ⟨ha, h1 ▸ w.isLt, hw' ▸ hw⟩
      · omega
      · exfalso
        have hEqW : w = ⟨B + 2 * j + 1, hbPrev⟩ := Fin.ext (by dsimp only; omega)
        rw [hEqW] at hw
        have := hM.eq_of_adj_right hPrev hw
        have := congrArg Fin.val this
        dsimp only at this
        omega
  let col : ℕ → Fin 3 := fun u => if hu : u < n then (hsel u hu).choose else 0
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨hu1, hu2, hne⟩ := hb es[j] he
  intro hcolEq
  have hck1 : col es[j].1 = (hsel es[j].1 hu1).choose := dite_eq_left hu1
  have hck2 : col es[j].2 = (hsel es[j].2 hu2).choose := dite_eq_left hu2
  set k := col es[j].1
  have hk2 : col es[j].2 = k := hcolEq.symm
  obtain ⟨ha1, hb1, hM1⟩ :=
    htrue es[j].1 hu1 k (hck1 ▸ (hsel es[j].1 hu1).choose_spec) j (by omega)
  obtain ⟨ha2, hb2, hM2⟩ :=
    htrue es[j].2 hu2 k (hk2 ▸ hck2 ▸ (hsel es[j].2 hu2).choose_spec) j (by omega)
  have hmem1 : (cycBase n es.length es[j].1 k.val + 2 * j,
      cycBase n es.length es[j].1 k.val + 2 * j + 1,
      4 * (3 * j + k.val) + 1) ∈ (target n es).2.1 := by
    apply List.mem_append_right
    refine mem_cycEdges_iff.mpr ⟨es[j].1, hu1, k.val, k.isLt, List.mem_append_left _ ?_⟩
    simpa using cycStepEdges_mem_true (u := es[j].1) (k := k.val)
      (a := cycBase n es.length es[j].1 k.val) (j := 0) hj
  have hmem2 : (cycBase n es.length es[j].2 k.val + 2 * j,
      cycBase n es.length es[j].2 k.val + 2 * j + 1,
      4 * (3 * j + k.val) + 1) ∈ (target n es).2.1 := by
    apply List.mem_append_right
    refine mem_cycEdges_iff.mpr ⟨es[j].2, hu2, k.val, k.isLt, List.mem_append_left _ ?_⟩
    simpa using cycStepEdges_mem_true (u := es[j].2) (k := k.val)
      (a := cycBase n es.length es[j].2 k.val) (j := 0) hj
  have hEq := hcls _ hmem1 _ hmem2 rfl ⟨ha1, hb1, hM1⟩ ⟨ha2, hb2, hM2⟩
  have hB : cycBase n es.length es[j].1 k.val = cycBase n es.length es[j].2 k.val := by
    have := congrArg Prod.fst hEq; dsimp only at this; omega
  unfold cycBase at hB
  have hmul : (3 * es[j].1 + k.val) * (2 * es.length + 2) =
      (3 * es[j].2 + k.val) * (2 * es.length + 2) := by omega
  have hlin := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * es.length + 2) hmul
  exact hne (by omega)

private theorem target_dec_eq {n : ℕ} {es : List (ℕ × ℕ)} (hn : 1 ≤ n) (hm : 1 ≤ es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = multipleChoiceMatchingBipartiteDec (bitEncode (target n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [and_iff_right hr, multipleChoiceMatchingBipartiteDec, bitDecode_bitEncode,
    decide_eq_true_eq, target_wellFormed hn hm, true_and, colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨col, hcol⟩ => feasible_of_colProper hm hcol, colProper_of_feasible hb⟩

/-! ### Polynomial-time combinators and binary bit operations -/

private def nthAfter : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => nthAfter k (afterFrame s)

private def nthFrame (k : ℕ) (s : List Bool) : List Bool :=
  firstFrame (nthAfter k s)

@[simp] private theorem nthAfter_zero (s : List Bool) : nthAfter 0 s = s := rfl

@[simp] private theorem nthAfter_succ_delimit (k : ℕ) (p r : List Bool) :
    nthAfter (k + 1) (delimit p ++ r) = nthAfter k r := by
  simp [nthAfter]

@[simp] private theorem nthFrame_zero_delimit (p r : List Bool) :
    nthFrame 0 (delimit p ++ r) = p := by
  simp [nthFrame]

@[simp] private theorem nthFrame_succ_delimit (k : ℕ) (p r : List Bool) :
    nthFrame (k + 1) (delimit p ++ r) = nthFrame k r := by
  simp [nthFrame]

private theorem polyNthAfter : ∀ k, IsPolyTime (nthAfter k)
  | 0 => isPolyTime_id
  | k + 1 => polyAfterFrame.comp (polyNthAfter k)

private theorem polyNthFrame (k : ℕ) : IsPolyTime (nthFrame k) :=
  (polyNthAfter k).comp polyFirstFrame

/-- Guard a raw-string step so that it never lengthens any input. -/
private def guardedStep (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  if (f s).length ≤ s.length then f s else s

private theorem polyGuardedStep {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (guardedStep f) := by
  have h := polyIte ((polyPair isPolyTime_id hf).comp polyLengthLe) hf isPolyTime_id
  convert h using 1
  funext s
  simp [guardedStep]

private theorem polyIterateGuarded {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => (guardedStep f)^[3 * s.length + 1] s := by
  have h := (polyGuardedStep hf).iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold guardedStep
    split_ifs <;> omega
  simpa only [length_bitEncode_bits] using h

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_inc_false (p : List Bool) : scan incStep incFinish false p = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [scan, incStep, ih]

private theorem scan_inc_true (p : List Bool) : scan incStep incFinish true p = incBits p := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [scan, incStep, incBits, ih, scan_inc_false]

private theorem polyIncBits : IsPolyTime incBits := by
  have h := polyScan incStep incFinish true
  rwa [show scan incStep incFinish true = incBits from funext scan_inc_true] at h

private theorem length_incBits_le (p : List Bool) : (incBits p).length ≤ p.length + 1 := by
  induction p with
  | nil => simp [incBits]
  | cons b p ih =>
    cases b
    · simp [incBits]
    · simp [incBits]; omega

private theorem length_encodeNat_add_le (a : ℕ) :
    ∀ k, (encodeNat (a + k)).length ≤ (encodeNat a).length + k
  | 0 => by simp
  | k + 1 => by
    have ih := length_encodeNat_add_le a k
    have h1 : (encodeNat (a + k + 1)).length ≤ (encodeNat (a + k)).length + 1 := by
      simpa [incBits_encodeNat] using length_incBits_le (encodeNat (a + k))
    have : a + (k + 1) = a + k + 1 := by omega
    rw [this]; omega

private def mul2Bits (p : List Bool) : List Bool :=
  if p.isEmpty then [] else false :: p

private theorem polyMul2Bits : IsPolyTime mul2Bits :=
  polyIte polyIsEmpty (polyConst []) (polyAppend (polyConst [false]) isPolyTime_id)

private theorem mul2Bits_encodeNat (a : ℕ) : mul2Bits (encodeNat a) = encodeNat (2 * a) := by
  cases a with
  | zero => rfl
  | succ a =>
    have hne : (encodeNat (a + 1)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      cases h : encodeNat (a + 1) with
      | nil => exact absurd (Emit3.encodeNat_eq_nil.mp h) (by omega)
      | cons b bs => exact ⟨b, by simp⟩
    simp [mul2Bits, hne, Emit3.encodeNat_bit0 (a + 1) (Nat.succ_pos a)]

private def mul2Plus1Bits (p : List Bool) : List Bool := true :: p

private theorem polyMul2Plus1Bits : IsPolyTime mul2Plus1Bits :=
  polyAppend (polyConst [true]) isPolyTime_id

private def mul4Add (r : Fin 4) (p : List Bool) : List Bool :=
  match r.val with
  | 0 => mul2Bits (mul2Bits p)
  | 1 => mul2Plus1Bits (mul2Bits p)
  | 2 => mul2Bits (mul2Plus1Bits p)
  | _ => mul2Plus1Bits (mul2Plus1Bits p)

private theorem polyMul4Add (r : Fin 4) : IsPolyTime (mul4Add r) := by
  fin_cases r
  · exact polyMul2Bits.comp polyMul2Bits
  · exact polyMul2Bits.comp polyMul2Plus1Bits
  · change IsPolyTime (mul2Bits ∘ mul2Plus1Bits)
    exact polyMul2Plus1Bits.comp polyMul2Bits
  · change IsPolyTime (mul2Plus1Bits ∘ mul2Plus1Bits)
    exact polyMul2Plus1Bits.comp polyMul2Plus1Bits

private theorem mul4Add_encodeNat (r : Fin 4) (a : ℕ) :
    mul4Add r (encodeNat a) = encodeNat (4 * a + r.val) := by
  fin_cases r
  · simp [mul4Add, mul2Bits_encodeNat, ← Nat.mul_assoc]
  · simp [mul4Add, mul2Bits_encodeNat, mul2Plus1Bits, ← Emit3.encodeNat_bit1, ← Nat.mul_assoc]
  · simp [mul4Add, mul2Bits_encodeNat, mul2Plus1Bits, ← Emit3.encodeNat_bit1, Nat.mul_add,
      ← Nat.mul_assoc]
  · simp [mul4Add, mul2Plus1Bits, ← Emit3.encodeNat_bit1, Nat.mul_add, ← Nat.mul_assoc]

private def encEdge (a b c : List Bool) : List Bool :=
  delimit (delimit a ++ (delimit b ++ c))

private theorem polyEncEdge {fa fb fc : List Bool → List Bool}
    (ha : IsPolyTime fa) (hb : IsPolyTime fb) (hc : IsPolyTime fc) :
    IsPolyTime fun s => encEdge (fa s) (fb s) (fc s) :=
  (polyPack ha (polyPack hb hc)).comp polyDelimit

private theorem encEdge_encodeNat (a b c : ℕ) :
    encEdge (encodeNat a) (encodeNat b) (encodeNat c) = delimit (bitEncode (a, b, c)) := rfl

private theorem length_encEdge_encodeNat (a b c : ℕ) :
    (encEdge (encodeNat a) (encodeNat b) (encodeNat c)).length =
      4 * a.size + 4 * b.size + 2 * c.size + 5 := by
  simp only [encEdge, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  omega

/-! ### Dropping `c.length` bits from a budget string -/

private def stepDrop (s : List Bool) : List Bool :=
  let c := firstFrame s
  let p := afterFrame s
  if c.isEmpty then s else delimit c.tail ++ p.tail

private theorem polyStepDrop : IsPolyTime stepDrop :=
  polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private def dropLen (c p : List Bool) : List Bool :=
  let s := delimit c ++ p
  afterFrame ((guardedStep stepDrop)^[3 * s.length + 1] s)

private theorem polyDropLen {fc fp : List Bool → List Bool}
    (hc : IsPolyTime fc) (hp : IsPolyTime fp) :
    IsPolyTime fun x => dropLen (fc x) (fp x) :=
  ((polyPack hc hp).comp (polyIterateGuarded polyStepDrop)).comp polyAfterFrame

private theorem guardedStep_stepDrop_iter :
    ∀ (k : ℕ) (c p : List Bool), c.length ≤ k →
      (guardedStep stepDrop)^[k] (delimit c ++ p) = delimit [] ++ p.drop c.length
  | 0, [], p, _ => by simp
  | k + 1, [], p, _ => by
    rw [Function.iterate_succ_apply]
    have hfix : guardedStep stepDrop (delimit [] ++ p) = delimit [] ++ p := by
      simp [guardedStep, stepDrop]
    rw [hfix]
    exact guardedStep_stepDrop_iter k [] p (Nat.zero_le _)
  | k + 1, b :: c, p, hk => by
    rw [Function.iterate_succ_apply]
    have hraw : stepDrop (delimit (b :: c) ++ p) = delimit c ++ p.tail := by
      simp [stepDrop]
    have hlen : (delimit c ++ p.tail).length ≤ (delimit (b :: c) ++ p).length := by
      simp only [List.length_append, length_delimit, List.length_cons, List.length_tail]
      omega
    have hs : guardedStep stepDrop (delimit (b :: c) ++ p) = delimit c ++ p.tail := by
      rw [guardedStep, hraw]; exact ite_eq_left hlen
    rw [hs, guardedStep_stepDrop_iter k c p.tail (by simp at hk; omega)]
    cases p <;> simp

private theorem dropLen_eq (c p : List Bool) : dropLen c p = p.drop c.length := by
  dsimp only [dropLen]
  rw [guardedStep_stepDrop_iter _ c p (by simp only [List.length_append, length_delimit]; omega),
    afterFrame_delimit]

/-! ### Converting unary numbers and parsing `encodeE n es` -/

private def u2bRaw (s : List Bool) : List Bool :=
  let u := firstFrame s
  let b := afterFrame s
  if u.isEmpty then s else delimit u.tail ++ incBits b

private theorem polyU2bRaw : IsPolyTime u2bRaw :=
  polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyIncBits))

private def unaryToBin (u : List Bool) : List Bool :=
  let s := delimit u ++ []
  afterFrame ((guardedStep u2bRaw)^[3 * s.length + 1] s)

private theorem polyUnaryToBin : IsPolyTime unaryToBin :=
  ((polyPack isPolyTime_id (polyConst [])).comp (polyIterateGuarded polyU2bRaw)).comp polyAfterFrame

private theorem u2b_iter :
    ∀ (k r a : ℕ), r ≤ k →
      (guardedStep u2bRaw)^[k] (delimit (List.replicate r true) ++ encodeNat a) =
        delimit [] ++ encodeNat (a + r)
  | 0, 0, a, _ => by simp
  | k + 1, 0, a, _ => by
    rw [Function.iterate_succ_apply]
    have hfix : guardedStep u2bRaw (delimit [] ++ encodeNat a) = delimit [] ++ encodeNat a := by
      simp [guardedStep, u2bRaw]
    simp only [List.replicate_zero]
    rw [hfix]
    exact u2b_iter k 0 a (Nat.zero_le _)
  | k + 1, r + 1, a, hk => by
    rw [Function.iterate_succ_apply]
    have hraw : u2bRaw (delimit (List.replicate (r + 1) true) ++ encodeNat a) =
        delimit (List.replicate r true) ++ encodeNat (a + 1) := by
      simp only [List.replicate_succ]
      simp [u2bRaw, incBits_encodeNat]
    have hlen : (delimit (List.replicate r true) ++ encodeNat (a + 1)).length ≤
        (delimit (List.replicate (r + 1) true) ++ encodeNat a).length := by
      have hi : (encodeNat (a + 1)).length ≤ (encodeNat a).length + 1 := by
        simpa [incBits_encodeNat] using length_incBits_le (encodeNat a)
      simp only [List.length_append, length_delimit, List.length_replicate]
      omega
    have hs : guardedStep u2bRaw (delimit (List.replicate (r + 1) true) ++ encodeNat a) =
        delimit (List.replicate r true) ++ encodeNat (a + 1) := by
      rw [guardedStep, hraw]; exact ite_eq_left hlen
    rw [hs, u2b_iter k r (a + 1) (by omega), show a + 1 + r = a + (r + 1) by omega]

private theorem unaryToBin_replicate (k : ℕ) :
    unaryToBin (List.replicate k true) = encodeNat k := by
  dsimp only [unaryToBin]
  have h := u2b_iter (3 * (delimit (List.replicate k true) ++ []).length + 1) k 0
    (by simp only [List.length_append, length_delimit, List.length_replicate]; omega)
  simpa [show encodeNat 0 = [] from rfl] using congrArg afterFrame h

/-- Replace each unary block `1^k 0` in `encodeE n es` by `delimit (1^k)`. -/
private def unaryFrames : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem polyUnaryFrames : IsPolyTime unaryFrames :=
  polyScan _ _ _

private theorem unaryFrames_append (x y : List Bool) :
    unaryFrames (x ++ y) = unaryFrames x ++ unaryFrames y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (if b then [true, true] else [false]) ++ unaryFrames (x ++ y) =
      ((if b then [true, true] else [false]) ++ unaryFrames x) ++ unaryFrames y
    rw [ih, List.append_assoc]

private theorem unaryFrames_replicate_false (k : ℕ) :
    unaryFrames (List.replicate k true ++ [false]) = delimit (List.replicate k true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, unaryFrames, scan, ite_true, delimit] at ih ⊢
    simpa [List.append_assoc] using congrArg ([true, true] ++ ·) ih

private def unaryEdgeFrames : List (ℕ × ℕ) → List Bool
  | [] => []
  | (u, v) :: es =>
      delimit (List.replicate u true) ++ (delimit (List.replicate v true) ++ unaryEdgeFrames es)

private theorem unaryFrames_edgeBits :
    ∀ es : List (ℕ × ℕ), unaryFrames (edgeBits es) = unaryEdgeFrames es
  | [] => rfl
  | (u, v) :: es => by
    have he : edgeBits ((u, v) :: es) = (List.replicate u true ++ [false]) ++
        ((List.replicate v true ++ [false]) ++ edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [he, unaryFrames_append (List.replicate u true ++ [false]),
      unaryFrames_append (List.replicate v true ++ [false]), unaryFrames_replicate_false,
      unaryFrames_replicate_false, unaryFrames_edgeBits es]
    rfl

private theorem length_le_edgeBits : ∀ es : List (ℕ × ℕ), es.length ≤ (edgeBits es).length
  | [] => Nat.zero_le _
  | (u, v) :: es => by
    have ih := length_le_edgeBits es
    have he : edgeBits ((u, v) :: es) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits]
    rw [he]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega

private theorem unaryFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    unaryFrames (encodeE n es) = delimit (List.replicate n true) ++ unaryEdgeFrames es := by
  have he : encodeE n es = (List.replicate n true ++ [false]) ++ edgeBits es := by
    simp [encodeE_eq, List.append_assoc]
  rw [he, unaryFrames_append (List.replicate n true ++ [false]), unaryFrames_replicate_false,
    unaryFrames_edgeBits]

/-- Canonical framed list of binary edge pairs `(u, v)`. -/
private def binEdgeFrames : List (ℕ × ℕ) → List Bool
  | [] => []
  | (u, v) :: es =>
      delimit (delimit (encodeNat u) ++ encodeNat v) ++ binEdgeFrames es

private theorem binEdgeFrames_length_le (es : List (ℕ × ℕ)) :
    (binEdgeFrames es).length ≤ 4 * (edgeBits es).length := by
  induction es with
  | nil => simp [binEdgeFrames]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
    have hv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [binEdgeFrames, edgeBits, List.flatMap_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, List.length_cons, List.length_replicate,
      List.length_nil] at ih ⊢
    omega

private def pairEdgesRaw (s : List Bool) : List Bool :=
  let pad := nthFrame 0 s
  let acc := nthFrame 1 s
  let rem := nthAfter 2 s
  if rem.isEmpty then s
  else
    let u1 := firstFrame rem
    let r1 := afterFrame rem
    let v1 := firstFrame r1
    let r2 := afterFrame r1
    let chunk := delimit (delimit (unaryToBin u1) ++ unaryToBin v1)
    delimit (dropLen chunk pad) ++ (delimit (acc ++ chunk) ++ r2)

private theorem polyPairEdgesRaw : IsPolyTime pairEdgesRaw := by
  have hPad := polyNthFrame 0
  have hAcc := polyNthFrame 1
  have hRem := polyNthAfter 2
  have hU := hRem.comp polyFirstFrame
  have hR1 := hRem.comp polyAfterFrame
  have hV := hR1.comp polyFirstFrame
  have hR2 := hR1.comp polyAfterFrame
  have hChunk : IsPolyTime fun s =>
      delimit (delimit (unaryToBin (firstFrame (nthAfter 2 s))) ++
        unaryToBin (firstFrame (afterFrame (nthAfter 2 s)))) :=
    (polyPack (hU.comp polyUnaryToBin) (hV.comp polyUnaryToBin)).comp polyDelimit
  exact polyIte (hRem.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyDropLen hChunk hPad) (polyPack (polyAppend hAcc hChunk) hR2))

private noncomputable def pairEdgesPoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4

private noncomputable def parseEdges (x : List Bool) : List Bool :=
  let init := delimit (List.replicate (pairEdgesPoly.eval x.length) false) ++
    (delimit [] ++ afterFrame (unaryFrames x))
  nthFrame 1 ((guardedStep pairEdgesRaw)^[3 * init.length + 1] init)

private theorem polyParseEdges : IsPolyTime parseEdges := by
  have hInit : IsPolyTime fun x =>
      delimit (List.replicate (pairEdgesPoly.eval x.length) false) ++
        (delimit [] ++ afterFrame (unaryFrames x)) :=
    polyPack (polySize pairEdgesPoly)
      (polyPack (polyConst []) (polyUnaryFrames.comp polyAfterFrame))
  exact (hInit.comp (polyIterateGuarded polyPairEdgesRaw)).comp (polyNthFrame 1)

private theorem pairEdges_iter :
    ∀ (k : ℕ) (es : List (ℕ × ℕ)) (pad acc : List Bool),
      es.length ≤ k → (binEdgeFrames es).length ≤ pad.length →
      ∃ pad', (guardedStep pairEdgesRaw)^[k]
          (delimit pad ++ (delimit acc ++ unaryEdgeFrames es)) =
        delimit pad' ++ (delimit (acc ++ binEdgeFrames es) ++ [])
  | 0, [], pad, acc, _, _ => ⟨pad, by simp [unaryEdgeFrames, binEdgeFrames]⟩
  | k + 1, [], pad, acc, _, _ => by
    rw [Function.iterate_succ_apply]
    have hfix : guardedStep pairEdgesRaw (delimit pad ++ (delimit acc ++ [])) =
        delimit pad ++ (delimit acc ++ []) := by
      rw [guardedStep, pairEdgesRaw]
      simp only [nthAfter_succ_delimit, nthAfter_zero, List.isEmpty_nil, ↓reduceIte, le_refl]
    have ih := pairEdges_iter k [] pad acc (Nat.zero_le _) (Nat.zero_le _)
    simp only [unaryEdgeFrames, binEdgeFrames] at ih ⊢
    rw [hfix]
    exact ih
  | k + 1, (u, v) :: es, pad, acc, hk, hpad => by
    rw [Function.iterate_succ_apply]
    set chunk := delimit (delimit (encodeNat u) ++ encodeNat v) with hchunkDef
    have hchunkLe : chunk.length ≤ pad.length := by
      simp only [binEdgeFrames, List.length_append] at hpad
      rw [hchunkDef]; omega
    have hraw : pairEdgesRaw (delimit pad ++ (delimit acc ++ unaryEdgeFrames ((u, v) :: es))) =
        delimit (pad.drop chunk.length) ++ (delimit (acc ++ chunk) ++ unaryEdgeFrames es) := by
      have hne : (unaryEdgeFrames ((u, v) :: es)).isEmpty = false := by
        simp only [unaryEdgeFrames, List.isEmpty_append, Bool.and_eq_false_iff]
        left; cases u <;> simp [delimit, List.replicate_succ]
      rw [pairEdgesRaw]
      simp only [nthFrame_zero_delimit, nthFrame_succ_delimit, nthAfter_succ_delimit,
        nthAfter_zero, hne, Bool.false_eq_true, ↓reduceIte]
      simp only [unaryEdgeFrames, firstFrame_delimit, afterFrame_delimit, unaryToBin_replicate,
        dropLen_eq, ← hchunkDef]
    have hlen : (delimit (pad.drop chunk.length) ++
        (delimit (acc ++ chunk) ++ unaryEdgeFrames es)).length ≤
        (delimit pad ++ (delimit acc ++ unaryEdgeFrames ((u, v) :: es))).length := by
      simp only [unaryEdgeFrames, List.length_append, length_delimit, List.length_drop]
      omega
    have hs : guardedStep pairEdgesRaw
        (delimit pad ++ (delimit acc ++ unaryEdgeFrames ((u, v) :: es))) =
        delimit (pad.drop chunk.length) ++ (delimit (acc ++ chunk) ++ unaryEdgeFrames es) := by
      rw [guardedStep, hraw]; exact ite_eq_left hlen
    rw [hs]
    obtain ⟨pad', hrest⟩ := pairEdges_iter k es (pad.drop chunk.length) (acc ++ chunk)
      (by simp at hk; omega)
      (by
        simp only [binEdgeFrames, List.length_append, List.length_drop, ← hchunkDef] at hpad ⊢
        omega)
    exact ⟨pad', by simpa [binEdgeFrames, ← hchunkDef, List.append_assoc] using hrest⟩

private theorem parseEdges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    parseEdges (encodeE n es) = binEdgeFrames es := by
  dsimp only [parseEdges]
  rw [unaryFrames_encodeE, afterFrame_delimit]
  have hlen : (edgeBits es).length ≤ (encodeE n es).length := by
    simp [encodeE_eq]; omega
  have hpad : (binEdgeFrames es).length ≤ pairEdgesPoly.eval (encodeE n es).length := by
    have h1 := binEdgeFrames_length_le es
    simp only [pairEdgesPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hk : es.length ≤
      3 * (delimit (List.replicate (pairEdgesPoly.eval (encodeE n es).length) false) ++
        (delimit [] ++ unaryEdgeFrames es)).length + 1 := by
    have h2 := length_le_edgeBits es
    simp only [pairEdgesPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, List.length_append, length_delimit, List.length_replicate]
    omega
  obtain ⟨pad', hiter⟩ := pairEdges_iter
    (3 * (delimit (List.replicate (pairEdgesPoly.eval (encodeE n es).length) false) ++
      (delimit [] ++ unaryEdgeFrames es)).length + 1)
    es (List.replicate (pairEdgesPoly.eval (encodeE n es).length) false) [] hk
    (by simpa only [List.length_replicate] using hpad)
  rw [hiter, nthFrame_succ_delimit, nthFrame_zero_delimit, List.nil_append]

/-! ### Part 1: emitting the selector gadget edges -/

private def selSt (pad out uRem vBin sBin uBin : List Bool) : List Bool :=
  delimit pad ++ (delimit out ++ (delimit uRem ++ (delimit vBin ++ (delimit sBin ++ uBin))))

private def selChunk (v0 s0 u0 : List Bool) : List Bool :=
  let v1 := incBits v0
  let v2 := incBits v1
  let v3 := incBits v2
  let v4 := incBits v3
  let v5 := incBits v4
  let s1 := incBits s0
  let s2 := incBits s1
  encEdge v0 v1 (mul4Add 0 s0) ++
  encEdge v0 v3 (mul4Add 0 s1) ++
  encEdge v0 v5 (mul4Add 0 s2) ++
  encEdge v2 v1 (mul4Add 2 (mul4Add 0 u0)) ++
  encEdge v2 v3 (mul4Add 2 (mul4Add 1 u0)) ++
  encEdge v4 v3 (mul4Add 2 (mul4Add 2 u0)) ++
  encEdge v4 v5 (mul4Add 2 (mul4Add 3 u0))

private theorem polySelChunk {fv fs fu : List Bool → List Bool}
    (hv : IsPolyTime fv) (hs : IsPolyTime fs) (hu : IsPolyTime fu) :
    IsPolyTime fun s => selChunk (fv s) (fs s) (fu s) := by
  have hv1 := hv.comp polyIncBits
  have hv2 := hv1.comp polyIncBits
  have hv3 := hv2.comp polyIncBits
  have hv4 := hv3.comp polyIncBits
  have hv5 := hv4.comp polyIncBits
  have hs1 := hs.comp polyIncBits
  have hs2 := hs1.comp polyIncBits
  exact polyAppend
    (polyAppend
      (polyAppend
        (polyAppend
          (polyAppend
            (polyAppend
              (polyEncEdge hv hv1 (hs.comp (polyMul4Add 0)))
              (polyEncEdge hv hv3 (hs1.comp (polyMul4Add 0))))
            (polyEncEdge hv hv5 (hs2.comp (polyMul4Add 0))))
          (polyEncEdge hv2 hv1 ((hu.comp (polyMul4Add 0)).comp (polyMul4Add 2))))
        (polyEncEdge hv2 hv3 ((hu.comp (polyMul4Add 1)).comp (polyMul4Add 2))))
      (polyEncEdge hv4 hv3 ((hu.comp (polyMul4Add 2)).comp (polyMul4Add 2))))
    (polyEncEdge hv4 hv5 ((hu.comp (polyMul4Add 3)).comp (polyMul4Add 2)))

private theorem selChunk_encodeNat (u : ℕ) :
    selChunk (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u) =
      bitEncode (selEdgesOf u) := by
  simp only [selChunk, incBits_encodeNat, mul4Add_encodeNat, encEdge_encodeNat,
    selEdgesOf, bitEncode_cons, show bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] from rfl,
    List.append_nil, List.append_assoc]
  rfl

private theorem length_selChunk_encodeNat (u : ℕ) :
    (selChunk (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u)).length ≤ 1400 * u + 400 := by
  have heq : selChunk (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u) =
      encEdge (encodeNat (6 * u)) (encodeNat (6 * u + 1)) (encodeNat (4 * (3 * u))) ++
      encEdge (encodeNat (6 * u)) (encodeNat (6 * u + 3)) (encodeNat (4 * (3 * u + 1))) ++
      encEdge (encodeNat (6 * u)) (encodeNat (6 * u + 5)) (encodeNat (4 * (3 * u + 2))) ++
      encEdge (encodeNat (6 * u + 2)) (encodeNat (6 * u + 1)) (encodeNat (4 * (4 * u) + 2)) ++
      encEdge (encodeNat (6 * u + 2)) (encodeNat (6 * u + 3)) (encodeNat (4 * (4 * u + 1) + 2)) ++
      encEdge (encodeNat (6 * u + 4)) (encodeNat (6 * u + 3)) (encodeNat (4 * (4 * u + 2) + 2)) ++
      encEdge (encodeNat (6 * u + 4)) (encodeNat (6 * u + 5))
        (encodeNat (4 * (4 * u + 3) + 2)) := by
    simp only [selChunk, incBits_encodeNat, mul4Add_encodeNat]
    rfl
  rw [heq]
  simp only [List.length_append, length_encEdge_encodeNat]
  have h1 : (6 * u).size ≤ 6 * u := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : (6 * u + 1).size ≤ 6 * u + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h3 : (6 * u + 2).size ≤ 6 * u + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h4 : (6 * u + 3).size ≤ 6 * u + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h5 : (6 * u + 4).size ≤ 6 * u + 4 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h6 : (6 * u + 5).size ≤ 6 * u + 5 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h7 : (4 * (3 * u)).size ≤ 4 * (3 * u) := Nat.size_le.mpr Nat.lt_two_pow_self
  have h8 : (4 * (3 * u + 1)).size ≤ 4 * (3 * u + 1) := Nat.size_le.mpr Nat.lt_two_pow_self
  have h9 : (4 * (3 * u + 2)).size ≤ 4 * (3 * u + 2) := Nat.size_le.mpr Nat.lt_two_pow_self
  have h10 : (4 * (4 * u) + 2).size ≤ 4 * (4 * u) + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h11 : (4 * (4 * u + 1) + 2).size ≤ 4 * (4 * u + 1) + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h12 : (4 * (4 * u + 2) + 2).size ≤ 4 * (4 * u + 2) + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h13 : (4 * (4 * u + 3) + 2).size ≤ 4 * (4 * u + 3) + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private def selRaw (s : List Bool) : List Bool :=
  let pad := nthFrame 0 s
  let out := nthFrame 1 s
  let uRem := nthFrame 2 s
  let vBin := nthFrame 3 s
  let sBin := nthFrame 4 s
  let uBin := nthAfter 5 s
  if uRem.isEmpty then s
  else
    let chunk := selChunk vBin sBin uBin
    let vNext := incBits (incBits (incBits (incBits (incBits (incBits vBin)))))
    let sNext := incBits (incBits (incBits sBin))
    selSt (dropLen (chunk ++ List.replicate 10 false) pad) (out ++ chunk)
      uRem.tail vNext sNext (incBits uBin)

private theorem polySelRaw : IsPolyTime selRaw := by
  have hPad := polyNthFrame 0
  have hOut := polyNthFrame 1
  have hRem := polyNthFrame 2
  have hV := polyNthFrame 3
  have hS := polyNthFrame 4
  have hU := polyNthAfter 5
  have hChunk := polySelChunk hV hS hU
  have hV6 := (((((hV.comp polyIncBits).comp polyIncBits).comp polyIncBits).comp
    polyIncBits).comp polyIncBits).comp polyIncBits
  have hS3 := ((hS.comp polyIncBits).comp polyIncBits).comp polyIncBits
  exact polyIte (hRem.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyDropLen (polyAppend hChunk (polyConst (List.replicate 10 false))) hPad)
      (polyPack (polyAppend hOut hChunk)
        (polyPack (hRem.comp polyTail)
          (polyPack hV6 (polyPack hS3 (hU.comp polyIncBits))))))

private noncomputable def selPoly : Polynomial ℕ :=
  Polynomial.C 2000 * (Polynomial.X + 1) ^ 2

private noncomputable def runSel (x : List Bool) : List Bool :=
  let init := selSt (List.replicate (selPoly.eval x.length) false) []
    (firstFrame (unaryFrames x)) [] [] []
  (guardedStep selRaw)^[3 * init.length + 1] init

private theorem polyRunSel : IsPolyTime runSel := by
  have hInit : IsPolyTime fun x =>
      selSt (List.replicate (selPoly.eval x.length) false) []
        (firstFrame (unaryFrames x)) [] [] [] :=
    polyPack (polySize selPoly)
      (polyPack (polyConst [])
        (polyPack (polyUnaryFrames.comp polyFirstFrame)
          (polyPack (polyConst []) (polyPack (polyConst []) (polyConst [])))))
  exact hInit.comp (polyIterateGuarded polySelRaw)

private theorem sel_iter :
    ∀ (k r u : ℕ) (pad out : List Bool),
      r ≤ k → r * (1400 * (u + r) + 410) ≤ pad.length →
      ∃ pad', (guardedStep selRaw)^[k]
          (selSt pad out (List.replicate r true)
            (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u)) =
        selSt pad' (out ++ bitEncode ((List.range' u r).flatMap selEdgesOf)) []
          (encodeNat (6 * (u + r))) (encodeNat (3 * (u + r))) (encodeNat (u + r))
  | 0, 0, u, pad, out, _, _ => ⟨pad, by
      have hnil : bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] := rfl
      simp [selSt, hnil]⟩
  | k + 1, 0, u, pad, out, _, _ => by
    rw [Function.iterate_succ_apply]
    have hfix : guardedStep selRaw (selSt pad out [] (encodeNat (6 * u)) (encodeNat (3 * u))
        (encodeNat u)) =
        selSt pad out [] (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u) := by
      rw [guardedStep, selRaw]
      simp only [selSt, nthFrame_succ_delimit, nthFrame_zero_delimit, List.isEmpty_nil,
        ↓reduceIte, le_refl]
    have ih := sel_iter k 0 u pad out (Nat.zero_le _) (by simp)
    simp only [List.replicate_zero] at ih ⊢
    rw [hfix]
    exact ih
  | k + 1, r + 1, u, pad, out, hk, hpad => by
    rw [Function.iterate_succ_apply]
    set chunk := selChunk (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u) with hchunkDef
    have hcl : chunk.length ≤ 1400 * u + 400 := length_selChunk_encodeNat u
    have hdropLe : chunk.length + 10 ≤ pad.length := by
      have : 1 * (1400 * (u + (r + 1)) + 410) ≤ (r + 1) * (1400 * (u + (r + 1)) + 410) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos r)
      omega
    have hraw : selRaw (selSt pad out (List.replicate (r + 1) true)
        (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u)) =
        selSt (pad.drop (chunk.length + 10)) (out ++ chunk) (List.replicate r true)
          (encodeNat (6 * (u + 1))) (encodeNat (3 * (u + 1))) (encodeNat (u + 1)) := by
      rw [List.replicate_succ]
      simp only [selRaw, selSt, nthFrame_zero_delimit, nthFrame_succ_delimit,
        nthAfter_succ_delimit, nthAfter_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, dropLen_eq, incBits_encodeNat, List.length_append, List.length_replicate,
        ← hchunkDef, show 6 * u + 1 + 1 + 1 + 1 + 1 + 1 = 6 * (u + 1) by omega,
        show 3 * u + 1 + 1 + 1 = 3 * (u + 1) by omega]
    have hlen : (selSt (pad.drop (chunk.length + 10)) (out ++ chunk) (List.replicate r true)
        (encodeNat (6 * (u + 1))) (encodeNat (3 * (u + 1))) (encodeNat (u + 1))).length ≤
        (selSt pad out (List.replicate (r + 1) true)
          (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u)).length := by
      have hv : (encodeNat (6 * (u + 1))).length ≤ (encodeNat (6 * u)).length + 6 :=
        length_encodeNat_add_le (6 * u) 6
      have hs : (encodeNat (3 * (u + 1))).length ≤ (encodeNat (3 * u)).length + 3 :=
        length_encodeNat_add_le (3 * u) 3
      have hu : (encodeNat (u + 1)).length ≤ (encodeNat u).length + 1 :=
        length_encodeNat_add_le u 1
      simp only [selSt, List.length_append, length_delimit, List.length_drop,
        List.length_replicate]
      omega
    have hstep : guardedStep selRaw (selSt pad out (List.replicate (r + 1) true)
        (encodeNat (6 * u)) (encodeNat (3 * u)) (encodeNat u)) =
        selSt (pad.drop (chunk.length + 10)) (out ++ chunk) (List.replicate r true)
          (encodeNat (6 * (u + 1))) (encodeNat (3 * (u + 1))) (encodeNat (u + 1)) := by
      rw [guardedStep, hraw]; exact ite_eq_left hlen
    rw [hstep]
    have hpad' : r * (1400 * (u + 1 + r) + 410) ≤ (pad.drop (chunk.length + 10)).length := by
      rw [List.length_drop]
      have h2 : u + (r + 1) = u + 1 + r :=
        (Nat.add_assoc u r 1).symm.trans (Nat.add_right_comm u r 1)
      rw [h2, Nat.add_mul, Nat.one_mul] at hpad
      have huLe : u ≤ u + 1 + r := Nat.le_trans (Nat.le_succ u) (Nat.le_add_right _ r)
      have hcl' : chunk.length + 10 ≤ 1400 * (u + 1 + r) + 410 :=
        Nat.add_le_add_right
          (hcl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 1400 huLe) 400)) 10
      exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hcl' _).trans hpad)
    obtain ⟨pad', hrest⟩ := sel_iter k r (u + 1) (pad.drop (chunk.length + 10)) (out ++ chunk)
      (by omega) hpad'
    refine ⟨pad', ?_⟩
    rw [hrest]
    simp only [List.range'_succ, List.flatMap_cons, hchunkDef, selChunk_encodeNat,
      bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc,
      show u + 1 + r = u + (r + 1) by omega]

private theorem runSel_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    nthFrame 1 (runSel (encodeE n es)) = bitEncode (selEdges n) ∧
      nthFrame 3 (runSel (encodeE n es)) = encodeNat (6 * n) := by
  dsimp only [runSel]
  rw [unaryFrames_encodeE, firstFrame_delimit]
  have hn : n ≤ (encodeE n es).length := by simp [encodeE_eq]
  have hpad : n * (1400 * (0 + n) + 410) ≤
      (List.replicate (selPoly.eval (encodeE n es).length) false).length := by
    simp only [List.length_replicate, selPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  have hk : n ≤ 3 * (selSt (List.replicate (selPoly.eval (encodeE n es).length) false) []
      (List.replicate n true) [] [] []).length + 1 := by
    simp only [selSt, List.length_append, length_delimit, List.length_replicate]
    omega
  obtain ⟨pad', hiter⟩ := sel_iter _ n 0 _ [] hk hpad
  have h0 : encodeNat 0 = [] := rfl
  simp only [h0, Nat.mul_zero, Nat.zero_add, List.nil_append, ← List.range_eq_range'] at hiter
  rw [hiter]
  simp [selSt, selEdges]

/-! ### Part 2: flat loop emitting all `3 * n` cycles -/

private def kCode : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | _ => [true, true]

private def cycSt (pad out ctx uBin kc sBin vBase vCur j3Bin esRem : List Bool) : List Bool :=
  delimit pad ++ (delimit out ++ (delimit ctx ++ (delimit uBin ++ (delimit kc ++
    (delimit sBin ++ (delimit vBase ++ (delimit vCur ++ (delimit j3Bin ++ esRem))))))))

private def cycRaw (s : List Bool) : List Bool :=
  let pad := nthFrame 0 s
  let out := nthFrame 1 s
  let ctx := nthFrame 2 s
  let nBin := firstFrame ctx
  let esAll := afterFrame ctx
  let uBin := nthFrame 3 s
  let kc := nthFrame 4 s
  let sBin := nthFrame 5 s
  let vBase := nthFrame 6 s
  let vCur := nthFrame 7 s
  let j3Bin := nthFrame 8 s
  let esRem := nthAfter 9 s
  if decide (decodeNat uBin = decodeNat nBin) then s
  else if !esRem.isEmpty then
    let e := firstFrame esRem
    let uJ := firstFrame e
    let vJ := afterFrame e
    let a := vCur
    let b := incBits a
    let aNext := incBits b
    let jk := if kc.isEmpty then j3Bin
      else if kc.tail.isEmpty then incBits j3Bin
      else incBits (incBits j3Bin)
    let isEnd := decide (decodeNat uBin = decodeNat uJ) || decide (decodeNat uBin = decodeNat vJ)
    let cT := if isEnd then mul4Add 1 jk else mul4Add 3 a
    let chunk := encEdge a b cT ++ encEdge aNext b (mul4Add 3 b)
    let j3Next := incBits (incBits (incBits j3Bin))
    cycSt (dropLen (chunk ++ List.replicate 5 false) pad) (out ++ chunk)
      ctx uBin kc sBin vBase aNext j3Next (afterFrame esRem)
  else
    let a := vCur
    let b := incBits a
    let vNext := incBits b
    let chunk := encEdge a b (mul4Add 3 a) ++ encEdge vBase b (mul4Add 0 sBin)
    let uNext := if kc.isEmpty then uBin else if kc.tail.isEmpty then uBin else incBits uBin
    let kcNext := if kc.isEmpty then [true] else if kc.tail.isEmpty then [true, true] else []
    let dropStr := chunk ++ esAll ++ vNext ++ List.replicate 5 false
    cycSt (dropLen dropStr pad) (out ++ chunk)
      ctx uNext kcNext (incBits sBin) vNext vNext [] esAll

private theorem polyCycRaw : IsPolyTime cycRaw := by
  have hPad := polyNthFrame 0
  have hOut := polyNthFrame 1
  have hCtx := polyNthFrame 2
  have hN := hCtx.comp polyFirstFrame
  have hEsAll := hCtx.comp polyAfterFrame
  have hU := polyNthFrame 3
  have hK := polyNthFrame 4
  have hS := polyNthFrame 5
  have hVB := polyNthFrame 6
  have hVC := polyNthFrame 7
  have hJ3 := polyNthFrame 8
  have hRem := polyNthAfter 9
  have hDone := polyNatEq hU hN
  have hNonEmpty := polyNotB (hRem.comp polyIsEmpty)
  -- Non-wrap branch
  have hE := hRem.comp polyFirstFrame
  have hUJ := hE.comp polyFirstFrame
  have hVJ := hE.comp polyAfterFrame
  have hB := hVC.comp polyIncBits
  have hANext := hB.comp polyIncBits
  have hK0 := hK.comp polyIsEmpty
  have hK1 := (hK.comp polyTail).comp polyIsEmpty
  have hJK := polyIte hK0 hJ3
    (polyIte hK1 (hJ3.comp polyIncBits) ((hJ3.comp polyIncBits).comp polyIncBits))
  have hIsEnd := IsPolyTime.combine Bool.or (polyNatEq hU hUJ) (polyNatEq hU hVJ)
  have hCT := polyIte hIsEnd (hJK.comp (polyMul4Add 1)) (hVC.comp (polyMul4Add 3))
  have hChunk1 := polyAppend (polyEncEdge hVC hB hCT)
    (polyEncEdge hANext hB (hB.comp (polyMul4Add 3)))
  have hJ3Next := ((hJ3.comp polyIncBits).comp polyIncBits).comp polyIncBits
  have hBranch1 :=
    polyPack (polyDropLen (polyAppend hChunk1 (polyConst (List.replicate 5 false))) hPad)
      (polyPack (polyAppend hOut hChunk1)
        (polyPack hCtx (polyPack hU (polyPack hK (polyPack hS (polyPack hVB
          (polyPack hANext (polyPack hJ3Next (hRem.comp polyAfterFrame)))))))))
  -- Wrap branch
  have hChunk2 := polyAppend (polyEncEdge hVC hB (hVC.comp (polyMul4Add 3)))
    (polyEncEdge hVB hB (hS.comp (polyMul4Add 0)))
  have hUNext := polyIte hK0 hU (polyIte hK1 hU (hU.comp polyIncBits))
  have hKNext := polyIte hK0 (polyConst [true])
    (polyIte hK1 (polyConst [true, true]) (polyConst []))
  have hDrop2 := polyAppend (polyAppend (polyAppend hChunk2 hEsAll) hANext)
    (polyConst (List.replicate 5 false))
  have hBranch2 :=
    polyPack (polyDropLen hDrop2 hPad)
      (polyPack (polyAppend hOut hChunk2)
        (polyPack hCtx (polyPack hUNext (polyPack hKNext (polyPack (hS.comp polyIncBits)
          (polyPack hANext (polyPack hANext (polyPack (polyConst []) hEsAll))))))))
  exact polyIte hDone isPolyTime_id (polyIte hNonEmpty hBranch1 hBranch2)

private noncomputable def cycPoly : Polynomial ℕ :=
  Polynomial.C 6000 * (Polynomial.X + 2) ^ 4

private noncomputable def runCyc (x : List Bool) : List Bool :=
  let nBin := unaryToBin (firstFrame (unaryFrames x))
  let esAll := parseEdges x
  let sixN := nthFrame 3 (runSel x)
  let init := cycSt (List.replicate (cycPoly.eval x.length) false) []
    (delimit nBin ++ esAll) [] [] [] sixN sixN [] esAll
  (guardedStep cycRaw)^[3 * init.length + 1] init

private theorem polyRunCyc : IsPolyTime runCyc := by
  have hN := (polyUnaryFrames.comp polyFirstFrame).comp polyUnaryToBin
  have hEs := polyParseEdges
  have hSixN := polyRunSel.comp (polyNthFrame 3)
  have hInit :=
    polyPack (polySize cycPoly)
      (polyPack (polyConst [])
        (polyPack (polyPack hN hEs)
          (polyPack (polyConst [])
            (polyPack (polyConst [])
              (polyPack (polyConst [])
                (polyPack hSixN (polyPack hSixN (polyPack (polyConst []) hEs))))))))
  exact hInit.comp (polyIterateGuarded polyCycRaw)

private theorem cyc_step_budget {n m : ℕ} {a j k : ℕ} (ha : a + 2 ≤ 6 * n * (m + 2))
    (hj : j < m) (hk : k < 3) (u uj vj : ℕ) :
    let cT := if u = uj ∨ u = vj then 4 * (3 * j + k) + 1 else 4 * a + 3
    (encEdge (encodeNat a) (encodeNat (a + 1)) (encodeNat cT) ++
      encEdge (encodeNat (a + 2)) (encodeNat (a + 1)) (encodeNat (4 * (a + 1) + 3))).length + 5 ≤
      500 * (n + m + 2) ^ 2 := by
  intro cT
  have hN : 6 * n * (m + 2) ≤ 6 * (n + m + 2) ^ 2 := by nlinarith
  have hcT : cT ≤ 24 * (n + m + 2) ^ 2 + 12 := by
    dsimp only [cT]
    split_ifs <;> nlinarith
  simp only [List.length_append, length_encEdge_encodeNat]
  have h1 : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : (a + 1).size ≤ a + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h3 : (a + 2).size ≤ a + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h4 : cT.size ≤ cT := Nat.size_le.mpr Nat.lt_two_pow_self
  have h5 : (4 * (a + 1) + 3).size ≤ 4 * (a + 1) + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith

private theorem cyc_wrap_budget {n m : ℕ} {es : List (ℕ × ℕ)} (hm : es.length = m)
    (heLen : (binEdgeFrames es).length ≤ 4 * (n + m + 2) ^ 2)
    {u k : ℕ} (hu : u < n) (hk : k < 3) :
    let B := cycBase n m u k
    let a := B + 2 * m
    let b := a + 1
    let vNext := a + 2
    (encEdge (encodeNat a) (encodeNat b) (encodeNat (4 * a + 3)) ++
      encEdge (encodeNat B) (encodeNat b) (encodeNat (4 * (3 * u + k)))).length +
      (binEdgeFrames es).length + (encodeNat vNext).length + 5 ≤
      500 * (n + m + 2) ^ 2 := by
  intro B a b vNext
  set Q := (n + m + 2) ^ 2
  have hB : B + (2 * m + 2) ≤ 6 * n * (m + 2) := cycBase_lt (m := m) hu hk
  have hN : 6 * n * (m + 2) ≤ 6 * Q := by dsimp only [Q]; nlinarith
  have h3uk : 3 * u + k ≤ 3 * Q := by dsimp only [Q]; nlinarith
  have hQ : 4 ≤ Q := by dsimp only [Q]; nlinarith
  simp only [List.length_append, length_encEdge_encodeNat, BinaryNatEncoding.length_encodeNat]
  have h1 : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have h3 : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self
  have h4 : (4 * a + 3).size ≤ 4 * a + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
  have h5 : (4 * (3 * u + k)).size ≤ 4 * (3 * u + k) := Nat.size_le.mpr Nat.lt_two_pow_self
  have h6 : vNext.size ≤ vNext := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

/-- One full cycle pass (the `esRem` steps followed by the wrap step). -/
private theorem cyc_steps_iter {n : ℕ} {es : List (ℕ × ℕ)} {u k : ℕ}
    (hu : u < n) (hk : k < 3) :
    ∀ (steps : ℕ) (rem : List (ℕ × ℕ)) (j : ℕ) (pad out : List Bool),
      j + rem.length = es.length → rem.length ≤ steps →
      rem.length * (500 * (n + es.length + 2) ^ 2) ≤ pad.length →
      ∃ pad', (guardedStep cycRaw)^[steps]
          (cycSt pad out (delimit (encodeNat n) ++ binEdgeFrames es)
            (encodeNat u) (kCode k) (encodeNat (3 * u + k))
            (encodeNat (cycBase n es.length u k))
            (encodeNat (cycBase n es.length u k + 2 * j))
            (encodeNat (3 * j)) (binEdgeFrames rem)) =
        (guardedStep cycRaw)^[steps - rem.length]
          (cycSt pad' (out ++ bitEncode (cycStepEdges u k (cycBase n es.length u k + 2 * j) j rem))
            (delimit (encodeNat n) ++ binEdgeFrames es)
            (encodeNat u) (kCode k) (encodeNat (3 * u + k))
            (encodeNat (cycBase n es.length u k))
            (encodeNat (cycBase n es.length u k + 2 * es.length))
            (encodeNat (3 * es.length)) []) ∧
        pad.length - rem.length * (500 * (n + es.length + 2) ^ 2) ≤ pad'.length
  | steps, [], j, pad, out, hj, _, _ => by
    have hjEq : j = es.length := by simpa only [List.length_nil, Nat.add_zero] using hj
    subst hjEq
    have hnil : bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] := rfl
    exact ⟨pad, by simp [cycStepEdges, binEdgeFrames, hnil], by simp⟩
  | 0, _ :: _, _, _, _, _, hst, _ => by simp at hst
  | steps + 1, (uj, vj) :: rem, j, pad, out, hj, hst, hpad => by
    set B := cycBase n es.length u k
    set a := B + 2 * j
    set ctx := delimit (encodeNat n) ++ binEdgeFrames es
    set cT := if u = uj ∨ u = vj then 4 * (3 * j + k) + 1 else 4 * a + 3
    set chunk := encEdge (encodeNat a) (encodeNat (a + 1)) (encodeNat cT) ++
      encEdge (encodeNat (a + 2)) (encodeNat (a + 1)) (encodeNat (4 * (a + 1) + 3))
    have hB := cycBase_lt (m := es.length) hu hk
    have hbud : chunk.length + 5 ≤ 500 * (n + es.length + 2) ^ 2 :=
      cyc_step_budget (n := n) (m := es.length)
        (by simp at hj; omega) (by simp at hj; omega) hk u uj vj
    have hdropLe : chunk.length + 5 ≤ pad.length := by
      have : 1 * (500 * (n + es.length + 2) ^ 2) ≤
          ((uj, vj) :: rem).length * (500 * (n + es.length + 2) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos _)
      omega
    have hjk : (if (kCode k).isEmpty then encodeNat (3 * j)
        else if (kCode k).tail.isEmpty then incBits (encodeNat (3 * j))
        else incBits (incBits (encodeNat (3 * j)))) = encodeNat (3 * j + k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        simp [kCode, incBits_encodeNat]
    have hEnd : (decide (decodeNat (encodeNat u) = decodeNat (encodeNat uj)) ||
        decide (decodeNat (encodeNat u) = decodeNat (encodeNat vj))) =
        decide (u = uj ∨ u = vj) := by
      simp only [decode_encodeNat]
      by_cases h1 : u = uj <;> by_cases h2 : u = vj <;> simp [h1, h2]
    have hne : (binEdgeFrames ((uj, vj) :: rem)).isEmpty = false := by
      simp only [binEdgeFrames, List.isEmpty_append, Bool.and_eq_false_iff]
      left
      cases delimit (encodeNat uj) ++ encodeNat vj <;> simp [delimit]
    have hraw : cycRaw (cycSt pad out ctx (encodeNat u) (kCode k) (encodeNat (3 * u + k))
        (encodeNat B) (encodeNat a) (encodeNat (3 * j)) (binEdgeFrames ((uj, vj) :: rem))) =
        cycSt (pad.drop (chunk.length + 5)) (out ++ chunk) ctx
          (encodeNat u) (kCode k) (encodeNat (3 * u + k))
          (encodeNat B) (encodeNat (a + 2)) (encodeNat (3 * (j + 1))) (binEdgeFrames rem) := by
      have huNe : decodeNat (encodeNat u) ≠ decodeNat (encodeNat n) := by
        simp [decode_encodeNat]; omega
      simp only [cycRaw, cycSt, ctx, nthFrame_zero_delimit, nthFrame_succ_delimit,
        nthAfter_succ_delimit, nthAfter_zero, firstFrame_delimit,
        huNe, decide_false, Bool.false_eq_true, ↓reduceIte, hne, Bool.not_false]
      simp only [binEdgeFrames, firstFrame_delimit, afterFrame_delimit]
      rw [hjk, hEnd]
      simp only [incBits_encodeNat, mul4Add_encodeNat, dropLen_eq, List.length_append,
        List.length_replicate, show a + 1 + 1 = a + 2 by omega,
        show 3 * j + 1 + 1 + 1 = 3 * (j + 1) by omega]
      by_cases hor : u = uj ∨ u = vj <;> simp [hor, cT, chunk]
    have hlen : (cycSt (pad.drop (chunk.length + 5)) (out ++ chunk) ctx
        (encodeNat u) (kCode k) (encodeNat (3 * u + k))
        (encodeNat B) (encodeNat (a + 2)) (encodeNat (3 * (j + 1))) (binEdgeFrames rem)).length ≤
        (cycSt pad out ctx (encodeNat u) (kCode k) (encodeNat (3 * u + k))
          (encodeNat B) (encodeNat a) (encodeNat (3 * j))
          (binEdgeFrames ((uj, vj) :: rem))).length := by
      have ha2 : (encodeNat (a + 2)).length ≤ (encodeNat a).length + 2 :=
        length_encodeNat_add_le a 2
      have hj3 : (encodeNat (3 * (j + 1))).length ≤ (encodeNat (3 * j)).length + 3 :=
        length_encodeNat_add_le (3 * j) 3
      simp only [cycSt, binEdgeFrames, List.length_append, length_delimit, List.length_drop]
      omega
    have hstep : guardedStep cycRaw (cycSt pad out ctx (encodeNat u) (kCode k)
        (encodeNat (3 * u + k)) (encodeNat B) (encodeNat a) (encodeNat (3 * j))
        (binEdgeFrames ((uj, vj) :: rem))) =
        cycSt (pad.drop (chunk.length + 5)) (out ++ chunk) ctx
          (encodeNat u) (kCode k) (encodeNat (3 * u + k))
          (encodeNat B) (encodeNat (a + 2)) (encodeNat (3 * (j + 1))) (binEdgeFrames rem) := by
      rw [guardedStep, hraw]; exact ite_eq_left hlen
    rw [Function.iterate_succ_apply, hstep]
    have hpad' : rem.length * (500 * (n + es.length + 2) ^ 2) ≤
        (pad.drop (chunk.length + 5)).length := by
      rw [List.length_drop]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpad
      omega
    obtain ⟨pad', hrest, hremPad⟩ := cyc_steps_iter hu hk steps rem (j + 1)
      (pad.drop (chunk.length + 5)) (out ++ chunk)
      (by simp at hj ⊢; omega) (by simp at hst; omega) hpad'
    refine ⟨pad', ?_, ?_⟩
    · have hsub : steps + 1 - ((uj, vj) :: rem).length = steps - rem.length := by simp
      have haEq : B + 2 * (j + 1) = a + 2 := by dsimp only [a]; omega
      rw [hsub]
      rw [haEq] at hrest
      convert hrest using 2
      simp only [cycStepEdges, bitEncode_cons, encEdge_encodeNat, List.append_assoc, chunk, cT, a]
      rfl
    · rw [List.length_drop] at hremPad
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- One full cycle `(u, k)` including its wrap step, advancing to the next `(u', k')`. -/
private theorem cyc_one_cycle {n : ℕ} {es : List (ℕ × ℕ)}
    (heLen : (binEdgeFrames es).length ≤ 4 * (n + es.length + 2) ^ 2)
    {u k steps : ℕ} (hu : u < n) (hk : k < 3)
    (pad out : List Bool) (hst : es.length + 1 ≤ steps)
    (hpad : (es.length + 1) * (500 * (n + es.length + 2) ^ 2) ≤ pad.length) :
    let u' := if k = 2 then u + 1 else u
    let k' := if k = 2 then 0 else k + 1
    ∃ pad', (guardedStep cycRaw)^[steps]
        (cycSt pad out (delimit (encodeNat n) ++ binEdgeFrames es)
          (encodeNat u) (kCode k) (encodeNat (3 * u + k))
          (encodeNat (cycBase n es.length u k))
          (encodeNat (cycBase n es.length u k)) [] (binEdgeFrames es)) =
      (guardedStep cycRaw)^[steps - (es.length + 1)]
        (cycSt pad' (out ++ bitEncode (cycEdgesOf n es u k))
          (delimit (encodeNat n) ++ binEdgeFrames es)
          (encodeNat u') (kCode k') (encodeNat (3 * u' + k'))
          (encodeNat (cycBase n es.length u' k'))
          (encodeNat (cycBase n es.length u' k')) [] (binEdgeFrames es)) ∧
      pad.length - (es.length + 1) * (500 * (n + es.length + 2) ^ 2) ≤ pad'.length := by
  intro u' k'
  have hpad1 : es.length * (500 * (n + es.length + 2) ^ 2) ≤ pad.length := by
    have : es.length * (500 * (n + es.length + 2) ^ 2) ≤
        (es.length + 1) * (500 * (n + es.length + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨pad1, h1, hpad1Len⟩ := cyc_steps_iter (n := n) (es := es) hu hk steps es 0 pad out
    (by simp) (by omega) hpad1
  simp only [Nat.mul_zero, Nat.add_zero, show encodeNat 0 = [] from rfl] at h1
  rw [h1]
  have hsteps : steps - es.length = (steps - (es.length + 1)) + 1 := by omega
  rw [hsteps, Function.iterate_succ_apply]
  set B := cycBase n es.length u k
  set a := B + 2 * es.length
  set b := a + 1
  set vNext := a + 2
  set ctx := delimit (encodeNat n) ++ binEdgeFrames es
  set out1 := out ++ bitEncode (cycStepEdges u k B 0 es)
  set chunk := encEdge (encodeNat a) (encodeNat b) (encodeNat (4 * a + 3)) ++
    encEdge (encodeNat B) (encodeNat b) (encodeNat (4 * (3 * u + k)))
  have hbud : chunk.length + (binEdgeFrames es).length + (encodeNat vNext).length + 5 ≤
      500 * (n + es.length + 2) ^ 2 :=
    cyc_wrap_budget (n := n) (m := es.length) rfl heLen hu hk
  have hdropLe : chunk.length + (binEdgeFrames es).length + (encodeNat vNext).length + 5 ≤
      pad1.length := by
    simp only [Nat.add_mul, Nat.one_mul] at hpad
    omega
  have hNextIdx : 3 * u' + k' = 3 * u + k + 1 := by
    dsimp only [u', k']
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp
    · simp; omega
  have hNextBase : cycBase n es.length u' k' = vNext := by
    unfold cycBase
    rw [hNextIdx]
    dsimp only [vNext, a, B, cycBase]
    ring
  have hUK : (if (kCode k).isEmpty then encodeNat u
        else if (kCode k).tail.isEmpty then encodeNat u
        else incBits (encodeNat u)) = encodeNat u' ∧
      (if (kCode k).isEmpty then [true]
        else if (kCode k).tail.isEmpty then [true, true]
        else []) = kCode k' := by
    dsimp only [u', k']
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [kCode, incBits_encodeNat]
  have hraw : cycRaw (cycSt pad1 out1 ctx (encodeNat u) (kCode k) (encodeNat (3 * u + k))
      (encodeNat B) (encodeNat a) (encodeNat (3 * es.length)) []) =
      cycSt (pad1.drop (chunk.length + (binEdgeFrames es).length + (encodeNat vNext).length + 5))
        (out1 ++ chunk) ctx (encodeNat u') (kCode k') (encodeNat (3 * u' + k'))
        (encodeNat vNext) (encodeNat vNext) [] (binEdgeFrames es) := by
    have huNe : decodeNat (encodeNat u) ≠ decodeNat (encodeNat n) := by
      simp [decode_encodeNat]; omega
    simp only [cycRaw, cycSt, ctx, nthFrame_zero_delimit, nthFrame_succ_delimit,
      nthAfter_succ_delimit, nthAfter_zero, firstFrame_delimit, afterFrame_delimit,
      huNe, decide_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true]
    rw [hUK.1, hUK.2]
    simp only [incBits_encodeNat, mul4Add_encodeNat, dropLen_eq, hNextIdx,
      List.length_append, List.length_replicate, show a + 1 + 1 = vNext from rfl,
      show (3 : Fin 4).val = 3 from rfl, Fin.val_zero, Nat.add_zero]
    simp only [chunk, b, List.length_append]
  have hlen : (cycSt (pad1.drop (chunk.length + (binEdgeFrames es).length +
        (encodeNat vNext).length + 5))
      (out1 ++ chunk) ctx (encodeNat u') (kCode k') (encodeNat (3 * u' + k'))
      (encodeNat vNext) (encodeNat vNext) [] (binEdgeFrames es)).length ≤
      (cycSt pad1 out1 ctx (encodeNat u) (kCode k) (encodeNat (3 * u + k))
        (encodeNat B) (encodeNat a) (encodeNat (3 * es.length)) []).length := by
    have huLen : (encodeNat u').length ≤ (encodeNat u).length + 1 := by
      dsimp only [u']; split_ifs
      · exact length_encodeNat_add_le u 1
      · exact Nat.le_succ _
    have hkLen : (kCode k').length ≤ (kCode k).length + 1 := by
      dsimp only [k']
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [kCode]
    have hsLen : (encodeNat (3 * u' + k')).length ≤ (encodeNat (3 * u + k)).length + 1 := by
      rw [hNextIdx]
      exact length_encodeNat_add_le (3 * u + k) 1
    have hvLen : (encodeNat vNext).length ≤ (encodeNat a).length + 2 :=
      length_encodeNat_add_le a 2
    simp only [cycSt, List.length_append, length_delimit, List.length_drop, List.length_nil]
    omega
  have hstep : guardedStep cycRaw (cycSt pad1 out1 ctx (encodeNat u) (kCode k)
      (encodeNat (3 * u + k)) (encodeNat B) (encodeNat a) (encodeNat (3 * es.length)) []) =
      cycSt (pad1.drop (chunk.length + (binEdgeFrames es).length + (encodeNat vNext).length + 5))
        (out1 ++ chunk) ctx (encodeNat u') (kCode k') (encodeNat (3 * u' + k'))
        (encodeNat vNext) (encodeNat vNext) [] (binEdgeFrames es) := by
    rw [guardedStep, hraw]; exact ite_eq_left hlen
  rw [hstep]
  refine ⟨pad1.drop (chunk.length + (binEdgeFrames es).length + (encodeNat vNext).length + 5),
    ?_, ?_⟩
  · rw [hNextBase]
    congr 2
    simp only [out1, cycEdgesOf, cycWrapEdges, bitEncode_eq_flatMap, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, chunk,
      encEdge_encodeNat, a, b, B]
  · rw [List.length_drop]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- All three cycles for source vertex `u`, then all remaining vertices up to `n`. -/
private theorem cyc_vertices_iter {n : ℕ} {es : List (ℕ × ℕ)}
    (heLen : (binEdgeFrames es).length ≤ 4 * (n + es.length + 2) ^ 2) :
    ∀ (r u steps : ℕ) (pad out : List Bool),
      u + r = n → 3 * r * (es.length + 1) ≤ steps →
      3 * r * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) ≤ pad.length →
      ∃ pad', (guardedStep cycRaw)^[steps]
          (cycSt pad out (delimit (encodeNat n) ++ binEdgeFrames es)
            (encodeNat u) [] (encodeNat (3 * u))
            (encodeNat (cycBase n es.length u 0))
            (encodeNat (cycBase n es.length u 0)) [] (binEdgeFrames es)) =
        cycSt pad' (out ++ bitEncode ((List.range' u r).flatMap fun v =>
            cycEdgesOf n es v 0 ++ cycEdgesOf n es v 1 ++ cycEdgesOf n es v 2))
          (delimit (encodeNat n) ++ binEdgeFrames es)
          (encodeNat n) [] (encodeNat (3 * n))
          (encodeNat (cycBase n es.length n 0))
          (encodeNat (cycBase n es.length n 0)) [] (binEdgeFrames es)
  | 0, u, steps, pad, out, hur, _, _ => by
    have huEq : u = n := by omega
    subst huEq
    have hfix : guardedStep cycRaw (cycSt pad out (delimit (encodeNat u) ++ binEdgeFrames es)
        (encodeNat u) [] (encodeNat (3 * u)) (encodeNat (cycBase u es.length u 0))
        (encodeNat (cycBase u es.length u 0)) [] (binEdgeFrames es)) =
        cycSt pad out (delimit (encodeNat u) ++ binEdgeFrames es)
        (encodeNat u) [] (encodeNat (3 * u)) (encodeNat (cycBase u es.length u 0))
        (encodeNat (cycBase u es.length u 0)) [] (binEdgeFrames es) := by
      rw [guardedStep, cycRaw]
      simp only [cycSt, nthFrame_succ_delimit, nthFrame_zero_delimit, firstFrame_delimit,
        decide_true, ↓reduceIte, le_refl]
    have hnil : bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] := rfl
    exact ⟨pad, by simpa [hnil] using Function.iterate_fixed hfix steps⟩
  | r + 1, u, steps, pad, out, hur, hst, hpad => by
    have hu : u < n := by omega
    have hstSplit : 3 * (r + 1) * (es.length + 1) =
        3 * r * (es.length + 1) + (es.length + 1) + (es.length + 1) + (es.length + 1) := by ring
    set unit := (es.length + 1) * (500 * (n + es.length + 2) ^ 2)
    have hpad0 : unit ≤ pad.length := by
      have : 1 * unit ≤ (3 * (r + 1)) * unit := Nat.mul_le_mul_right _ (by omega)
      have hmul : 3 * (r + 1) * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) =
          (3 * (r + 1)) * unit := by dsimp only [unit]; ring
      omega
    obtain ⟨pad1, h0, hp1⟩ :=
      cyc_one_cycle (steps := steps) heLen hu (by omega : 0 < 3) pad out (by omega) hpad0
    simp only [kCode, Nat.add_zero, show (0 : ℕ) ≠ 2 by decide, ite_false] at h0
    have hpad1 : unit ≤ pad1.length := by
      have hmul : 3 * (r + 1) * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) =
          3 * r * unit + unit + unit + unit := by dsimp only [unit]; ring
      omega
    obtain ⟨pad2, h1, hp2⟩ :=
      cyc_one_cycle (steps := steps - (es.length + 1)) heLen hu (by omega : 1 < 3) pad1
        (out ++ bitEncode (cycEdgesOf n es u 0)) (by omega) hpad1
    simp only [kCode, show (1 : ℕ) ≠ 2 by decide, ite_false] at h1
    have hpad2 : unit ≤ pad2.length := by
      have hmul : 3 * (r + 1) * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) =
          3 * r * unit + unit + unit + unit := by dsimp only [unit]; ring
      omega
    obtain ⟨pad3, h2, hp3⟩ :=
      cyc_one_cycle (steps := steps - (es.length + 1) - (es.length + 1)) heLen hu (by omega : 2 < 3)
        pad2 (out ++ bitEncode (cycEdgesOf n es u 0) ++ bitEncode (cycEdgesOf n es u 1))
        (by omega) hpad2
    simp only [kCode, ite_true, Nat.add_zero] at h2
    rw [h0, h1, h2]
    have hpad3 : 3 * r * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) ≤ pad3.length := by
      have hmul : 3 * (r + 1) * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) =
          3 * r * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) + unit + unit + unit := by
        dsimp only [unit]; ring
      omega
    obtain ⟨pad', hrest⟩ := cyc_vertices_iter heLen r (u + 1)
      (steps - (es.length + 1) - (es.length + 1) - (es.length + 1)) pad3
      (out ++ bitEncode (cycEdgesOf n es u 0) ++ bitEncode (cycEdgesOf n es u 1) ++
        bitEncode (cycEdgesOf n es u 2)) (by omega) (by omega) hpad3
    refine ⟨pad', ?_⟩
    rw [hrest]
    simp only [List.range'_succ, List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append,
      List.append_assoc]

private theorem binEdgeFrames_length_le_of_lt {n : ℕ} :
    ∀ {es : List (ℕ × ℕ)}, (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      (binEdgeFrames es).length ≤ es.length * (6 * n + 3)
  | [], _ => by simp [binEdgeFrames]
  | (u, v) :: es, hb => by
    have huv := hb (u, v) (by simp)
    have ih := binEdgeFrames_length_le_of_lt (n := n) (fun e he => hb e (List.mem_cons_of_mem _ he))
    have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
    have hv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [binEdgeFrames, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

private theorem runCyc_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    nthFrame 1 (runCyc (encodeE n es)) = bitEncode (cycEdges n es) ∧
      nthFrame 6 (runCyc (encodeE n es)) = encodeNat (6 * n * (es.length + 2)) := by
  dsimp only [runCyc]
  rw [unaryFrames_encodeE, firstFrame_delimit, unaryToBin_replicate, parseEdges_encodeE,
    (runSel_encodeE n es).2]
  set L := (encodeE n es).length
  have hn : n ≤ L := by simp [L, encodeE_eq]
  have hm : es.length ≤ L := by
    have := length_le_edgeBits es
    simp only [L, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have heLen : (binEdgeFrames es).length ≤ 4 * (n + es.length + 2) ^ 2 := by
    have h1 := binEdgeFrames_length_le_of_lt hb
    nlinarith
  have hpad : 3 * n * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) ≤
      (List.replicate (cycPoly.eval L) false).length := by
    simp only [List.length_replicate, cycPoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h1 : n + es.length + 2 ≤ 2 * (L + 2) := by omega
    have h2 : (n + es.length + 2) ^ 2 ≤ 4 * (L + 2) ^ 2 := by nlinarith
    have h3 : n * (es.length + 1) ≤ (L + 2) ^ 2 := by nlinarith
    have h4 : (n * (es.length + 1)) * (n + es.length + 2) ^ 2 ≤
        (L + 2) ^ 2 * (4 * (L + 2) ^ 2) := Nat.mul_le_mul h3 h2
    nlinarith
  have hsteps : 3 * n * (es.length + 1) ≤
      3 * (cycSt (List.replicate (cycPoly.eval L) false) []
        (delimit (encodeNat n) ++ binEdgeFrames es) [] [] []
        (encodeNat (6 * n)) (encodeNat (6 * n)) [] (binEdgeFrames es)).length + 1 := by
    have h1 : (List.replicate (cycPoly.eval L) false).length ≤
        (cycSt (List.replicate (cycPoly.eval L) false) []
          (delimit (encodeNat n) ++ binEdgeFrames es) [] [] []
          (encodeNat (6 * n)) (encodeNat (6 * n)) [] (binEdgeFrames es)).length := by
      simp only [cycSt, List.length_append, length_delimit]; omega
    have h2 : 1 ≤ 500 * (n + es.length + 2) ^ 2 := by nlinarith
    have h3 : 3 * n * (es.length + 1) * 1 ≤
        3 * n * (es.length + 1) * (500 * (n + es.length + 2) ^ 2) :=
      Nat.mul_le_mul_left _ h2
    omega
  have h0 : encodeNat 0 = [] := rfl
  have hB0 : cycBase n es.length 0 0 = 6 * n := by simp [cycBase]
  have hBn : cycBase n es.length n 0 = 6 * n * (es.length + 2) := by unfold cycBase; ring
  obtain ⟨pad', hiter⟩ := cyc_vertices_iter heLen n 0 _ _ [] (Nat.zero_add n) hsteps hpad
  simp only [h0, Nat.mul_zero, hB0, List.nil_append, ← List.range_eq_range', hBn] at hiter
  rw [hiter]
  simp [cycSt, cycEdges]

/-! ### Full reduction and main theorem -/

private noncomputable def reduceMCM (x : List Bool) : List Bool :=
  let nVerts := nthFrame 6 (runCyc x)
  let selOut := nthFrame 1 (runSel x)
  let cycOut := nthFrame 1 (runCyc x)
  delimit nVerts ++ (delimit (selOut ++ cycOut) ++ nVerts.tail)

private theorem polyReduceMCM : IsPolyTime reduceMCM :=
  let hN := polyRunCyc.comp (polyNthFrame 6)
  let hSel := polyRunSel.comp (polyNthFrame 1)
  let hCyc := polyRunCyc.comp (polyNthFrame 1)
  polyPack hN (polyPack (polyAppend hSel hCyc) (hN.comp polyTail))

/-- **SAT reduction with well-formed output.** Every input, including a malformed one, is sent
to the canonical encoding of a well-formed bipartite multiple choice matching instance with the
same decision, in polynomial time. -/
public theorem exists_wellFormed_sat_reduction :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, ∃ i : MultipleChoiceMatchingInstance,
      f x = bitEncode i ∧ WellFormed i ∧
        Cslib.CookLevin.satDec x = multipleChoiceMatchingBipartiteDec (bitEncode i) := by
  refine ⟨reduceMCM ∘ reduceCol, isPolyTime_reduceCol.comp polyReduceMCM, fun x => ?_⟩
  have hrange : ∃ n es, reduceCol x = encodeE n es ∧ 1 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    unfold reduceCol
    split
    · rename_i φ _
      have hg := colGood_colSt φ
      refine ⟨(colSt φ).next, (colSt φ).em.reverse, rfl, by have := hg.three_le; omega, ?_,
        fun e he => hg.em_lt e (List.mem_reverse.mp he)⟩
      have hmem : (0, 1) ∈ (colSt φ).em.reverse := List.mem_reverse.mpr hg.palette.1
      cases h : (colSt φ).em.reverse with
      | nil => simp [h] at hmem
      | cons _ _ => simp
    · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, by decide, by decide,
        by decide⟩
  obtain ⟨n, es, hEq, hn, hm, hb⟩ := hrange
  rw [Function.comp_apply, hEq]
  have hout : reduceMCM (encodeE n es) = bitEncode (target n es) := by
    dsimp only [reduceMCM]
    obtain ⟨hSel, -⟩ := runSel_encodeE n es
    obtain ⟨hCyc, hN⟩ := runCyc_encodeE (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)
    rw [hSel, hCyc, hN]
    have hK : (encodeNat (6 * n * (es.length + 2))).tail = encodeNat (3 * n * (es.length + 2)) := by
      have h2 : 6 * n * (es.length + 2) = 2 * (3 * n * (es.length + 2)) := by ring
      rw [h2, Emit3.encodeNat_bit0 _ (by nlinarith)]
      rfl
    rw [hK]
    change delimit (encodeNat (6 * n * (es.length + 2))) ++
      (delimit (bitEncode (selEdges n) ++ bitEncode (cycEdges n es)) ++
        encodeNat (3 * n * (es.length + 2))) =
      delimit (encodeNat (6 * n * (es.length + 2))) ++
      (delimit (bitEncode (selEdges n ++ cycEdges n es)) ++
        encodeNat (3 * n * (es.length + 2)))
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  refine ⟨target n es, hout, target_wellFormed hn hm, ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, hEq]
  exact target_dec_eq hn hm hb

/-- **SAT reduces to MULTIPLE CHOICE MATCHING for bipartite graphs, classes of at most 2 edges and
`K = |V|/2`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT55], comment; Itai, Rodeh and
Tanimoto (1978); Itai and Rodeh (1977). -/
public theorem satDec_polyManyOneRed_multipleChoiceMatchingBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleChoiceMatchingBipartiteDec := by
  obtain ⟨f, hf, h⟩ := exists_wellFormed_sat_reduction
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨i, hi, -, he⟩ := h x
  rwa [hi]

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
