/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# 3-COLORABILITY on k-regular Hamiltonian graphs belongs to NP

This module proves `threeColorabilityRegularHamiltonian_mem_NP`: the decision problem
`threeColorabilityRegularHamiltonianDec k` belongs to NP. The statement assumes `k ≥ 4`, as the
NP-completeness results it belongs with do; the proof works for every `k`.

A certificate for an instance `(n, E, K)` has four parts, and the check asks the following.

* A certificate of GRAPH COLORING, which the verifier `GraphColoring.Verification.gcCheck` accepts:
  then the instance is well formed and its graph is `K`-colorable
  (`GraphColoring.Verification.sound`). The check also asks `K = 3`.
* The first endpoints `u₁, u₂, …` and the second endpoints `v₁, v₂, …` of the entries
  `(u₁, v₁), (u₂, v₂), …` of `E`, as two lists of canonical binary codes: the codes on which the
  trailing-zero test `lastF false` of the SUBSET-SUM verifier
  (`Cslib.Complexity.Karp.SSVerify.lastF`) returns `false`. They match `E` entry by entry, and the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` finds every
  code exactly `k` times in the two lists together. Distinct numbers have distinct canonical codes,
  so every endpoint occurs exactly `k` times among the endpoints of `E`; in a well-formed instance
  this number is the degree of the vertex (`degree_eq_count`).
* The vertices in the order of a Hamiltonian cycle, as canonical binary codes: `n` of them, with
  `n > 2`, all below `n`, with no repetition (`countCheck` again), and an entry of `E` joins each
  vertex to the next one and the last one to the first one. Then the graph is Hamiltonian
  (`SimpleGraph.IsHamiltonian.of_cyclic_list`), and every vertex is an endpoint of an entry of
  `E`, so every vertex has degree `k`. Mathlib counts the one-vertex graph as Hamiltonian; its
  vertex has degree `0`, so for `n = 1` the check asks `k = 0` in place of the cycle.

`dec_of_check` and `exists_check` relate the check to the problem: a passing certificate gives a
yes-instance, and a yes-instance passes a certificate of GRAPH COLORING, its two endpoint lists
and the vertex list of a Hamiltonian cycle (the empty list for the one-vertex graph). The vertices
of the cycle are distinct endpoints of entries of `E`, so there are at most `2 |E|` of them; the
numbers in the endpoint lists and in the vertex list are below `n`; and the certificate of GRAPH
COLORING has at most `15 (|x| + 1)²` bits (`GraphColoring.Verification.graphColoringDec_iff`). So a
yes-instance `x` has a certificate of at most `81 (|x| + 1)²` bits. The check reads the raw bit
strings with the loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, so it takes
polynomial time (`polyCheck`).

`polyVerifier`, which reads the check on encoded pairs through
`MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw`, follows the private `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. `exists_of_gcCheck` and
`fields_of_bitDecode` read a passing GRAPH COLORING certificate and the fields of a decoded
instance as the private `gc_sound` and `fields_of_decode` of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP` do.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.Karp.SSVerify (lastF)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance Graph)

/-! ### Degrees in the graph of an instance -/

-- In the graph of a well-formed instance, the degree of a vertex `v` is the number of times `v`
-- occurs as an endpoint of an entry of the edge list: every neighbour `w` of `v` comes from
-- exactly one entry, `(v, w)` or `(w, v)`.
private theorem degree_eq_count {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, K)) (v : Fin n)
    [Fintype ((Graph (n, E, K)).neighborSet v)] :
    (Graph (n, E, K)).degree v = (E.map Prod.fst ++ E.map Prod.snd).count (v : ℕ) := by
  classical
  obtain ⟨hnd, hE⟩ := hw
  -- The other endpoints of the entries that start at `v`, and of those that end at `v`.
  set A := (E.filter fun e => e.1 == (v : ℕ)).map Prod.snd with hA
  set B := (E.filter fun e => e.2 == (v : ℕ)).map Prod.fst with hB
  have hAnd : A.Nodup := by
    refine (hnd.filter _).map_on fun e he f hf hef => ?_
    simp only [List.mem_filter, beq_iff_eq] at he hf
    exact Prod.ext (he.2.trans hf.2.symm) hef
  have hBnd : B.Nodup := by
    refine (hnd.filter _).map_on fun e he f hf hef => ?_
    simp only [List.mem_filter, beq_iff_eq] at he hf
    exact Prod.ext hef (he.2.trans hf.2.symm)
  have hdisj : A.Disjoint B := by
    intro w hwA hwB
    simp only [hA, hB, List.mem_map, List.mem_filter, beq_iff_eq] at hwA hwB
    obtain ⟨⟨a₁, a₂⟩, ⟨ha, rfl⟩, rfl⟩ := hwA
    obtain ⟨⟨b₁, b₂⟩, ⟨hb, rfl⟩, rfl⟩ := hwB
    exact (hE _ hb).2.2.2 ha
  have hmap : ((Graph (n, E, K)).neighborFinset v).map Fin.valEmbedding = (A ++ B).toFinset := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply,
      List.mem_toFinset, List.mem_append, hA, hB, List.mem_map, List.mem_filter, beq_iff_eq]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨u, ⟨-, h | h⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨h, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨h, rfl⟩, rfl⟩
    · rintro (⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩ | ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩)
      · obtain ⟨-, hb, hab, -⟩ := hE _ h
        exact ⟨⟨b, hb⟩, ⟨fun e => hab (congrArg Fin.val e), Or.inl h⟩, rfl⟩
      · obtain ⟨ha, -, hab, -⟩ := hE _ h
        exact ⟨⟨a, ha⟩, ⟨fun e => hab (congrArg Fin.val e).symm, Or.inr h⟩, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, hmap,
    List.toFinset_card_of_nodup (hAnd.append hBnd hdisj), List.length_append, List.count_append,
    hA, hB, List.length_map, List.length_map, List.count_eq_countP, List.count_eq_countP,
    List.countP_map, List.countP_map, List.countP_eq_length_filter,
    List.countP_eq_length_filter]
  rfl

/-! ### Canonical binary codes -/

-- The trailing-zero test `lastF false`, which tells the canonical binary codes from the other
-- bit strings, is a finite-state scan that remembers whether the last bit read is `false`.
private theorem polyLastF : IsPolyTime (lastF false) := by
  have key : ∀ (z : Bool) (b : List Bool),
      Cslib.Complexity.PolynomialEncoding.StreamScan.scan (fun _ c => (!c, [])) (fun z => [z]) z
        b = [lastF z b] := by
    intro z b
    induction b generalizing z with
    | nil => rfl
    | cons c b ih =>
      simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, List.nil_append, ih, lastF]
  have h := polyHead (Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan
    (fun (_ c : Bool) => (!c, ([] : List Bool))) (fun z => [z]) false)
  simpa only [key, List.headD_cons] using h

/-! ### The check on raw bit strings -/

-- The Hamiltonian-cycle part of the check, on the raw vertex count `N`, the raw edge list `E` and
-- the raw vertex list `p`: there are more than two vertices, `p` lists `N` canonically written
-- vertices below `N` with no repetition, and an entry of `E` joins each vertex of `p` to the
-- next one, and the last one to the first one. The vertices `a` and `b` are read as the raw pair
-- `t = delimit a ++ b`, and an entry `e` joins them when the unordered pairs of decoded numbers of
-- `e` and of `t` agree.
private def cycleCheck (N E p : List Bool) : Bool :=
  decide (2 < decodeNat N) && frameCountEq N p &&
    allF (fun M a => decide (decodeNat a < decodeNat M)) N p &&
    allF (fun _ a => !lastF false a) [] p && countCheck false p [true, true] &&
    all2 (fun F a b => anyF (fun t e => decide (s(decodeNat (firstFrame e),
      decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
        (delimit a ++ b) F) E p (afterFrame p ++ delimit (firstFrame p))

-- The check on a raw instance `x = delimit N ++ delimit E ++ K` and the four parts of a raw
-- certificate: a GRAPH COLORING certificate `c` for `x`, a vertex list `p` for the cycle part, and
-- the canonically written first endpoints `u` and second endpoints `v` of the entries of `E`.
-- Every endpoint occurs exactly `k` times in `u ++ v`. A single vertex passes only for `k = 0`.
private def check (k : ℕ) (x c p u v : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck x c &&
    decide (decodeNat (afterFrame (afterFrame x)) = 3) &&
    all2 (fun _ e a => decide (decodeNat (firstFrame e) = decodeNat a)) []
      (firstFrame (afterFrame x)) u &&
    all2 (fun _ e b => decide (decodeNat (afterFrame e) = decodeNat b)) []
      (firstFrame (afterFrame x)) v &&
    allF (fun _ a => !lastF false a) [] (u ++ v) &&
    countCheck true (u ++ v) (List.replicate k true) &&
    countCheck false (u ++ v) (List.replicate (k + 1) true) &&
    (decide (decodeNat (firstFrame x) = 1) && decide (k = 0) ||
      cycleCheck (firstFrame x) (firstFrame (afterFrame x)) p)

/-! ### Soundness -/

-- The fields of a raw instance that decodes.
private theorem fields_of_bitDecode {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := GraphColoringInstance) x = some (n, E, K)) :
    decodeNat (firstFrame x) = n ∧ bitDecode (firstFrame (afterFrame x)) = some E ∧
      decodeNat (afterFrame (afterFrame x)) = K := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, h₃, Option.some.inj h₄⟩

-- A passing GRAPH COLORING certificate gives a well-formed instance with a proper coloring.
private theorem exists_of_gcCheck {x c : List Bool}
    (h : GraphColoring.Verification.gcCheck x c = true) :
    ∃ n E K, bitDecode (α := GraphColoringInstance) x = some (n, E, K) ∧
      GraphColoring.WellFormed (n, E, K) ∧ GraphColoring.GraphColoringFeasible (n, E, K) := by
  unfold GraphColoring.Verification.gcCheck at h
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [hx] at h
  | some i =>
    obtain ⟨n, E, K⟩ := i
    cases hc : bitDecode (α := List (ℕ × ℕ)) c with
    | none => simp [hx, hc] at h
    | some cs =>
      rw [hx, hc] at h
      exact ⟨n, E, K, rfl, GraphColoring.Verification.sound h⟩

-- The endpoint part of the check, on the raw edge list `Er` of a decoded edge list `E`: the
-- frames of `u` and `v` are the canonical codes of the first and the second endpoints of the
-- entries of `E`, so the multiplicity checks count how often each endpoint occurs.
private theorem count_of_check {Er u v : List Bool} {E : List (ℕ × ℕ)} {k : ℕ}
    (hE : bitDecode Er = some E)
    (h₁ : all2 (fun _ e a => decide (decodeNat (firstFrame e) = decodeNat a)) [] Er u = true)
    (h₂ : all2 (fun _ e b => decide (decodeNat (afterFrame e) = decodeNat b)) [] Er v = true)
    (h₃ : allF (fun _ a => !lastF false a) [] (u ++ v) = true)
    (h₄ : countCheck true (u ++ v) (List.replicate k true) = true)
    (h₅ : countCheck false (u ++ v) (List.replicate (k + 1) true) = true) :
    ∀ a ∈ E.map Prod.fst ++ E.map Prod.snd, (E.map Prod.fst ++ E.map Prod.snd).count a = k := by
  obtain ⟨us, hus⟩ : ∃ us, undelimitBlocks u = some us := by
    cases hu : undelimitBlocks u with
    | none =>
      unfold all2 at h₁
      rw [hu] at h₁
      split at h₁ <;> simp_all
    | some us => exact ⟨us, rfl⟩
  obtain ⟨vs, hvs⟩ : ∃ vs, undelimitBlocks v = some vs := by
    cases hv : undelimitBlocks v with
    | none =>
      unfold all2 at h₂
      rw [hv] at h₂
      split at h₂ <;> simp_all
    | some vs => exact ⟨vs, rfl⟩
  have hdu : bitDecode (α := List ℕ) u = some (us.map decodeNat) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, hus]
    rfl
  have hdv : bitDecode (α := List ℕ) v = some (vs.map decodeNat) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, hvs]
    rfl
  have hfst : E.map Prod.fst = us.map decodeNat := by
    rw [all2_decode hE hdu (Q := fun e a => decide (e.1 = a)) fun y z e a hy hz => by
      rw [Option.some.inj (decode_pair_fields hy).1, Option.some.inj hz]] at h₁
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₁
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
    exact ⟨h₁.1, fun h => h₁.2 _ h⟩
  have hsnd : E.map Prod.snd = vs.map decodeNat := by
    rw [all2_decode hE hdv (Q := fun e b => decide (e.2 = b)) fun y z e b hy hz => by
      rw [Option.some.inj (decode_pair_fields hy).2, Option.some.inj hz]] at h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h₂
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
    exact ⟨h₂.1, fun h => h₂.2 _ h⟩
  have huv : u ++ v = ((us ++ vs).map delimit).flatten := by
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hus,
      Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hvs, List.map_append,
      List.flatten_append]
  have hcan : ∀ b ∈ us ++ vs, encodeNat (decodeNat b) = b := by
    rw [huv] at h₃
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true] at h₃
    exact fun b hb => (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff b).mpr
      (by simpa using h₃ b hb)
  have hframes : us ++ vs = (E.map Prod.fst ++ E.map Prod.snd).map encodeNat := by
    rw [hfst, hsnd, ← List.map_append, List.map_map]
    conv_lhs => rw [← List.map_id (us ++ vs)]
    exact List.map_congr_left fun b hb => (hcan b hb).symm
  rw [huv, hframes] at h₄ h₅
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true] at h₄ h₅
  intro a ha
  have e₄ := h₄ (encodeNat a) (List.mem_map_of_mem ha)
  have e₅ := h₅ (encodeNat a) (List.mem_map_of_mem ha)
  rw [List.count_map_of_injective _ encodeNat Computability.encodingNatBool.encode_injective]
    at e₄ e₅
  simp only [List.length_replicate, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
    not_le] at e₄ e₅
  omega

-- The cycle part of the check, on the raw vertex count `N` and the raw edge list `Er` of a
-- well-formed instance `(n, E, K)`: the vertex list is a cyclic order of all `n` vertices whose
-- consecutive vertices are adjacent, so the graph is Hamiltonian, and every vertex is an endpoint
-- of an entry of `E`.
private theorem hamiltonian_of_cycleCheck {N Er p : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hN : decodeNat N = n) (hE : bitDecode Er = some E) (hw : GraphColoring.WellFormed (n, E, K))
    (h : cycleCheck N Er p = true) :
    (Graph (n, E, K)).IsHamiltonian ∧ ∀ v : Fin n, (v : ℕ) ∈ E.map Prod.fst ++ E.map Prod.snd := by
  classical
  simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h3, hcnt⟩, hlt⟩, hcan⟩, hnd⟩, hcyc⟩ := h
  rw [hN] at h3
  obtain ⟨ps, hps⟩ : ∃ ps, undelimitBlocks p = some ps := by
    cases hp : undelimitBlocks p with
    | none => simp [frameCountEq, hp] at hcnt
    | some ps => exact ⟨ps, rfl⟩
  obtain rfl := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  simp only [frameCountEq, allF, undelimitBlocks_flatten_delimit, List.all_eq_true,
    decide_eq_true_eq, hN] at hcnt hlt hcan
  -- The frames have no repetition, and they are the canonical codes of their numbers.
  have hpnd : ps.Nodup := by
    simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
      List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le] at hnd
    rw [List.nodup_iff_count_le_one]
    intro b
    by_cases hb : b ∈ ps
    · have := hnd b hb
      omega
    · rw [List.count_eq_zero_of_not_mem hb]
      omega
  have hcnd : (ps.map decodeNat).Nodup := by
    have he : (ps.map decodeNat).map encodeNat = ps := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ps]
      exact List.map_congr_left fun b hb =>
        (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff b).mpr (by simpa using hcan b hb)
    rw [← he] at hpnd
    exact hpnd.of_map _
  cases ps with
  | nil =>
    simp only [List.length_nil] at hcnt
    omega
  | cons a t =>
    -- Consecutive vertices, the last and the first included, are joined by entries of `E`.
    have hframes : ∀ q ∈ (a :: t).zip (t ++ [a]),
        (decodeNat q.1, decodeNat q.2) ∈ E ∨ (decodeNat q.2, decodeNat q.1) ∈ E := by
      have hrot : afterFrame ((a :: t).map delimit).flatten ++
          delimit (firstFrame ((a :: t).map delimit).flatten) =
            ((t ++ [a]).map delimit).flatten := by
        simp
      rw [hrot, all2_frames] at hcyc
      simp only [Bool.and_eq_true, List.all_eq_true] at hcyc
      intro q hq
      have hq' := hcyc.2 q hq
      rw [anyF_decode hE (Q := fun e => decide (s(e.1, e.2) = s(decodeNat q.1, decodeNat q.2)))
        fun b e hb => by
          simp only [firstFrame_delimit, afterFrame_delimit,
            Option.some.inj (decode_pair_fields hb).1,
            Option.some.inj (decode_pair_fields hb).2]] at hq'
      simp only [List.any_eq_true, decide_eq_true_eq] at hq'
      obtain ⟨⟨e₁, e₂⟩, he, hs⟩ := hq'
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    set c := (a :: t).map decodeNat with hc
    have hadj : ∀ q ∈ c.zip ((t ++ [a]).map decodeNat), (q.1, q.2) ∈ E ∨ (q.2, q.1) ∈ E := by
      intro q hq
      rw [hc, List.zip_map, List.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact hframes q' hq'
    have hclt : ∀ x ∈ c, x < n := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hlt b hb
    -- The vertex list in the graph.
    set l : List (Fin n) := c.pmap (fun x hx => ⟨x, hx⟩) hclt with hl_def
    have hl : l.map Fin.val = c := by simp [hl_def, List.map_pmap]
    have hll : l.length = n := by simpa [hl_def, hc] using hcnt
    have hlnd : l.Nodup := by
      rw [← List.nodup_map_iff Fin.val_injective, hl]
      exact hcnd
    have hmem : ∀ v : Fin n, v ∈ l := by
      have hcard : l.toFinset.card = Fintype.card (Fin n) := by
        rw [List.toFinset_card_of_nodup hlnd, hll, Fintype.card_fin]
      intro v
      rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]
      exact Finset.mem_univ v
    obtain ⟨b, s, hbs⟩ : ∃ b s, l = b :: s := ⟨_, _, rfl⟩
    have hrot : (s ++ [b]).map Fin.val = (t ++ [a]).map decodeNat := by
      have h₀ := hl
      rw [hbs, hc, List.map_cons, List.map_cons, List.cons.injEq] at h₀
      rw [List.map_append, List.map_append, h₀.2, List.map_singleton, List.map_singleton, h₀.1]
    have hchain : (b :: s ++ [b]).IsChain (Graph (n, E, K)).Adj := by
      rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      refine ⟨by simp, fun {y z} hq => ?_⟩
      have hq' : ((y : ℕ), (z : ℕ)) ∈ c.zip ((t ++ [a]).map decodeNat) := by
        rw [← hl, hbs, ← hrot, List.zip_map]
        exact List.mem_map_of_mem hq
      have he := hadj _ hq'
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun heq => ?_, he⟩
      rw [heq] at he
      rcases he with he | he <;> exact (hw.2 _ he).2.2.1 rfl
    refine ⟨SimpleGraph.IsHamiltonian.of_cyclic_list (Graph (n, E, K)) (b :: s ++ [b]) (by simp)
      (by simp) hchain ?_ ?_ ?_, fun v => ?_⟩
    · rw [List.cons_append, List.tail_cons, List.nodup_append_comm]
      rw [hbs] at hlnd
      simpa using hlnd
    · intro v
      have := hmem v
      rw [hbs] at this
      simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton]
      simp only [List.mem_cons] at this
      tauto
    · rw [hbs] at hll
      simp only [List.length_append, List.length_cons, List.length_nil] at hll ⊢
      omega
    · have hv : (v : ℕ) ∈ c := by
        rw [← hl]
        exact List.mem_map_of_mem (hmem v)
      have hlen : c.length = ((t ++ [a]).map decodeNat).length := by simp [hc]
      rw [← List.map_fst_zip hlen.le, List.mem_map] at hv
      obtain ⟨q, hq, hqv⟩ := hv
      rcases hadj q hq with he | he
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, hqv⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, hqv⟩)

-- **Soundness.** A passing raw check gives a yes-instance.
private theorem dec_of_check {k : ℕ} {x c p u v : List Bool} (h : check k x c p u v = true) :
    threeColorabilityRegularHamiltonianDec k x = true := by
  classical
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hgc, hK⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, hham⟩ := h
  obtain ⟨n, E, K, hx, hw, hf⟩ := exists_of_gcCheck hgc
  obtain ⟨hn, hE, hKr⟩ := fields_of_bitDecode hx
  rw [hKr] at hK
  have hcount := count_of_check hE h₁ h₂ h₃ h₄ h₅
  unfold threeColorabilityRegularHamiltonianDec
  rw [hx]
  simp only [decide_eq_true_eq]
  rcases hham with ⟨h1, rfl⟩ | hcyc
  · -- A single vertex: no entry fits below `1`, so the graph has no edge.
    rw [hn] at h1
    subst h1
    have hE0 : E = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
      obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
      omega
    refine ⟨⟨hw, hK, fun w => ?_, SimpleGraph.IsHamiltonian.of_card_eq_one (by simp)⟩, hf⟩
    rw [degree_eq_count hw w, hE0]
    rfl
  · obtain ⟨hH, hall⟩ := hamiltonian_of_cycleCheck hn hE hw hcyc
    refine ⟨⟨hw, hK, fun w => ?_, hH⟩, hf⟩
    rw [degree_eq_count hw w]
    exact hcount _ (hall w)

/-! ### Completeness -/

-- The support of `q` from `b` to `a`, closed by an edge from `a` to `b`: consecutive vertices,
-- the last and the first included, are adjacent.
private theorem exists_support_zip_adj {V : Type} {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) (q : G.Walk b a) :
    ∃ x s, q.support = x :: s ∧ ∀ r ∈ (x :: s).zip (s ++ [x]), G.Adj r.1 r.2 := by
  obtain ⟨x, s, hxs⟩ := List.exists_cons_of_ne_nil q.support_ne_nil
  have hx : x = b := by simpa [hxs] using q.head_support
  refine ⟨x, s, hxs, ?_⟩
  have h := (q.concat hab).isChain_adj_support
  rw [SimpleGraph.Walk.support_concat, hxs, ← hx, List.isChain_cons_append_singleton_iff_forall₂,
    List.forall₂_iff_zip] at h
  exact fun r hr => h.2 hr

-- The vertex list of a Hamiltonian cycle `cons h q` (the vertices of `q`) passes the cycle part
-- of the check.
private theorem cycleCheck_of_isHamiltonianCycle {N Er : List Bool} {n K : ℕ}
    {E : List (ℕ × ℕ)} (hN : decodeNat N = n) (hE : bitDecode Er = some E) {a b : Fin n}
    (hab : (Graph (n, E, K)).Adj a b) (q : (Graph (n, E, K)).Walk b a)
    (hp : (SimpleGraph.Walk.cons hab q).IsHamiltonianCycle) :
    cycleCheck N Er (bitEncode (q.support.map Fin.val)) = true := by
  classical
  have hsupp : q.support.Nodup := by simpa using hp.isCycle.support_nodup
  have hlen : q.support.length = n := by
    rw [SimpleGraph.Walk.length_support]
    simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
  have h3 : 3 ≤ n := by
    have := hp.isCycle.three_le_length
    simp only [SimpleGraph.Walk.length_cons] at this
    rw [← hlen, SimpleGraph.Walk.length_support]
    omega
  obtain ⟨x, s, hxs, hzip⟩ := exists_support_zip_adj hab q
  have hnd : ((q.support.map Fin.val).map encodeNat).Nodup :=
    (hsupp.map Fin.val_injective).map Computability.encodingNatBool.encode_injective
  -- The canonical encoding frames the canonical codes of the vertices.
  have hcode : bitEncode (q.support.map Fin.val) =
      (((q.support.map Fin.val).map encodeNat).map delimit).flatten := rfl
  simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [frameCountEq_decode (bitDecode_bitEncode _), hN]
    simpa using hlen
  · rw [allF_decode (bitDecode_bitEncode _) (Q := fun v => decide (v < n)) fun y v hy => by
      rw [Option.some.inj hy, hN]]
    simp
  · rw [hcode]
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    rw [Cslib.Complexity.Karp.SSVerify.lastF_encodeNat, Bool.not_false]
  · rw [hcode]
    simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
      List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    intro y hy
    have := List.nodup_iff_count_le_one.mp hnd y
    omega
  · rw [hcode, hxs]
    have hrot : afterFrame (((x :: s).map Fin.val |>.map encodeNat).map delimit).flatten ++
        delimit (firstFrame ((((x :: s).map Fin.val).map encodeNat).map delimit).flatten) =
          ((((s ++ [x]).map Fin.val).map encodeNat).map delimit).flatten := by
      simp
    rw [hrot, all2_frames]
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil,
      decide_true, Bool.true_and, List.all_eq_true]
    intro r hr
    rw [List.zip_map, List.zip_map, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨⟨y, z⟩, hyz, rfl⟩ := List.mem_map.mp hr'
    have hadj := hzip _ hyz
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    rw [anyF_decode hE (Q := fun e => decide (s(e.1, e.2) = s((y : ℕ), (z : ℕ))))
      fun g e hg => by
        simp only [firstFrame_delimit, afterFrame_delimit, Prod.map,
          Option.some.inj (decode_pair_fields hg).1, Option.some.inj (decode_pair_fields hg).2,
          decode_encodeNat]]
    simp only [List.any_eq_true, decide_eq_true_eq]
    rcases hadj.2 with he | he
    · exact ⟨_, he, rfl⟩
    · exact ⟨_, he, Sym2.eq_swap⟩

-- **Completeness.** A yes-instance has certificate parts that pass the raw check: a GRAPH
-- COLORING certificate, the vertex list of a Hamiltonian cycle, and the endpoint lists. Their
-- lengths are bounded by polynomials in the length of the instance: the vertices are distinct
-- endpoints of entries of the edge list, and every number in the certificate is below the vertex
-- count.
private theorem exists_check {k : ℕ} {x : List Bool}
    (h : threeColorabilityRegularHamiltonianDec k x = true) :
    ∃ c p u v : List Bool, check k x c p u v = true ∧ c.length ≤ 15 * (x.length + 1) ^ 2 ∧
      p.length ≤ 2 * x.length * (2 * x.length + 3) ∧ u.length ≤ x.length * (2 * x.length + 3) ∧
      v.length ≤ x.length * (2 * x.length + 3) := by
  classical
  unfold threeColorabilityRegularHamiltonianDec at h
  obtain ⟨⟨n, E, K⟩, hx⟩ : ∃ i, bitDecode (α := GraphColoringInstance) x = some i := by
    cases hx : bitDecode (α := GraphColoringInstance) x with
    | none =>
      rw [hx] at h
      exact absurd h (by simp)
    | some i => exact ⟨i, rfl⟩
  rw [hx, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hK, hreg, hham⟩, hf⟩ := h
  obtain ⟨hn, hE, hKr⟩ := fields_of_bitDecode hx
  -- The GRAPH COLORING certificate.
  have hgd : GraphColoring.graphColoringDec x = true := by
    unfold GraphColoring.graphColoringDec
    rw [hx, decide_eq_true_eq]
    exact ⟨hw, hf⟩
  obtain ⟨c, hcl, hcc⟩ := (GraphColoring.Verification.graphColoringDec_iff x).1 hgd
  rw [GraphColoring.Verification.eval_witnessBound] at hcl
  -- The endpoints: every one is below `n` and occurs `k` times.
  set L := E.map Prod.fst ++ E.map Prod.snd with hL
  have hends : ∀ a ∈ L, a < n := by
    intro a ha
    simp only [hL, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hcount : ∀ a ∈ L, L.count a = k := fun a ha =>
    (degree_eq_count hw ⟨a, hends a ha⟩).symm.trans (hreg _)
  -- Sizes: every number below `n` has at most `|x| + 1` bits.
  have hsize : ∀ a < n, a.size ≤ x.length + 1 := by
    intro a ha
    have h₁ : n.size ≤ (firstFrame x).length + 1 := by
      rw [← hn, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
    have h₂ := length_frames x
    have h₃ := Nat.size_le_size ha.le
    omega
  have hElen : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hu : (bitEncode (E.map Prod.fst)).length ≤ x.length * (2 * x.length + 3) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (x.length + 1)
      fun a ha => hsize a (hends a (List.mem_append_left _ ha))).trans ?_
    rw [List.length_map]
    exact Nat.mul_le_mul hElen (by omega)
  have hv : (bitEncode (E.map Prod.snd)).length ≤ x.length * (2 * x.length + 3) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (x.length + 1)
      fun a ha => hsize a (hends a (List.mem_append_right _ ha))).trans ?_
    rw [List.length_map]
    exact Nat.mul_le_mul hElen (by omega)
  -- The endpoint part of the check.
  have hfst : all2 (fun _ e a => decide (decodeNat (firstFrame e) = decodeNat a)) []
      (firstFrame (afterFrame x)) (bitEncode (E.map Prod.fst)) = true := by
    rw [all2_decode hE (bitDecode_bitEncode _) (Q := fun e a => decide (e.1 = a))
      fun y z e a hy hz => by rw [Option.some.inj (decode_pair_fields hy).1, Option.some.inj hz]]
    have hz := List.forall₂_iff_zip.mp
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e _ => rfl) :
        List.Forall₂ (fun e a => e.1 = a) E (E.map Prod.fst))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hz.1, fun q hq => hz.2 hq⟩
  have hsnd : all2 (fun _ e b => decide (decodeNat (afterFrame e) = decodeNat b)) []
      (firstFrame (afterFrame x)) (bitEncode (E.map Prod.snd)) = true := by
    rw [all2_decode hE (bitDecode_bitEncode _) (Q := fun e b => decide (e.2 = b))
      fun y z e b hy hz => by rw [Option.some.inj (decode_pair_fields hy).2, Option.some.inj hz]]
    have hz := List.forall₂_iff_zip.mp
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e _ => rfl) :
        List.Forall₂ (fun e b => e.2 = b) E (E.map Prod.snd))
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hz.1, fun q hq => hz.2 hq⟩
  have huv : bitEncode (E.map Prod.fst) ++ bitEncode (E.map Prod.snd) =
      ((L.map encodeNat).map delimit).flatten := by
    change (((E.map Prod.fst).map encodeNat).map delimit).flatten ++
      (((E.map Prod.snd).map encodeNat).map delimit).flatten = _
    rw [hL, List.map_append, List.map_append, List.flatten_append]
  have hcan : allF (fun _ a => !lastF false a) []
      (bitEncode (E.map Prod.fst) ++ bitEncode (E.map Prod.snd)) = true := by
    rw [huv]
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    rw [Cslib.Complexity.Karp.SSVerify.lastF_encodeNat, Bool.not_false]
  have hcnt : ∀ d : Bool, ∀ j, (∀ a ∈ L, (decide (j ≤ k) == d) = true) →
      countCheck d (bitEncode (E.map Prod.fst) ++ bitEncode (E.map Prod.snd))
        (List.replicate j true) = true := by
    intro d j hd
    rw [huv]
    simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_map,
      List.length_replicate]
    rintro _ ⟨a, ha, rfl⟩
    rw [List.count_map_of_injective _ encodeNat Computability.encodingNatBool.encode_injective,
      hcount a ha]
    exact hd a ha
  have hc₁ := hcnt true k fun _ _ => by simp
  have hc₂ := hcnt false (k + 1) fun _ _ => by simp
  by_cases hn1 : n = 1
  · -- A single vertex: no entry fits below `1`, so `k = 0`.
    subst hn1
    have hE0 : E = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
      obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
      omega
    have hk0 : k = 0 := by
      have h0 := hreg ⟨0, Nat.one_pos⟩
      rw [degree_eq_count hw, hE0] at h0
      exact h0.symm
    refine ⟨c, [], _, _, ?_, hcl, by simp, hu, hv⟩
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hcc, hKr.trans hK⟩, hfst⟩, hsnd⟩, hcan⟩, hc₁⟩, hc₂⟩, Or.inl ⟨hn, hk0⟩⟩
  · -- A Hamiltonian cycle.
    obtain ⟨a, w, hp⟩ := hham (by simpa using hn1)
    cases w with
    | nil => exact absurd hp.isCycle.not_nil (by simp)
    | cons hab q =>
      refine ⟨c, bitEncode (q.support.map Fin.val), _, _, ?_, hcl, ?_, hu, hv⟩
      · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨hcc, hKr.trans hK⟩, hfst⟩, hsnd⟩, hcan⟩, hc₁⟩, hc₂⟩,
          Or.inr (cycleCheck_of_isHamiltonianCycle hn hE hab q hp)⟩
      · -- The vertices of the cycle are distinct endpoints of entries of `E`.
        have hsupp : q.support.Nodup := by simpa using hp.isCycle.support_nodup
        have hsub : q.support.map Fin.val ⊆ L := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          -- `z` has a neighbour on the cycle.
          obtain ⟨z', hzz'⟩ : ∃ z', (Graph (n, E, K)).Adj z z' := by
            obtain ⟨x, s, hxs, hzip⟩ := exists_support_zip_adj hab q
            have hl : (x :: s).length ≤ (s ++ [x]).length := by simp
            rw [hxs, ← List.map_fst_zip hl, List.mem_map] at hz
            obtain ⟨r, hr, rfl⟩ := hz
            exact ⟨r.2, hzip r hr⟩
          simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hzz'
          rcases hzz'.2 with he | he
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
        have hlen := ((hsupp.map Fin.val_injective).subperm hsub).length_le
        have hL2 : L.length ≤ 2 * x.length := by
          simp only [hL, List.length_append, List.length_map]
          omega
        refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (x.length + 1)
          fun y hy => ?_).trans ?_
        · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
          exact hsize _ z.isLt
        · exact Nat.mul_le_mul (hlen.trans hL2) (by omega)

/-! ### The check is polynomial-time -/

private theorem polyCheck (k : ℕ) {X C P U V : List Bool → List Bool} (hX : IsPolyTime X)
    (hC : IsPolyTime C) (hP : IsPolyTime P) (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime fun s => check k (X s) (C s) (P s) (U s) (V s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hconst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  -- The test of an entry `e` against a raw pair `t`, read on `delimit t ++ e`.
  have hJoins : IsPolyTime fun s => decide (s(decodeNat (firstFrame (afterFrame s)),
      decodeNat (afterFrame (afterFrame s))) =
        s(decodeNat (firstFrame (firstFrame s)), decodeNat (afterFrame (firstFrame s)))) := by
    have h := combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
    convert h using 2 with s
    simp only [Function.comp_apply, Sym2.eq_iff, Bool.decide_or, Bool.decide_and]
  -- The cycle part.
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hAdj := polyAnyF (P := fun t e => decide (s(decodeNat (firstFrame e),
      decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
    hJoins (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hRot : IsPolyTime fun s => afterFrame (P s) ++ delimit (firstFrame (P s)) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hP.comp hA)
      ((hP.comp hF).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
  have hCycle : IsPolyTime fun s => cycleCheck (firstFrame (X s)) (firstFrame (afterFrame (X s)))
      (P s) := by
    have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt (hconst [false, true]) hN) (polyFrameCountEq hN hP))
      (polyAllF (P := fun M a => decide (decodeNat a < decodeNat M)) (polyNatLt hA hF) hN hP))
      (polyAllF (P := fun _ a => !lastF false a) (polyNotB (hA.comp polyLastF)) (hconst []) hP))
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hP (hconst [true, true])).comp
        (isPolyTime_countCheck false)))
      (polyAll2 (P := fun F a b => anyF (fun t e => decide (s(decodeNat (firstFrame e),
        decodeNat (afterFrame e)) = s(decodeNat (firstFrame t), decodeNat (afterFrame t))))
          (delimit a ++ b) F) hAdj hE hP hRot)
    convert h using 2 with s
    have h2 : decodeNat [false, true] = 2 := rfl
    simp only [cycleCheck, Function.comp_apply, h2]
  -- The whole check.
  have hUV := Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hU hV
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX hC).comp
        GraphColoring.Verification.isPolyTime_gcCheck)
      (polyNatEq ((hX.comp hA).comp hA) (hconst [true, true])))
      (polyAll2 (P := fun _ e a => decide (decodeNat (firstFrame e) = decodeNat a))
        (polyNatEq ((hA.comp hF).comp hF) (hA.comp hA)) (hconst []) hE hU))
      (polyAll2 (P := fun _ e b => decide (decodeNat (afterFrame e) = decodeNat b))
        (polyNatEq ((hA.comp hF).comp hA) (hA.comp hA)) (hconst []) hE hV))
      (polyAllF (P := fun _ a => !lastF false a) (polyNotB (hA.comp polyLastF)) (hconst [])
        hUV))
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hUV
        (hconst (List.replicate k true))).comp (isPolyTime_countCheck true)))
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hUV
        (hconst (List.replicate (k + 1) true))).comp (isPolyTime_countCheck false)))
    (combine Bool.or (combine Bool.and (polyNatEq hN (hconst [true]))
      (polyHead (hconst [decide (k = 0)]))) hCycle)
  convert h using 2 with s
  have h1 : decodeNat [true] = 1 := rfl
  have h3 : decodeNat [true, true] = 3 := rfl
  simp only [check, Function.comp_apply, h1, h3, List.headD_cons]

-- The verifier on pairs of bit strings: the certificate is read as
-- `delimit c ++ delimit p ++ delimit u ++ v`.
private theorem polyVerifier (k : ℕ) : IsPolyTime fun q : List Bool × List Bool =>
    check k q.1 (firstFrame q.2) (firstFrame (afterFrame q.2))
      (firstFrame (afterFrame (afterFrame q.2))) (afterFrame (afterFrame (afterFrame q.2))) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hW := hA.comp hu
  have h := polyCheck k (hF.comp hu) (hW.comp hF) ((hW.comp hA).comp hF)
    (((hW.comp hA).comp hA).comp hF) (((hW.comp hA).comp hA).comp hA)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### Membership in NP -/

-- `_hk` is kept from the wanted statement; the check works for every `k`.
/-- **3-COLORABILITY on `k`-regular Hamiltonian graphs belongs to NP for every fixed `k ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityRegularHamiltonian_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    threeColorabilityRegularHamiltonianDec k ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 81 * (Polynomial.X + 1) ^ 2, _, polyVerifier k, fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨c, p, u, v, hc, hcl, hpl, hul, hvl⟩ := exists_check h
    refine ⟨delimit c ++ (delimit p ++ (delimit u ++ v)), ?_, by simpa using hc⟩
    simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  · rintro ⟨w, -, hw⟩
    exact dec_of_check hw

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
