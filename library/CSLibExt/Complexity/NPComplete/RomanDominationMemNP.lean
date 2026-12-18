/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RomanDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# ROMAN DOMINATION belongs to NP

A certificate for an instance `(n, E, K)` has two parts. The first is a certificate of the sparse
GRAPH COLORING verifier for the instance `(n, E, n)`: ROMAN DOMINATION and GRAPH COLORING define
well-formed edge lists alike, and every graph on `n` vertices is `n`-colorable, so some
certificate of that verifier passes exactly when `(n, E, K)` is well formed. The second is a list
`T` of entries `(v, b, u)`: the vertex `v` has label `2` when `b` is true, and label `0` when `b`
is false, with `u` a neighbor of label `2`; every vertex without an entry has label `1`. The check
`check (n, E, K) T` asks that

* the vertices of the entries increase strictly and stay below `n`;
* for every entry `(v, false, u)`, some entry of label `2` names `u`, and some edge of `E` joins
  `u` and `v`;
* `n + |W| ≤ K + |Z|`, where `|W|` and `|Z|` are the numbers of entries of label `2` and `0`.

The labels then sum to `n + |W| - |Z|` (`sum_labelOf`). A Roman dominating function of weight at
most `K` passes with the entries of the vertices on an edge whose label is `0` or `2`: a vertex on
no edge has label `1` or `2`, and label `1` there keeps the function Roman dominating and its
weight at most `K`. The vertex count and the bound are only compared, never unrolled, so the
certificate stays short when `n` is large and most vertices are isolated.

* `check_sound`, `check_complete`: on a well-formed instance, a passing list gives a Roman
  dominating function of weight at most `K`, and a Roman dominating function of weight at most
  `K` gives a passing list of at most `2 |E|` entries.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The two counts are added to `n` and to `K` by `countOnto`, a binary counter that
  goes up by one at each counted frame.
* `romanDomination_mem_NP`: ROMAN DOMINATION belongs to NP.

The proof is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the raw
check, its reading on decoded data and the proof that it is polynomial-time, the verifier and the
proof that it is polynomial-time, the bound on the length of the certificate and the final
argument follow that module's private `checkRaw_eq`, `polyCheckRaw`, `verify`, `polyVerify`,
`length_encode_pairs_le` and its theorem `conjunctiveBooleanQuery_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Labels of a certificate -/

/-- The certificate: entries `(v, b, u)`. An entry with `b` true gives the vertex `v` label `2`; an
entry with `b` false gives `v` label `0` and names a neighbor `u` of label `2`. -/
private abbrev Certificate := List (ℕ × Bool × ℕ)

/-- The label of the number `v`: `2` when an entry of label `2` names it, else `0` when an entry
names it, else `1`. -/
private def labelOf (T : Certificate) (v : ℕ) : ℕ :=
  if T.any (fun t => decide (t.1 = v) && t.2.1) then 2
  else if T.any (fun t => decide (t.1 = v)) then 0 else 1

private theorem labelOf_le_two (T : Certificate) (v : ℕ) : labelOf T v ≤ 2 := by
  unfold labelOf
  split_ifs <;> omega

private theorem labelOf_of_mem {T : Certificate} (hnd : (T.map (·.1)).Nodup)
    {t : ℕ × Bool × ℕ} (ht : t ∈ T) : labelOf T t.1 = if t.2.1 then 2 else 0 := by
  have huniq : ∀ s ∈ T, s.1 = t.1 → s = t := fun s hs h =>
    List.inj_on_of_nodup_map hnd hs ht h
  have h2 : (T.any fun s => decide (s.1 = t.1)) = true := List.any_eq_true.2 ⟨t, ht, by simp⟩
  unfold labelOf
  cases hb : t.2.1 with
  | true =>
    have h1 : (T.any fun s => decide (s.1 = t.1) && s.2.1) = true :=
      List.any_eq_true.2 ⟨t, ht, by simp [hb]⟩
    simp [h1]
  | false =>
    have h1 : (T.any fun s => decide (s.1 = t.1) && s.2.1) = false := by
      rw [List.any_eq_false]
      intro s hs hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      rw [huniq s hs hst.1, hb] at hst
      exact Bool.false_ne_true hst.2
    simp [h1, h2]

private theorem labelOf_of_not_mem {T : Certificate} {v : ℕ} (h : ∀ t ∈ T, t.1 ≠ v) :
    labelOf T v = 1 := by
  have h1 : (T.any fun t => decide (t.1 = v) && t.2.1) = false := by
    rw [List.any_eq_false]
    intro t ht
    simp [h t ht]
  have h2 : (T.any fun t => decide (t.1 = v)) = false := by
    rw [List.any_eq_false]
    intro t ht
    simp [h t ht]
  simp [labelOf, h1, h2]

private theorem sum_two_mul (T : Certificate) :
    (T.map fun t => if t.2.1 then 2 else 0).sum = 2 * T.countP (fun t => t.2.1) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    cases h : t.2.1
    · simpa [List.countP_cons, h] using ih
    · simp [h, ih]
      omega

/-- If the listed vertices are distinct and all below `n`, the labels of the vertices below `n`
sum to `n + |W| - |Z|`: a vertex without an entry has label `1`. -/
private theorem sum_labelOf {n : ℕ} {T : Certificate} (hnd : (T.map (·.1)).Nodup)
    (hlt : ∀ t ∈ T, t.1 < n) :
    (∑ v : Fin n, labelOf T v) + T.countP (fun t => !t.2.1) =
      n + T.countP (fun t => t.2.1) := by
  classical
  set S : Finset ℕ := (T.map (·.1)).toFinset with hS
  have hSn : S ⊆ Finset.range n := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact Finset.mem_range.2 (hlt t ht)
  have hcard : S.card = T.length := by
    rw [hS, List.toFinset_card_of_nodup hnd, List.length_map]
  have hout : ∑ v ∈ Finset.range n \ S, labelOf T v = (Finset.range n \ S).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => labelOf_of_not_mem fun t ht htv => ?_
    exact (Finset.mem_sdiff.1 hv).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, htv⟩))
  have hin : ∑ v ∈ S, labelOf T v = 2 * T.countP (fun t => t.2.1) := by
    rw [hS, List.sum_toFinset _ hnd, List.map_map, ← sum_two_mul]
    congr 1
    exact List.map_congr_left fun t ht => labelOf_of_mem hnd ht
  have hle := Finset.card_le_card hSn
  rw [Finset.card_range, hcard] at hle
  have hlen : T.length = T.countP (fun t => t.2.1) + T.countP (fun t => !t.2.1) := by
    simpa using List.length_eq_countP_add_countP (l := T) (fun t : ℕ × Bool × ℕ => t.2.1)
  rw [Fin.sum_univ_eq_sum_range (labelOf T) n, ← Finset.sum_sdiff hSn, hout, hin,
    Finset.card_sdiff_of_subset hSn, Finset.card_range, hcard]
  omega

/-! ### The check on decoded instances -/

-- Glue: the strict-increase check `increasing`, read on raw lists by `increasingRaw` and
-- `increasingRaw_eq`, makes the listed vertices distinct with one comparison of each entry with the
-- next. Sibling membership proofs need the same glue; it is kept private here so that maintainers
-- can fold the copies into one shared lemma later.

/-- The vertices of the entries increase strictly, and the last one is below `n`. -/
private def increasing (n : ℕ) (T : Certificate) : Bool :=
  (T.zip (T.tail ++ [(n, false, 0)])).all fun p => decide (p.1.1 < p.2.1)

private theorem increasing_cons_cons (n : ℕ) (t s : ℕ × Bool × ℕ) (T : Certificate) :
    increasing n (t :: s :: T) = (decide (t.1 < s.1) && increasing n (s :: T)) := by
  simp [increasing]

private theorem increasing_iff {n : ℕ} : ∀ {T : Certificate},
    increasing n T = true ↔ (T.map (·.1)).Pairwise (· < ·) ∧ ∀ t ∈ T, t.1 < n
  | [] => by simp [increasing]
  | [t] => by simp [increasing]
  | t :: s :: T => by
    rw [increasing_cons_cons, Bool.and_eq_true, decide_eq_true_eq, increasing_iff]
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map,
      forall_eq_or_imp, forall_exists_index, and_imp]
    constructor
    · rintro ⟨hts, ⟨hs, hp⟩, hsn, hn⟩
      exact ⟨⟨⟨hts, fun a x hx hxa => hts.trans (hs a x hx hxa)⟩, hs, hp⟩,
        hts.trans hsn, hsn, hn⟩
    · rintro ⟨⟨⟨hts, -⟩, hs, hp⟩, -, hsn, hn⟩
      exact ⟨hts, ⟨hs, hp⟩, hsn, hn⟩

/-- The entry `t = (v, b, u)` has label `2`, or some entry of label `2` names `u` and some edge of
`E` joins `u` and `v`. -/
private def entryOk (E : List (ℕ × ℕ)) (T : Certificate) (t : ℕ × Bool × ℕ) : Bool :=
  t.2.1 || ((T.any fun s => decide (s.1 = t.2.2) && s.2.1) &&
    E.any fun e => (decide (e.1 = t.2.2) && decide (e.2 = t.1)) ||
      (decide (e.1 = t.1) && decide (e.2 = t.2.2)))

/-- The check of a certificate against a decoded instance `(n, E, K)`: increasing vertices below
`n`, entries that pass `entryOk`, and `n + |W| ≤ K + |Z|` for the numbers `|W|` and `|Z|` of
entries of label `2` and `0`. -/
private def check (i : RomanDominationInstance) (T : Certificate) : Bool :=
  increasing i.1 T && T.all (entryOk i.2.1 T) &&
    decide (i.1 + T.countP (fun t => t.2.1) ≤ i.2.2 + T.countP (fun t => !t.2.1))

-- Mathlib's `SimpleGraph.fromRel_adj`, written for this module's `Graph`.
private theorem adj_iff {n K : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  Iff.rfl

/-- **Soundness.** On a well-formed instance, a passing certificate gives a Roman dominating
function of weight at most `K`: the labels `labelOf T`. -/
private theorem check_sound {i : RomanDominationInstance} {T : Certificate} (hw : WellFormed i)
    (h : check i T = true) : RomanDominationFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hinc, hent⟩, hcnt⟩ := h
  obtain ⟨hsort, hlt⟩ := increasing_iff.1 hinc
  have hnd : (T.map (·.1)).Nodup := hsort.imp fun h => Nat.ne_of_lt h
  refine ⟨fun v => labelOf T v.val, fun v => labelOf_le_two T v.val, fun v hv => ?_, ?_⟩
  · -- `v` has an entry `s` of label `0`, whose neighbor `u` has label `2`.
    dsimp only at hv
    unfold labelOf at hv
    split_ifs at hv with h1 h2
    obtain ⟨s, hs, hsv⟩ := List.any_eq_true.1 h2
    rw [decide_eq_true_eq] at hsv
    have hs2 : s.2.1 = false := by
      cases hb : s.2.1
      · rfl
      · exact absurd (List.any_eq_true.2 ⟨s, hs, by simp [hsv, hb]⟩) h1
    have he := hent s hs
    simp only [entryOk, hs2, Bool.false_or, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at he
    obtain ⟨⟨r, hr, hru, hr2⟩, e, heE, hj⟩ := he
    have hun : s.2.2 < n := hru ▸ hlt r hr
    have hne := (hw.2 e heE).2.2.1
    refine ⟨⟨s.2.2, hun⟩, adj_iff.2 ⟨fun huv => ?_, ?_⟩, ?_⟩
    · have huv' : s.2.2 = v.val := congrArg Fin.val huv
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hne (by rw [h₁, h₂, huv', hsv])
      · exact hne (by rw [h₁, h₂, huv', hsv])
    · rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · left
        have he' : e = (s.2.2, v.val) := Prod.ext h₁ (h₂.trans hsv)
        exact he' ▸ heE
      · right
        have he' : e = (v.val, s.2.2) := Prod.ext (h₁.trans hsv) h₂
        exact he' ▸ heE
    · have hl := labelOf_of_mem hnd hr
      simp only [hr2, hru, ↓reduceIte] at hl
      exact hl
  · have hs := sum_labelOf hnd hlt
    change ∑ v : Fin n, labelOf T v.val ≤ K
    omega

/-- **Completeness.** On a well-formed instance, a Roman dominating function `g` of weight at
most `K` gives a passing list: the entries of the vertices on an edge whose label under `g` is `0`
or `2`, an entry of label `0` naming a neighbor of label `2`. -/
private theorem check_complete {i : RomanDominationInstance} (hw : WellFormed i)
    (hf : RomanDominationFeasible i) :
    ∃ T : Certificate, check i T = true ∧ T.length ≤ 2 * i.2.1.length ∧
      ∀ t ∈ T, t.1.size ≤ i.1.size ∧ t.2.2.size ≤ i.1.size := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨g, hg2, hg0, hgK⟩ := hf
  -- The label of a number: `g` below `n`, and `1` from `n` on.
  let g' : ℕ → ℕ := fun v => if h : v < n then g ⟨v, h⟩ else 1
  have hg' : ∀ v : Fin n, g' v.val = g v := fun v => by simp [g', v.isLt]
  -- The endpoints of the edges.
  let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
  have hends : ∀ u v : Fin n, (Graph (n, E, K)).Adj u v → u.val ∈ ends ∧ v.val ∈ ends := by
    intro u v huv
    obtain ⟨-, he | he⟩ := adj_iff.1 huv
    · exact ⟨List.mem_flatMap.2 ⟨_, he, by simp⟩, List.mem_flatMap.2 ⟨_, he, by simp⟩⟩
    · exact ⟨List.mem_flatMap.2 ⟨_, he, by simp⟩, List.mem_flatMap.2 ⟨_, he, by simp⟩⟩
  -- A neighbor of label `2`, when there is one.
  let wit : ℕ → ℕ := fun v =>
    if h : ∃ u : Fin n, ∃ hv : v < n, (Graph (n, E, K)).Adj u ⟨v, hv⟩ ∧ g u = 2 then
      h.choose.val else 0
  have hwit_lt : ∀ v, wit v < n ∨ wit v = 0 := by
    intro v
    simp only [wit]
    split
    · exact Or.inl (Fin.isLt _)
    · exact Or.inr rfl
  let vs : List ℕ := (List.range n).filter fun v => decide (v ∈ ends) && decide (g' v ≠ 1)
  have hmem : ∀ v, v ∈ vs ↔ v < n ∧ v ∈ ends ∧ g' v ≠ 1 := by
    intro v
    simp [vs, List.mem_filter, List.mem_range]
  have hsorted : vs.Pairwise (· < ·) := (List.pairwise_lt_range (n := n)).filter _
  let T : Certificate := vs.map fun v => (v, decide (g' v = 2), wit v)
  have hTvs : T.map (·.1) = vs := by simp [T, Function.comp_def]
  have hmemT : ∀ t ∈ T, t.1 ∈ vs ∧ t = (t.1, decide (g' t.1 = 2), wit t.1) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact ⟨hv, rfl⟩
  have hnd : (T.map (·.1)).Nodup := hTvs ▸ hsorted.imp fun h => Nat.ne_of_lt h
  have hlt : ∀ t ∈ T, t.1 < n := fun t ht => ((hmem _).1 (hmemT t ht).1).1
  refine ⟨T, ?_, ?_, fun t ht => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨increasing_iff.2 ⟨hTvs ▸ hsorted, hlt⟩, fun t ht => ?_⟩, ?_⟩
    · -- An entry of label `0` names a neighbor of label `2`.
      obtain ⟨hv, het⟩ := hmemT t ht
      obtain ⟨hvn, -, hv1⟩ := (hmem _).1 hv
      rw [het]
      simp only [entryOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true]
      by_cases h2 : g' t.1 = 2
      · exact Or.inl h2
      right
      have hg0' : g ⟨t.1, hvn⟩ = 0 := by
        have h := hg2 ⟨t.1, hvn⟩
        rw [← hg' ⟨t.1, hvn⟩] at h ⊢
        dsimp only at h ⊢
        omega
      have hex : ∃ u : Fin n, ∃ hv : t.1 < n, (Graph (n, E, K)).Adj u ⟨t.1, hv⟩ ∧ g u = 2 := by
        obtain ⟨u, hu, hu2⟩ := hg0 ⟨t.1, hvn⟩ hg0'
        exact ⟨u, hvn, hu, hu2⟩
      have hw' : wit t.1 = hex.choose.val := dite_eq_left hex
      obtain ⟨hvn', hadj, hu2⟩ := hex.choose_spec
      rw [hw']
      refine ⟨⟨(hex.choose.val, decide (g' hex.choose.val = 2), wit hex.choose.val), ?_, rfl,
        decide_eq_true (by rw [hg']; exact hu2)⟩, ?_⟩
      · refine List.mem_map.2 ⟨hex.choose.val, (hmem _).2 ⟨hex.choose.isLt,
          (hends _ _ hadj).1, by rw [hg', hu2]; omega⟩, rfl⟩
      · obtain ⟨-, he | he⟩ := adj_iff.1 hadj
        · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
    · -- The labels of `T` lie below `g`, whose weight is at most `K`.
      show n + T.countP (fun t => t.2.1) ≤ K + T.countP (fun t => !t.2.1)
      have hgK' : ∑ v : Fin n, g v ≤ K := hgK
      have hs := sum_labelOf hnd hlt
      have hle : ∑ v : Fin n, labelOf T v ≤ ∑ v : Fin n, g v := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : v.val ∈ vs
        · have ht : (v.val, decide (g' v.val = 2), wit v.val) ∈ T := List.mem_map.2 ⟨_, hv, rfl⟩
          have hl := labelOf_of_mem hnd ht
          dsimp only at hl
          rw [hl, hg']
          split_ifs with h <;> simp_all
        · rw [labelOf_of_not_mem (v := v.val) fun t ht htv => hv (htv ▸ (hmemT t ht).1)]
          by_contra hg
          have hg0' : g v = 0 := by omega
          obtain ⟨u, hu, -⟩ := hg0 v hg0'
          exact hv ((hmem _).2 ⟨v.isLt, (hends _ _ hu).2, by rw [hg', hg0']; omega⟩)
      omega
  · -- At most one entry for each endpoint of an edge.
    have hvs : vs.length ≤ ends.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (hsorted.imp fun h => Nat.ne_of_lt h)]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.2 ((hmem v).1 (List.mem_toFinset.1 hv)).2.1
    have hends_len : ends.length = 2 * E.length := by
      simp [ends, List.length_flatMap, Nat.mul_comm]
    have := List.toFinset_card_le ends
    simp only [T, List.length_map]
    omega
  · obtain ⟨hv, het⟩ := hmemT t ht
    refine ⟨Nat.size_le_size (hlt t ht).le, ?_⟩
    rw [het]
    rcases hwit_lt t.1 with h | h
    · exact Nat.size_le_size h.le
    · simp [h]

/-! ### Counting frames onto a binary numeral -/

-- Glue: a binary counter that goes up by one, with the least-significant-bit-first increment
-- `incBits`, at each counted frame of a raw list, so that a number of entries can be added to a
-- number given in binary. Sibling membership proofs that compare counts of entries with numbers
-- given in binary need the same glue; it is kept private here so that maintainers can fold the
-- copies into one shared lemma later.
-- The counter (`countStep`, `countStep_iterate`, `length_countStep`, `polyCountStep`,
-- `countOnto`, `countOnto_eq` and `polyCountOnto`) follows, declaration for declaration, the
-- private walk of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop` (`stepW`,
-- `stepW_iterate`, `length_stepW`, `polyStepW`, `walk`, `walk_frames` and `polyWalk`), which
-- counts a binary index down by one at each frame. Its design, a state `delimit L ++ c` iterated
-- until `L` runs out, follows the private binary counter of
-- `CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesHardness`
-- (`cscan_cons`, `cscan_iter`).

-- The bound of the private `incBits_length` of
-- `CSLibExt.Complexity.NPComplete.EnsembleComputation.Membership`.
private theorem length_incBits : ∀ l : List Bool, (incBits l).length ≤ l.length + 1
  | [] => le_rfl
  | true :: r => by simpa [incBits] using length_incBits r
  | false :: r => by simp [incBits]

-- `incBits` as a finite-state scan whose state is the carry, as the private `scan_k` of
-- `CSLibExt.Complexity.NPComplete.DeterministicMechanismDesignDominantStrategiesHardness` writes
-- it too.
private theorem scan_incr_false (l : List Bool) :
    scan (fun (c b : Bool) => (c && b, [c != b])) (fun c => if c then [true] else []) false l =
      l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, ih]

private theorem polyIncBits : IsPolyTime incBits := by
  have he : incBits =
      scan (fun (c b : Bool) => (c && b, [c != b])) (fun c => if c then [true] else []) true := by
    funext l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [incBits, scan, ih, scan_incr_false]
  rw [he]
  exact polyScan _ _ _

/-- One step of the counter on the state `delimit L ++ c`: the first frame of `L` leaves `L`, and
when that frame passes the test `keep`, `c` becomes `incBits c`, which is `encodeNat (m + 1)` for
`c = encodeNat m`. A state with `L` empty stays as it is. -/
private def countStep (keep : List Bool → Bool) (s : List Bool) : List Bool :=
  if (firstFrame s).isEmpty then delimit (firstFrame s) ++ afterFrame s
  else delimit (afterFrame (firstFrame s)) ++
    (if keep (firstFrame (firstFrame s)) then incBits (afterFrame s) else afterFrame s)

private theorem countStep_iterate (keep : List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (m : ℕ), bs.length ≤ k →
      (countStep keep)^[k] (delimit (bs.map delimit).flatten ++ encodeNat m) =
        delimit [] ++ encodeNat (m + bs.countP keep) := by
  intro k
  induction k with
  | zero =>
    intro bs m h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp
  | succ k ih =>
    intro bs m h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hs : countStep keep (delimit (([] : List (List Bool)).map delimit).flatten ++
          encodeNat m) = delimit (([] : List (List Bool)).map delimit).flatten ++ encodeNat m := by
        simp [countStep]
      rw [hs, ih [] m (by simp)]
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hs : countStep keep (delimit ((b :: bs).map delimit).flatten ++ encodeNat m) =
          delimit (bs.map delimit).flatten ++
            encodeNat (m + if keep b then 1 else 0) := by
        simp only [countStep, List.map_cons, List.flatten_cons, firstFrame_delimit,
          afterFrame_delimit, hne, Bool.false_eq_true, ite_false]
        split <;> simp [incBits_encodeNat]
      rw [hs, ih bs _ (by simp at h; omega), List.countP_cons]
      congr 2
      omega

private theorem length_countStep (keep : List Bool → Bool) (s : List Bool) :
    (countStep keep s).length ≤ s.length + 2 := by
  have h₁ := length_frames s
  have h₂ := length_afterFrame_le (firstFrame s)
  have h₃ := length_incBits (afterFrame s)
  unfold countStep
  split
  · simp only [List.length_append, length_delimit]
    omega
  · split <;> simp only [List.length_append, length_delimit] <;> omega

private theorem polyCountStep {keep : List Bool → Bool} (hkeep : IsPolyTime keep) :
    IsPolyTime (countStep keep) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (hF.comp polyIsEmpty) (polyPack hF hA)
    (polyPack (hF.comp hA) (polyIte ((hF.comp hF).comp hkeep) (hA.comp polyIncBits) hA))

/-- The binary counter: on a sequence `L` of frames and a raw numeral `c`, the canonical numeral
of the value of `c` plus the number of frames of `L` that pass the test `keep`. -/
private def countOnto (keep : List Bool → Bool) (L c : List Bool) : List Bool :=
  let t := delimit L ++ Cslib.Complexity.FramedCNF.normalizeNat c
  afterFrame ((countStep keep)^[(bitEncode t).length + 1] t)

private theorem countOnto_eq (keep : List Bool → Bool) {L : List Bool} {bs : List (List Bool)}
    (hL : undelimitBlocks L = some bs) (c : List Bool) :
    countOnto keep L c = encodeNat (decodeNat c + bs.countP keep) := by
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hL
  have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hL
  simp only [countOnto]
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  generalize hk : (bitEncode (delimit L ++ encodeNat (decodeNat c))).length + 1 = k
  have hbk : bs.length ≤ k := by
    rw [← hk, length_bitEncode_bits]
    simp only [List.length_append, length_delimit]
    omega
  rw [ex, countStep_iterate keep k bs _ hbk, afterFrame_delimit]

private theorem polyCountOnto {keep : List Bool → Bool} (hkeep : IsPolyTime keep)
    {L c : List Bool → List Bool} (hL : IsPolyTime L) (hc : IsPolyTime c) :
    IsPolyTime fun s => countOnto keep (L s) (c s) := by
  have hinit := polyPack hL
    (hc.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
  have hiter := IsPolyTime.iterate (polyCountStep hkeep) 6 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_countStep keep t
    omega)
  exact (hinit.comp hiter).comp polyAfterFrame

/-! ### The check on raw bit strings -/

/-- The label bit `b` of a raw entry `delimit v ++ delimit [b] ++ u`. -/
private def twoRaw (t : List Bool) : Bool := (firstFrame (afterFrame t)).headD false

/-- The vertex of the raw entry `t` is below the vertex of the raw entry `t'` (the first argument
is unused). -/
private def ltRaw (_ t t' : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) < decodeNat (firstFrame t'))

/-- `increasing` on the raw list `L` of entries, with `N` the raw vertex count: each entry against
the next one, and the last one against the entry `(n, false, 0)`. -/
private def increasingRaw (N L : List Bool) : Bool :=
  L.isEmpty || all2 ltRaw [] L (afterFrame L ++ delimit (delimit N ++ delimit [false]))

/-- An entry `s` of label `2` that names `u`, read on `delimit u ++ s`. -/
private def twoAtRaw (u s : List Bool) : Bool :=
  decide (decodeNat (firstFrame s) = decodeNat u) && twoRaw s

/-- An edge `e` that joins `u` and `v`, read on `delimit (delimit u ++ v) ++ e`. -/
private def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- `entryOk` for the raw entry `t`, read on `delimit (delimit E ++ L) ++ t`. -/
private def entryOkRaw (c t : List Bool) : Bool :=
  twoRaw t || (anyF twoAtRaw (afterFrame (afterFrame t)) (afterFrame c) &&
    anyF joinsRaw (delimit (afterFrame (afterFrame t)) ++ firstFrame t) (firstFrame c))

/-- `check` on a raw instance `x = delimit N ++ delimit E ++ K` and a raw list `L` of entries. -/
private def checkRaw (x L : List Bool) : Bool :=
  increasingRaw (firstFrame x) L &&
    allF entryOkRaw (delimit (firstFrame (afterFrame x)) ++ L) L &&
    !decide (decodeNat (countOnto (fun t => !twoRaw t) L (afterFrame (afterFrame x))) <
      decodeNat (countOnto twoRaw L (firstFrame x)))

/-! ### The raw check reads the decoded check -/

-- Glue: `blocks_of_decode`, `decode_frames`, `countP_of_forall₂` and `decodeNat_of_decode` read
-- decoded lists frame by frame. Sibling membership proofs need the same glue; it is kept private
-- here so that maintainers can fold the copies into one shared lemma later.

-- A copy of the private `blocks_of_decode` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem countP_of_forall₂ {α : Type} {R : List Bool → α → Prop}
    {keep : List Bool → Bool} {q : α → Bool} (hq : ∀ b a, R b a → keep b = q a) :
    ∀ {bs : List (List Bool)} {as : List α}, List.Forall₂ R bs as →
      bs.countP keep = as.countP q
  | _, _, .nil => rfl
  | _, _, .cons hba h => by
    simp only [List.countP_cons, hq _ _ hba, countP_of_forall₂ hq h]

-- The private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_of_decode {p : List Bool} {m : ℕ} (h : bitDecode (α := ℕ) p = some m) :
    decodeNat p = m :=
  Option.some.inj h

/-- The fields of a raw entry that decodes as `(v, b, u)`. -/
private theorem entry_fields {t : List Bool} {v u : ℕ} {b : Bool}
    (h : bitDecode t = some (v, b, u)) :
    decodeNat (firstFrame t) = v ∧ twoRaw t = b ∧ decodeNat (afterFrame (afterFrame t)) = u := by
  obtain ⟨hv, hbu⟩ := decode_pair_fields h
  obtain ⟨hb, hu⟩ := decode_pair_fields hbu
  exact ⟨decodeNat_of_decode hv, by simp [twoRaw, bool_eq_of_decode hb], decodeNat_of_decode hu⟩

private theorem increasingRaw_eq {N L : List Bool} {T : Certificate}
    (hL : bitDecode L = some T) : increasingRaw N L = increasing (decodeNat N) T := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hL
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases hf with
  | nil =>
    subst ex
    simp [increasingRaw, increasing]
  | @cons b t bs' ts hbt hf' =>
    have hS : bitDecode (α := ℕ × Bool × ℕ) (delimit N ++ delimit [false]) =
        some (decodeNat N, false, 0) := by
      have h2 : bitDecode (α := Bool × ℕ) (delimit [false]) = some (false, 0) := rfl
      rw [bitDecode_prod_eq, undelimit_delimit]
      simp [h2]
      rfl
    have hys : bitDecode (α := Certificate)
        (afterFrame L ++ delimit (delimit N ++ delimit [false])) =
          some (ts ++ [(decodeNat N, false, 0)]) := by
      have he : afterFrame L ++ delimit (delimit N ++ delimit [false]) =
          ((bs' ++ [delimit N ++ delimit [false]]).map delimit).flatten := by
        rw [ex]
        simp
      rw [he]
      exact decode_frames (List.rel_append hf' (List.Forall₂.cons hS List.Forall₂.nil))
    have hne : L.isEmpty = false := by
      rw [ex]
      cases b <;> simp [delimit]
    rw [increasingRaw, hne, Bool.false_or,
      all2_decode (Q := fun a c => decide (a.1 < c.1)) hL hys fun x y a c hx hy => by
        obtain ⟨a₁, a₂, a₃⟩ := a
        obtain ⟨c₁, c₂, c₃⟩ := c
        rw [ltRaw, (entry_fields hx).1, (entry_fields hy).1]]
    simp [increasing]

private theorem entryOkRaw_eq {Ew Lw tw : List Bool} {E : List (ℕ × ℕ)} {T : Certificate}
    {t : ℕ × Bool × ℕ} (hE : bitDecode Ew = some E) (hL : bitDecode Lw = some T)
    (ht : bitDecode tw = some t) :
    entryOkRaw (delimit Ew ++ Lw) tw = entryOk E T t := by
  obtain ⟨v, b, u⟩ := t
  obtain ⟨hv, hb, hu⟩ := entry_fields ht
  simp only [entryOkRaw, entryOk, firstFrame_delimit, afterFrame_delimit, hb]
  congr 2
  · refine anyF_decode hL fun s r hs => ?_
    obtain ⟨r₁, r₂, r₃⟩ := r
    obtain ⟨hs₁, hs₂, -⟩ := entry_fields hs
    simp only [twoAtRaw, hs₁, hs₂, hu]
  · refine anyF_decode hE fun e p he => ?_
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_of_decode he₁,
      decodeNat_of_decode he₂, hu, hv]

/-- On a decoded instance and a decoded certificate, the raw check is the check. -/
private theorem checkRaw_eq {x L : List Bool} {i : RomanDominationInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hL : bitDecode L = some T) : checkRaw x L = check i T := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hN, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hL
  have hW : bs.countP twoRaw = T.countP fun t => t.2.1 :=
    countP_of_forall₂ (keep := twoRaw) (q := fun t => t.2.1) (fun b a hba => by
      obtain ⟨a₁, a₂, a₃⟩ := a
      exact (entry_fields hba).2.1) hf
  have hZ : bs.countP (fun t => !twoRaw t) = T.countP fun t => !t.2.1 :=
    countP_of_forall₂ (keep := fun t => !twoRaw t) (q := fun t => !t.2.1) (fun b a hba => by
      obtain ⟨a₁, a₂, a₃⟩ := a
      simp only [(entry_fields hba).2.1]) hf
  simp only [checkRaw, check]
  rw [increasingRaw_eq hL, decodeNat_of_decode hN,
    allF_decode hL fun t a ht => entryOkRaw_eq hE hL ht, countOnto_eq _ hb, countOnto_eq _ hb,
    decode_encodeNat, decode_encodeNat, decodeNat_of_decode hN, decodeNat_of_decode hK, hW, hZ]
  congr 1
  rw [← decide_not]
  exact decide_eq_decide.2 Nat.not_lt

/-! ### The raw check is polynomial-time -/

private theorem polyTwoRaw : IsPolyTime twoRaw := polyHead (polyAfterFrame.comp polyFirstFrame)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hInc : IsPolyTime fun s => increasingRaw (firstFrame (X s)) (W s) :=
    combine Bool.or (hW.comp polyIsEmpty)
      (polyAll2 hLt (polyConst []) hW (polyAppend (hW.comp hA)
        ((polyPack hN (polyConst (delimit [false]))).comp polyDelimit)))
  have hTwoAt : IsPolyTime fun s => twoAtRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) hF) (hA.comp polyTwoRaw)
  have hJoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hu := (hA.comp hA).comp hA
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (hA.comp polyTwoRaw)
      (combine Bool.and (polyAnyF hTwoAt hu (hF.comp hA))
        (polyAnyF hJoins (polyPack hu (hA.comp hF)) (hF.comp hF)))
  have hCnt := polyNotB (polyNatLt (polyCountOnto (polyNotB polyTwoRaw) hW hK)
    (polyCountOnto polyTwoRaw hW hN))
  exact combine Bool.and (combine Bool.and hInc (polyAllF hEntry (polyPack hE hW) hW)) hCnt

/-! ### Well-formedness through GRAPH COLORING -/

-- Glue that delegates well-formedness to the sparse GRAPH COLORING verifier: the raw instance
-- `(n, E, K)` goes to the instance `(n, E, n)`, which GRAPH COLORING accepts exactly when
-- `(n, E, K)` is well formed, since ROMAN DOMINATION and GRAPH COLORING define well-formed edge
-- lists alike and every graph on `n` vertices is `n`-colorable. Sibling membership proofs for
-- problems on graphs given as `(n, E, K)` need the same glue; it is kept private here so that
-- maintainers can fold the copies into one shared lemma later.

/-- The instance `(n, E, n)` of GRAPH COLORING, written on the raw instance `(n, E, K)`. -/
private def toColoring (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyToColoring : IsPolyTime toColoring :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem length_toColoring_le (x : List Bool) :
    (toColoring x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [toColoring, List.length_append, length_delimit]
  omega

private theorem decode_toColoring {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : RomanDominationInstance)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (toColoring x) = some (n, E, n) := by
  obtain ⟨hn, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hEK
  rw [toColoring, bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, hn]
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp [hE, hn]

private theorem graphColoringDec_toColoring {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : RomanDominationInstance)) :
    GraphColoring.graphColoringDec (toColoring x) = true ↔ WellFormed (n, E, K) := by
  simp only [GraphColoring.graphColoringDec, decode_toColoring hx, decide_eq_true_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hc := (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  rwa [Fintype.card_fin] at hc

private theorem wellFormed_of_gcCheck {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, E, K) : RomanDominationInstance))
    (h : GraphColoring.Verification.gcCheck (toColoring x) w = true) : WellFormed (n, E, K) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [decode_toColoring hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hw] at h
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

/-- The verifier on an encoded instance `x` and a certificate `w = delimit w₁ ++ w₂`: `x` decodes,
`w₂` decodes as a certificate, `w₁` passes the GRAPH COLORING check of `(n, E, n)`, and `w₂` passes
the raw check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := RomanDominationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (toColoring q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable RomanDominationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyToColoring) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ (hW.comp polyAfterFrame))) hgc)
    (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Glue: a bound on the length of an encoded list of entries. Sibling membership proofs need the
-- same glue; it is kept private here so that maintainers can fold the copies into one shared lemma
-- later.
private theorem length_encode_certificate_le (T : Certificate) (M : ℕ)
    (h : ∀ t ∈ T, t.1.size ≤ M ∧ t.2.2.size ≤ M) :
    (bitEncode T).length ≤ T.length * (6 * M + 9) := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons t T ih =>
    have ht := h t (List.mem_cons_self ..)
    have hT := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (delimit (encodeNat t.1) ++ (delimit [t.2.1] ++ encodeNat t.2.2)) ++
      bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.add_mul]
    omega

/-- **ROMAN DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem romanDomination_mem_NP :
    romanDominationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RomanDominationInstance) x with
  | none => simp [romanDominationDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [romanDominationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp
        ((graphColoringDec_toColoring hx).mpr hw)
      obtain ⟨T, hT, hlen, hsize⟩ := check_complete hw hf
      dsimp only at hlen hsize
      refine ⟨delimit w₁ ++ bitEncode T, ?_, ?_⟩
      · rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hn : n.size ≤ x.length + 1 := by
          obtain ⟨hn, -⟩ := decode_pair_fields hx
          have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
          rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
            MetaMathlibExt.BinaryNatEncoding.length_encodeNat, decodeNat_of_decode hn] at h₁
          have h₂ := length_frames x
          omega
        have hc := length_encode_certificate_le T n.size hsize
        have hl := length_toColoring_le x
        have hEx : E.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
        have h₃ : T.length * (6 * n.size + 9) ≤ 2 * x.length * (6 * (x.length + 1) + 9) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h₄ : w₁.length ≤ 15 * (2 * x.length + 3) ^ 2 :=
          hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, firstFrame_delimit,
          bitDecode_bitEncode, hc₁, checkRaw_eq hx (bitDecode_bitEncode _), hT, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hD⟩, hc⟩, hdc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hD
      have hw := wellFormed_of_gcCheck hx hc
      exact ⟨hw, check_sound hw (by rwa [checkRaw_eq hx hT] at hdc)⟩

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
