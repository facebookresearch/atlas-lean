/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KStackerCraneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cyclic
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Data.List.FirstMarkedSplit
import Mathlib.Data.Fintype.Card

/-!
# K-STACKER CRANE belongs to NP

Neither the binary number of cranes nor the cost bound limits the size of an explicit solution
polynomially. Keep only cycles needed to cover directed edges, and shorten the connectors between
first visits to moves, even when their cost is zero. The verifier checks at most `k` cycles;
empty cycles supply the rest. It reads each traversal as an oriented triple with the cost of the
remaining walk, including that traversal. On replay, the first occurrence of a triple in the move
list takes priority, so a directed edge is served even when an undirected edge offers the same
traversal. The well-formedness check rules out duplicate directed endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open StackerCrane (moves StackerCraneInstance)
open Cslib.Algorithms.Lean.StackerCrane
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumWeightConnectedSubgraph (polyNatAdd frames_of_decode size_decodeNat_le
  length_encode_list_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × Edge
private abbrev Route := List Row
private abbrev Certificate := List Route
private abbrev Bits := List Bool

/-! ### Short witnesses in the original move model -/

private theorem cycle_iff {i : StackerCraneInstance} {s : ℕ} {c : List (Id (moves i))} :
    IsCycleAt i s c ↔ Walk (moves i) s s c := by
  constructor
  · rintro ⟨h, start⟩
    obtain ⟨v, hv⟩ := (closed_iff_mod (moves i) c).2 h
    cases c with
    | nil => rfl
    | cons e c =>
      have he : v = s := (List.cons.inj hv).1.trans (start (by simp))
      exact he ▸ hv
  · intro h
    refine ⟨(closed_iff_mod (moves i) c).1 ⟨s, h⟩, ?_⟩
    cases c with
    | nil => simp
    | cons e c => exact fun _ => (List.cons.inj h).1.symm

-- Mark one occurrence per required move; only unmarked stretches are shortened.
private theorem short_walk {M : Catalog} {s t : ℕ} {c : List (Id M)} (S : Finset (Id M))
    (h : Walk M s t c) (cov : Covers S c) :
    ∃ d, Walk M s t d ∧ Covers S d ∧ charge M d ≤ charge M c ∧
      d.length ≤ S.card * (M.length + 1) + M.length := by
  induction S using Finset.strongInductionOn generalizing s c with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨e, he, p, q, rfl, -, rest⟩ := List.exists_first_mark_split c ne cov
      obtain ⟨v, hp, hq⟩ := (walk_append _ _).mp h
      obtain ⟨a, ha, nd, ca⟩ := shorten hp
      obtain ⟨b, hb, cb, cost, len⟩ := ih _ (Finset.erase_ssubset he)
        (s := dst M e) (c := q) (List.cons.inj hq).2 rest
      refine ⟨a ++ e :: b, (walk_append _ _).mpr ⟨v, ha,
        congrArg₂ List.cons (List.cons.inj hq).1 hb⟩, ?_, ?_, ?_⟩
      · intro j hj
        apply List.mem_append_right
        by_cases eq : j = e
        · simp [eq]
        · exact .tail _ (cb j (Finset.mem_erase.mpr ⟨eq, hj⟩))
      · rw [charge_append, charge_append]
        exact Nat.add_le_add ca (Nat.add_le_add_left cost _)
      · have la : a.length ≤ M.length := by
          simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using nd.length_le_card
        rw [← Finset.card_erase_add_one he, Nat.add_mul, one_mul, List.length_append,
          List.length_cons]
        omega
    · obtain ⟨d, hd, nd, le⟩ := shorten h
      have ld : d.length ≤ M.length := by
        simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using nd.length_le_card
      exact ⟨d, hd, fun j hj => (ne ⟨j, hj⟩).elim, le, by omega⟩

-- Keep a cycle only if it covers a move still needed.
private theorem select_cycles {M : Catalog} (cs : List (List (Id M))) (S : Finset (Id M))
    (h : ∀ e ∈ S, ∃ c ∈ cs, e ∈ c) :
    ∃ ds : List (List (Id M)), ds.Sublist cs ∧ ds.length ≤ S.card ∧ ∀ e ∈ S, ∃ c ∈ ds, e ∈ c := by
  induction cs generalizing S with
  | nil => exact ⟨[], .refl _, Nat.zero_le _, h⟩
  | cons c cs ih =>
    by_cases hit : ∃ e ∈ S, e ∈ c
    · let T := S.filter fun e => e ∉ c
      obtain ⟨ds, sub, len, cov⟩ := ih T fun e he => by
        obtain ⟨hs, hn⟩ := Finset.mem_filter.mp he
        obtain ⟨d, hd, m⟩ := h e hs
        exact ⟨d, (List.mem_cons.mp hd).resolve_left (fun eq => hn (eq ▸ m)), m⟩
      refine ⟨c :: ds, sub.cons_cons _, ?_, ?_⟩
      · obtain ⟨e, he, m⟩ := hit
        have lt : T ⊂ S := ⟨Finset.filter_subset _ _, fun hs => (Finset.mem_filter.mp (hs he)).2 m⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt len (Finset.card_lt_card lt))
      · intro e he
        by_cases m : e ∈ c
        · exact ⟨_, .head _, m⟩
        obtain ⟨d, hd, hd'⟩ := cov e (Finset.mem_filter.mpr ⟨he, m⟩)
        exact ⟨d, .tail _ hd, hd'⟩
    · obtain ⟨ds, sub, rest⟩ := ih S fun e he => by
        obtain ⟨d, hd, m⟩ := h e he
        exact ⟨d, (List.mem_cons.mp hd).resolve_left (fun eq => hit ⟨e, he, eq ▸ m⟩), m⟩
      exact ⟨ds, sub.cons _, rest⟩

private def small (n : ℕ) := n * (n + 1) + n

private theorem bounded {i : KStackerCraneInstance} (hf : KStackerCraneFeasible i) :
    ∃ cs : List (List (Id (moves i.1))), cs.length ≤ i.2.2 ∧ cs.length ≤ (moves i.1).length ∧
      (∀ c ∈ cs, Walk (moves i.1) i.2.1 i.2.1 c ∧ charge (moves i.1) c ≤ i.1.2.2.2 ∧
        c.length ≤ small (moves i.1).length) ∧
      ∀ a : Id (moves i.1), a.val < i.1.2.1.length → ∃ c ∈ cs, a ∈ c := by
  classical
  obtain ⟨cs, hk, ok, cov⟩ := hf
  let M := moves i.1
  let S := Finset.univ.filter fun e : Id M => e.val < i.1.2.1.length
  obtain ⟨ds, sub, len, full⟩ := select_cycles cs S fun e he => cov e (Finset.mem_filter.mp he).2
  have cap (T : Finset (Id M)) : T.card ≤ M.length := by
    simpa [Cslib.Algorithms.Lean.StackerCrane.Id] using T.card_le_univ
  have replace (c : List (Id M)) (hc : c ∈ ds) :
      ∃ d, Walk M i.2.1 i.2.1 d ∧ charge M d ≤ i.1.2.2.2 ∧ d.length ≤ small M.length ∧
        ∀ e ∈ c, e ∈ d := by
    obtain ⟨hw, cost⟩ := ok c (sub.subset hc)
    obtain ⟨d, hd, cover, le, l⟩ := short_walk c.toFinset (cycle_iff.mp hw)
      (fun _ he => List.mem_toFinset.mp he)
    exact ⟨d, hd, le.trans cost, l.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (cap c.toFinset)) _), fun e he => cover e (List.mem_toFinset.mpr he)⟩
  choose! f h using replace
  refine ⟨ds.map f, by rw [List.length_map]; exact sub.length_le.trans_eq hk,
    by rw [List.length_map]; exact len.trans (cap S), List.forall_mem_map.mpr ?_, ?_⟩
  · intro c hc
    exact ⟨(h c hc).1, (h c hc).2.1, (h c hc).2.2.1⟩
  · intro a ha
    obtain ⟨c, hc, ac⟩ := full a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    exact ⟨_, List.mem_map_of_mem hc, (h c hc).2.2.2 a ac⟩

/-! ### Certificates of traversals with suffix costs -/

private def front (t : ℕ) (c : Route) : Row := c.headD (0, t, t, 0)

private def Links (t : ℕ) : Route → Prop
  | [] => True
  | e :: c => e.2.2.1 = (front t c).2.1 ∧ e.2.2.2 + (front t c).1 = e.1 ∧ Links t c

private def Pass (i : KStackerCraneInstance) (C : Certificate) : Prop :=
  C.length ≤ i.2.2 ∧
    (∀ c ∈ C, (front i.2.1 c).2.1 = i.2.1 ∧ (front i.2.1 c).1 ≤ i.1.2.2.2 ∧
      Links i.2.1 c ∧ ∀ e ∈ c, e.2 ∈ moves i.1) ∧
    ∀ a ∈ i.1.2.1, ∃ c ∈ C, ∃ e ∈ c, e.2 = a

private def annotate (M : Catalog) : List (Id M) → Route
  | [] => []
  | e :: c => (charge M (e :: c), M[e.val]) :: annotate M c

private theorem annotate_spec {M : Catalog} {s t : ℕ} {c : List (Id M)} (hw : Walk M s t c) :
    (front t (annotate M c)).2.1 = s ∧ (front t (annotate M c)).1 = charge M c ∧
    Links t (annotate M c) ∧ (annotate M c).length = c.length ∧
    (∀ e ∈ annotate M c, e.2 ∈ M ∧ e.1 ≤ charge M c) ∧
    ∀ a ∈ c, ∃ e ∈ annotate M c, e.2 = M[a.val] := by
  induction c generalizing s with
  | nil => simp [Walk] at hw; simp [annotate, front, charge, Links, hw]
  | cons a c ih =>
    obtain ⟨start, rest⟩ := List.cons.inj hw
    obtain ⟨src', cost, chain, len, rows, visits⟩ := ih (s := dst M a) rest
    rw [annotate]
    refine ⟨start.symm, rfl, ⟨src'.symm, ?_, chain⟩, by simp [len], ?_, ?_⟩
    · rw [cost]; rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨List.getElem_mem _, le_rfl⟩
      · exact ⟨(rows e he).1, (rows e he).2.trans (Nat.le_add_left _ _)⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, rfl⟩
      obtain ⟨e, he, eq⟩ := visits b hb
      exact ⟨_, .tail _ he, eq⟩

private theorem complete {i : KStackerCraneInstance} (hf : KStackerCraneFeasible i) :
    ∃ C : Certificate, Pass i C ∧ C.length ≤ (moves i.1).length ∧
      ∀ c ∈ C, c.length ≤ small (moves i.1).length ∧ ∀ e ∈ c, e.1 ≤ i.1.2.2.2 := by
  obtain ⟨cs, hk, len, ok, cov⟩ := bounded hf
  refine ⟨cs.map (annotate (moves i.1)), ⟨by simpa using hk, List.forall_mem_map.mpr ?_, ?_⟩,
    by simpa using len, List.forall_mem_map.mpr ?_⟩
  · intro c hc
    obtain ⟨hw, cost, -⟩ := ok c hc
    obtain ⟨start, eq, chain, -, rows, -⟩ := annotate_spec hw
    exact ⟨start, eq.trans_le cost, chain, fun e he => (rows e he).1⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have h : j < (moves i.1).length := by simp [moves]; omega
    obtain ⟨c, hc, m⟩ := cov ⟨j, h⟩ hj
    obtain ⟨e, he, eq⟩ := (annotate_spec (ok c hc).1).2.2.2.2.2 _ m
    refine ⟨_, List.mem_map_of_mem hc, e, he, eq.trans ?_⟩
    simp only [moves, List.append_assoc, List.getElem_append_left hj]
  · intro c hc
    obtain ⟨hw, cost, bound⟩ := ok c hc
    obtain ⟨-, -, -, eq, rows, -⟩ := annotate_spec hw
    exact ⟨eq.trans_le bound, fun e he => (rows e he).2.trans cost⟩

-- Choose the first matching move, not an arbitrary copy of a directed edge.
private theorem replay_route {i : StackerCraneInstance} (nd : i.2.1.Nodup) {t : ℕ} {c : Route}
    (chain : Links t c) (rows : ∀ e ∈ c, e.2 ∈ moves i) :
    ∃ d, Walk (moves i) (front t c).2.1 t d ∧ charge (moves i) d = (front t c).1 ∧
      ∀ a : Id (moves i), a.val < i.2.1.length → (∃ e ∈ c, e.2 = (moves i)[a.val]) → a ∈ d := by
  induction c with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons e c ih =>
    obtain ⟨join, add, rest⟩ := chain
    obtain ⟨d, hd, cost, cov⟩ := ih rest fun r hr => rows r (.tail _ hr)
    let m : Id (moves i) := ⟨(moves i).idxOf e.2, List.idxOf_lt_length_iff.mpr
      (rows e List.mem_cons_self)⟩
    have read : (moves i)[m.val] = e.2 := List.getElem_idxOf _
    refine ⟨m :: d, ?_, ?_, ?_⟩
    · have dst' : dst (moves i) m = (front t c).2.1 := by rw [dst, read, join]
      have src' : (front t (e :: c)).2.1 = src (moves i) m := by rw [src, read]; rfl
      exact congrArg₂ List.cons src' (dst' ▸ hd : Walk (moves i) (dst (moves i) m) t d)
    · change (moves i)[m.val].2.2 + charge (moves i) d = e.1
      rw [read, cost, add]
    · rintro a ha ⟨r, hr, eq⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · apply List.mem_cons.mpr; left
        apply Fin.ext
        change a.val = (moves i).idxOf _
        rw [eq]
        simp only [moves, List.append_assoc, List.getElem_append_left ha,
          List.idxOf_append_of_mem (List.getElem_mem ha), nd.idxOf_getElem]
      · exact .tail _ (cov a ha ⟨_, hr, eq⟩)

private theorem sound {i : KStackerCraneInstance} (hw : WellFormed i) {C : Certificate}
    (h : Pass i C) : KStackerCraneFeasible i := by
  classical
  obtain ⟨hk, ok, cov⟩ := h
  have nd : i.1.2.1.Nodup := List.Nodup.of_map _ hw.1.2.1
  have replay (c : Route) (hc : c ∈ C) := replay_route nd (ok c hc).2.2.1 (ok c hc).2.2.2
  choose! f spec using replay
  refine ⟨C.map f ++ List.replicate (i.2.2 - C.length) [], by simp [Nat.add_sub_of_le hk], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      obtain ⟨start, cost, -⟩ := ok c hc
      obtain ⟨walk, eq, -⟩ := spec c hc
      rw [start] at walk
      exact ⟨cycle_iff.mpr walk, eq.trans_le cost⟩
    · rw [(List.mem_replicate.mp hd).2]
      exact ⟨cycle_iff.mpr rfl, Nat.zero_le _⟩
  · intro a ha
    obtain ⟨c, hc, m⟩ := cov i.1.2.1[a.val] (List.getElem_mem ha)
    refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hc), (spec c hc).2.2 a ha ?_⟩
    simpa only [moves, List.append_assoc, List.getElem_append_left ha] using m

/-! ### Distinct endpoint pairs on possibly noncanonical inputs -/

open StreamScan (scan)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

-- Read two frames and discard the weight. `some false`, `some true`, `none` distinguish
-- the two endpoints and the weight. The other bits track a pending payload bit and whether
-- the previous payload bit was zero. On closing a frame, finish its canonical binary code.
private abbrev State := Option Bool × Bool × Bool

private def step : State → Bool → State × Bits
  | (none, _, _), _ => ((none, false, false), [])
  | (some j, true, _), b => ((some j, false, !b), [true, b])
  | (some j, false, last), true => ((some j, true, last), [])
  | (some j, false, last), false =>
    ((if j then none else some true, false, false), if last then [true, true, false] else [false])

private def keys := FrameMap.frameMap step (fun _ => []) (some false, false, false)

private def key (p : ℕ × ℕ) := delimit (encodeNat p.1) ++ delimit (encodeNat p.2)

private theorem key_inj : Function.Injective key := by
  rintro ⟨a, b⟩ ⟨u, v⟩ h
  have hf := congrArg firstFrame h
  have ht := congrArg afterFrame h
  simp only [key, firstFrame_delimit, afterFrame_delimit] at hf ht
  have hs := congrArg firstFrame (show delimit (encodeNat b) ++ [] = delimit (encodeNat v) ++ []
    by simp [ht])
  rw [firstFrame_delimit, firstFrame_delimit] at hs
  have inj : Function.Injective (bitEncode (α := ℕ)) := fun _ _ eq => by
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := ℕ)) eq
  exact Prod.ext (inj hf) (inj hs)

private theorem scan_endpoint (j : Bool) (p r : Bits) :
    scan step (fun _ => []) (some j, false, false) (delimit p ++ r) =
      delimit (normalizeNat p) ++ scan step (fun _ => [])
        (if j then none else some true, false, false) r := by
  have aux (q : Bits) (z : Bool) :
      scan step (fun _ => []) (some j, false, z) (delimit q ++ r) =
        delimit (if q.getLast?.getD (!z) then q else q ++ [true]) ++
          scan step (fun _ => []) (if j then none else some true, false, false) r := by
    induction q generalizing z with
    | nil => cases z <;> rfl
    | cons b q ih =>
      simp only [delimit, List.cons_append, scan, step, List.nil_append, ih, Bool.not_not,
        List.getLast?_cons]
      cases h : q.getLast? with
      | none => cases b <;> rfl
      | some d => cases d <;> rfl
  rw [aux, normalizeNat]
  cases h : p.getLast? with
  | none => rfl
  | some d => cases d <;> rfl

private theorem scan_key {p : Bits} {e : Edge} (h : bitDecode p = some e) :
    scan step (fun _ => []) (some false, false, false) p = key (e.1, e.2.1) := by
  obtain ⟨u, v, w⟩ := e
  obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts h
  obtain ⟨b, c, rfl, hb, -⟩ := decoded_pair_parts hr
  have stop : scan step (fun _ => []) (none, false, false) c = [] := by
    clear h hr
    induction c <;> simp_all only [scan, step, List.nil_append]
  simp only [scan_endpoint, normalizeNat_eq_encode_decode, Option.some.inj ha, Option.some.inj hb,
    Bool.false_eq_true, ite_false, ite_true, stop, List.append_nil, key]

private def unique (x : Bits) := FrameCount.countCheck false (keys x) [true, true]

private theorem unique_iff {x : Bits} {E : Catalog} (h : bitDecode x = some E) :
    unique x = true ↔ (E.map fun e => (e.1, e.2.1)).Nodup := by
  obtain ⟨ps, rfl, hf⟩ := frames_of_decode h
  let L := E.map fun e => (e.1, e.2.1)
  have eq : keys (ps.map delimit).flatten = ((L.map key).map delimit).flatten := by
    unfold keys L
    rw [FrameMap.frameMap_frames]
    clear h
    induction hf with
    | nil => rfl
    | cons he _ ih => simp only [List.map_cons, List.flatten_cons, scan_key he, ih]
  rw [unique, eq, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  change ((L.map key).all fun a => decide ([true, true].length ≤ (L.map key).count a) == false) =
    true ↔ L.Nodup
  rw [← List.nodup_map_iff key_inj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro bound a
    by_cases ha : a ∈ L.map key
    · exact Nat.le_of_lt_succ (bound a ha)
    · simp [List.count_eq_zero_of_not_mem ha]
  · exact fun bound a _ => Nat.lt_succ_of_le (bound a)

private theorem polyUnique {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => unique (x s) :=
  (StreamScan.polyPair (hx.comp (FrameMap.polyFrameMap step (fun _ => [])
    (some false, false, false))) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)

/-! ### Reading the graph and checking the allowed moves -/

private theorem all_iff {α : Type} [BitstringEncoding α] {x p : Bits} {as : List α}
    {P : Bits → Bits → Bool} (h : bitDecode x = some as) (Q : α → Prop)
    (eq : ∀ b a, bitDecode b = some a → (P p b = true ↔ Q a)) :
    allF P p x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, eq b a ha, decide_eq_true_iff]

private theorem any_iff {α : Type} [BitstringEncoding α] {x p : Bits} {as : List α}
    {P : Bits → Bits → Bool} (h : bitDecode x = some as) (Q : α → Prop)
    (eq : ∀ b a, bitDecode b = some a → (P p b = true ↔ Q a)) :
    anyF P p x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) h]
  · simp
  · intro b a ha
    rw [Bool.eq_iff_iff, eq b a ha, decide_eq_true_iff]

private def vertices (x : Bits) := firstFrame (firstFrame x)
private def arcs (x : Bits) := firstFrame (afterFrame (firstFrame x))
private def edges (x : Bits) := firstFrame (afterFrame (afterFrame (firstFrame x)))
private def budget (x : Bits) := afterFrame (afterFrame (afterFrame (firstFrame x)))
private def depot (x : Bits) := firstFrame (afterFrame x)
private def cranes (x : Bits) := afterFrame (afterFrame x)

private theorem fields {x : Bits} {i : KStackerCraneInstance} (h : bitDecode x = some i) :
    decodeNat (vertices x) = i.1.1 ∧ bitDecode (arcs x) = some i.1.2.1 ∧
    bitDecode (edges x) = some i.1.2.2.1 ∧ decodeNat (budget x) = i.1.2.2.2 ∧
    decodeNat (depot x) = i.2.1 ∧ decodeNat (cranes x) = i.2.2 := by
  obtain ⟨⟨n, A, E, B⟩, s, k⟩ := i
  obtain ⟨hg, hp⟩ := decode_pair_fields h
  obtain ⟨hn, hr⟩ := decode_pair_fields hg
  obtain ⟨ha, ht⟩ := decode_pair_fields hr
  obtain ⟨he, hb⟩ := decode_pair_fields ht
  obtain ⟨hs, hk⟩ := decode_pair_fields hp
  exact ⟨Option.some.inj hn, ha, he, Option.some.inj hb, Option.some.inj hs, Option.some.inj hk⟩

private def edge (q : Bits) : Edge :=
  (decodeNat (firstFrame q), decodeNat (firstFrame (afterFrame q)),
    decodeNat (afterFrame (afterFrame q)))

private theorem read_edge {q : Bits} {e : Edge} (h : bitDecode q = some e) : edge q = e := by
  obtain ⟨a, b, d⟩ := e
  obtain ⟨ha, ht⟩ := decode_pair_fields h
  obtain ⟨hb, hd⟩ := decode_pair_fields ht
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hb) (Option.some.inj hd))

private def row (q : Bits) : Row := (decodeNat (firstFrame q), edge (afterFrame q))

private theorem read_row {q : Bits} {e : Row} (h : bitDecode q = some e) : row q = e := by
  obtain ⟨v, a⟩ := e
  obtain ⟨hv, ha⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hv) (read_edge ha)

private def goodEdge (n q : Bits) :=
  decide ((edge q).1 < decodeNat n) && (decide ((edge q).2.1 < decodeNat n) &&
    !decide ((edge q).1 = (edge q).2.1))

private def opposite (p q : Bits) :=
  decide ((edge q).1 = (edge p).2.1) && decide ((edge q).2.1 = (edge p).1)

private def noReverse (E p : Bits) := !anyF opposite p E

private def valid (x : Bits) :=
  (allF goodEdge (vertices x) (arcs x) && (unique (arcs x) &&
    (allF goodEdge (vertices x) (edges x) && (unique (edges x) &&
      (allF noReverse (edges x) (edges x) && decide (0 < decodeNat (budget x))))))) &&
    (decide (decodeNat (depot x) < decodeNat (vertices x)) && decide (0 < decodeNat (cranes x)))

private theorem good_iff {r : Bits} {E : Catalog} (h : bitDecode r = some E) (n : Bits) :
    allF goodEdge n r = true ↔ ∀ e ∈ E, e.1 < decodeNat n ∧ e.2.1 < decodeNat n ∧ e.1 ≠ e.2.1 := by
  refine all_iff h _ fun b e he => ?_
  simp [goodEdge, read_edge he]

private theorem noReverse_iff {r : Bits} {E : Catalog} (h : bitDecode r = some E) :
    allF noReverse r r = true ↔ ∀ e ∈ E, (e.2.1, e.1) ∉ E.map fun f => (f.1, f.2.1) := by
  refine all_iff h _ fun b e he => ?_
  have eq : anyF opposite b r = true ↔ ∃ f ∈ E, (f.1, f.2.1) = (e.2.1, e.1) := by
    refine any_iff h _ fun p f hf => ?_
    simp [opposite, read_edge hf, read_edge he]
  rw [noReverse, Bool.not_eq_true', ← Bool.not_eq_true, eq, List.mem_map]

private theorem valid_iff {x : Bits} {i : KStackerCraneInstance} (h : bitDecode x = some i) :
    valid x = true ↔ WellFormed i := by
  obtain ⟨hn, ha, he, hb, hs, hk⟩ := fields h
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, good_iff ha, good_iff he, unique_iff ha,
    unique_iff he, noReverse_iff he, hn, hb, hs, hk, WellFormed, StackerCrane.WellFormed]

private def same (p q : Bits) := decide ((edge q).1 = (edge p).1) &&
  decide ((edge q).2.1 = (edge p).2.1) && decide ((edge q).2.2 = (edge p).2.2)

private def flipped (p q : Bits) := opposite p q && decide ((edge q).2.2 = (edge p).2.2)

private def allowed (x b : Bits) :=
  (anyF same (afterFrame b) (arcs x) || anyF same (afterFrame b) (edges x)) ||
    anyF flipped (afterFrame b) (edges x)

private theorem same_iff (p q : Bits) : same p q = true ↔ edge q = edge p := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff, and_assoc]

private theorem mem_iff {r : Bits} {E : Catalog} (h : bitDecode r = some E) (p : Bits) :
    anyF same p r = true ↔ edge p ∈ E := by
  rw [any_iff h (fun e => e = edge p)]
  · simp
  · intro b e he
    rw [same_iff, read_edge he]

private theorem allowed_iff {x : Bits} {i : KStackerCraneInstance} (hx : bitDecode x = some i)
    {r : Bits} {c : Route} (hr : bitDecode r = some c) :
    allF allowed x r = true ↔ ∀ e ∈ c, e.2 ∈ moves i.1 := by
  obtain ⟨-, ha, he, -⟩ := fields hx
  refine all_iff hr _ fun b e hb => ?_
  have eq : edge (afterFrame b) = e.2 := congrArg Prod.snd (read_row hb)
  rw [allowed, Bool.or_eq_true, Bool.or_eq_true, mem_iff ha, mem_iff he, eq, moves,
    List.mem_append, List.mem_append, List.mem_map]
  refine or_congr Iff.rfl (any_iff he _ fun p f hp => ?_)
  simp only [flipped, opposite, Bool.and_eq_true, decide_eq_true_eq, read_edge hp, eq,
    Prod.ext_iff, and_assoc]
  tauto

/-! ### Side-by-side replay and coverage -/

-- Append a synthetic row of zero cost at the depot. Shifting the resulting list by one
-- frame supplies the successor of each move, including the last; it also handles empty routes.
private def stopRow (s : Bits) : Bits := delimit [] ++ (delimit s ++ (delimit s ++ []))
private def padded (s r : Bits) : Bits := r ++ delimit (stopRow s)

private def link (_ p q : Bits) :=
  decide ((row p).2.2.1 = (row q).2.1) && decide ((row p).2.2.2 + (row q).1 = (row p).1)

private def routeOk (x r : Bits) :=
  let v := padded (depot x) r
  decide ((row (firstFrame v)).2.1 = decodeNat (depot x)) &&
    (!decide (decodeNat (budget x) < (row (firstFrame v)).1) &&
      (all2 link [] r (afterFrame v) && allF allowed x r))

private theorem zipped (s : Bits) {bs : List Bits} {c : Route}
    (hf : List.Forall₂ (fun b e => bitDecode b = some e) bs c) :
    row ((bs ++ [stopRow s]).headD []) = front (decodeNat s) c ∧
    (((bs.zip (bs ++ [stopRow s]).tail).all fun p => link [] p.1 p.2) = true ↔
      Links (decodeNat s) c) := by
  induction hf with
  | nil =>
    have hz : decodeNat [] = 0 := rfl
    simp [Links, row, edge, front, stopRow, hz, -List.append_nil]
  | @cons b e bs c he _ ih =>
    refine ⟨read_row he, ?_⟩
    have h : bs ++ [stopRow s] = (bs ++ [stopRow s]).headD [] :: (bs ++ [stopRow s]).tail := by
      cases bs <;> rfl
    rw [List.cons_append, List.tail_cons, h, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, ih.2, link, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      read_row he, ih.1, Links, and_assoc]

private theorem route_iff {x : Bits} {i : KStackerCraneInstance} (hx : bitDecode x = some i)
    {r : Bits} {c : Route} (hr : bitDecode r = some c) :
    routeOk x r = true ↔ (front i.2.1 c).2.1 = i.2.1 ∧ (front i.2.1 c).1 ≤ i.1.2.2.2 ∧
      Links i.2.1 c ∧ ∀ e ∈ c, e.2 ∈ moves i.1 := by
  obtain ⟨-, -, -, hb, hs, -⟩ := fields hx
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hr
  obtain ⟨first, chain⟩ := zipped (depot x) hf
  let ds := bs ++ [stopRow (depot x)]
  have pad : padded (depot x) (bs.map delimit).flatten =
      delimit (ds.headD []) ++ (ds.tail.map delimit).flatten := by
    have eq : padded (depot x) (bs.map delimit).flatten = (ds.map delimit).flatten := by
      simp [padded, ds]
    rw [eq]; cases bs <;> rfl
  have len : bs.length = ds.tail.length := by simp [ds]
  simp only [routeOk, pad, firstFrame_delimit, afterFrame_delimit, all2_frames,
    decide_eq_true len, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, allowed_iff hx hr]
  unfold ds
  rw [first, chain, hs, hb]

private def serves (a b : Bits) := same a (afterFrame b)
private def visits (a r : Bits) := anyF serves a r
private def covered (w a : Bits) := anyF visits a w

private def check (x w : Bits) :=
  !frameLt (cranes x) w && (allF routeOk x w && allF covered w (arcs x))

private theorem check_iff {x w : Bits} {i : KStackerCraneInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : check x w = true ↔ Pass i C := by
  obtain ⟨-, ha, -, -, -, hk⟩ := fields hx
  rw [check, Bool.and_eq_true, Bool.and_eq_true, frameLt_decode hw, hk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Pass]
  refine and_congr Iff.rfl (and_congr (all_iff hw _ fun _ _ h => route_iff hx h) ?_)
  refine all_iff ha _ fun a e he => ?_
  refine any_iff hw _ fun r c hc => ?_
  refine any_iff hc _ fun b f hf => ?_
  have eq : edge (afterFrame b) = f.2 := congrArg Prod.snd (read_row hf)
  rw [serves, same_iff, read_edge he, eq]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := KStackerCraneInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && (valid q.1 && check q.1 q.2))

/-! ### Polynomial time on the raw bit strings -/

private theorem polyOpposite : IsPolyTime fun s => opposite (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.and (polyNatEq (a.comp f) ((f.comp a).comp f))
    (polyNatEq ((a.comp a).comp f) (f.comp f))

private theorem polyValid {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => valid (x s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have good : IsPolyTime fun s => goodEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (a.comp f) f)
      (combine Bool.and (polyNatLt ((a.comp a).comp f) f)
        (polyNotB (polyNatEq (a.comp f) ((a.comp a).comp f))))
  have rev : IsPolyTime fun s => noReverse (firstFrame s) (afterFrame s) :=
    polyNotB (polyAnyF polyOpposite a f)
  have graph := hx.comp f
  have n := graph.comp f
  have A := (graph.comp a).comp f
  have E := ((graph.comp a).comp a).comp f
  have bound := ((graph.comp a).comp a).comp a
  exact combine Bool.and
    (combine Bool.and (polyAllF good n A) (combine Bool.and (polyUnique A)
      (combine Bool.and (polyAllF good n E) (combine Bool.and (polyUnique E)
        (combine Bool.and (polyAllF rev E E) (polyNatLt (polyConst []) bound))))))
    (combine Bool.and (polyNatLt ((hx.comp a).comp f) n)
      (polyNatLt (polyConst []) ((hx.comp a).comp a)))

private theorem polySame {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => same (p s) (q s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyNatEq (hq.comp f) (hp.comp f))
    (polyNatEq ((hq.comp a).comp f) ((hp.comp a).comp f)))
    (polyNatEq ((hq.comp a).comp a) ((hp.comp a).comp a))

private theorem polyAllowed : IsPolyTime fun s => allowed (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have eq : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := polySame f a
  have rev : IsPolyTime fun s => flipped (firstFrame s) (afterFrame s) :=
    combine Bool.and polyOpposite (polyNatEq ((a.comp a).comp a) ((f.comp a).comp a))
  have g := (f.comp f).comp a
  have e := (g.comp a).comp f
  exact combine Bool.or (combine Bool.or (polyAnyF eq (a.comp a) (g.comp f))
    (polyAnyF eq (a.comp a) e)) (polyAnyF rev (a.comp a) e)

private theorem polyRoute : IsPolyTime fun s => routeOk (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have q := a.comp a
  have stepOk : IsPolyTime fun s => link (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq (((p.comp a).comp a).comp f) ((q.comp a).comp f))
      (polyNatAdd (((p.comp a).comp a).comp a) (q.comp f) (p.comp f))
  have s := (f.comp a).comp f
  have nil := polyConst []
  have pad : IsPolyTime fun b => padded (depot (firstFrame b)) (afterFrame b) :=
    StreamScan.polyAppend a ((polyPack nil (polyPack s (polyPack s nil))).comp
      StreamScan.polyDelimit)
  have bound := (((f.comp f).comp a).comp a).comp a
  exact combine Bool.and (polyNatEq (((pad.comp f).comp a).comp f) s)
    (combine Bool.and (polyNotB (polyNatLt bound ((pad.comp f).comp f)))
      (combine Bool.and (polyAll2 stepOk nil a (pad.comp a)) (polyAllF polyAllowed f a)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have matchRow : IsPolyTime fun s => serves (firstFrame s) (afterFrame s) :=
    polySame f (a.comp a)
  have visit : IsPolyTime fun s => visits (firstFrame s) (afterFrame s) :=
    polyAnyF matchRow f a
  have cover : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF visit a f
  exact combine Bool.and (polyNotB (polyFrameLt ((hx.comp a).comp a) hw))
    (combine Bool.and (polyAllF polyRoute hx hw) (polyAllF cover hw (((hx.comp f).comp a).comp f)))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have triple := polyDecodable_prod n pair
  have es := polyDecodable_list triple
  have graph : PolyDecodable StackerCraneInstance :=
    polyDecodable_prod n (polyDecodable_prod es (polyDecodable_prod es n))
  have inst := polyDecodable_prod graph pair
  have cert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod n triple))
  have raw := combine Bool.and (inst _ x) (combine Bool.and (cert _ w)
    (combine Bool.and (polyValid x) (polyCheck x w)))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw raw fun q => ?_
  obtain ⟨u, v⟩ := q
  have eq : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [verify, Function.comp_apply, eq, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-! ### Size in terms of the original input, not the decoded numeric values -/

private def width (e : Edge) := max e.1.size (max e.2.1.size e.2.2.size)

private theorem width_le {r : Bits} {E : Catalog} (hr : bitDecode r = some E)
    {e : Edge} (he : e ∈ E) : width e ≤ r.length := by
  have part (p : Bits) (f : Edge) (hp : bitDecode p = some f) : width f ≤ p.length := by
    obtain ⟨a, b, c⟩ := f
    obtain ⟨u, q, rfl, hu, hq⟩ := decoded_pair_parts hp
    obtain ⟨v, w, rfl, hv, hw⟩ := decoded_pair_parts hq
    have ha := size_decodeNat_le u
    have hb := size_decodeNat_le v
    have hc := size_decodeNat_le w
    rw [Option.some.inj hu] at ha
    rw [Option.some.inj hv] at hb
    rw [Option.some.inj hw] at hc
    simp only [width, List.length_append, length_delimit]
    omega
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := width) he)).trans
    (sum_le_of_decode width part hr)

private noncomputable def bound : Polynomial ℕ :=
  let X := Polynomial.X (R := ℕ)
  X * (Polynomial.C 2 * ((X * (X + 1) + X) * (Polynomial.C 14 * X + Polynomial.C 11)) + 1)

private theorem certificate_size {x : Bits} {i : KStackerCraneInstance} (hx : bitDecode x = some i)
    {C : Certificate} (pass : Pass i C) (len : C.length ≤ (moves i.1).length)
    (rows : ∀ c ∈ C, c.length ≤ small (moves i.1).length ∧ ∀ e ∈ c, e.1 ≤ i.1.2.2.2) :
    (bitEncode C).length ≤ bound.eval x.length := by
  obtain ⟨-, ha, he, hb, -⟩ := fields hx
  have f₀ := length_frames x
  have f₁ := length_frames (firstFrame x)
  have f₂ := length_frames (afterFrame (firstFrame x))
  have f₃ := length_frames (afterFrame (afterFrame (firstFrame x)))
  have size : (arcs x).length + 2 * (edges x).length + (budget x).length ≤ x.length := by
    unfold arcs edges budget
    omega
  have m : (moves i.1).length ≤ x.length := by
    have := decoded_list_length_le ha
    have := decoded_list_length_le he
    simp only [moves, List.length_append, List.length_map]
    omega
  have w (e : Edge) (mem : e ∈ moves i.1) : width e ≤ x.length := by
    simp only [moves, List.mem_append, List.mem_map] at mem
    rcases mem with (a | b) | ⟨d, hd, rfl⟩
    · exact (width_le ha a).trans (by omega)
    · exact (width_le he b).trans (by omega)
    · have := width_le he hd
      simp only [width] at this ⊢
      omega
  have budgetSize := size_decodeNat_le (budget x)
  rw [hb] at budgetSize
  have route (c : Route) (hc : c ∈ C) :
      (bitEncode c).length ≤ small x.length * (14 * x.length + 11) := by
    obtain ⟨cl, cost⟩ := rows c hc
    have lim : c.length ≤ small x.length := cl.trans
      (Nat.add_le_add (Nat.mul_le_mul m (Nat.add_le_add_right m 1)) m)
    have entry (e : Row) (mem : e ∈ c) : (bitEncode e).length ≤ 7 * x.length + 5 := by
      have we := w e.2 ((pass.2.1 c hc).2.2.2 e mem)
      have ce := Nat.size_le_size (cost e mem)
      obtain ⟨r, a, b, t⟩ := e
      change (delimit (bitEncode r) ++ (delimit (bitEncode a) ++
        (delimit (bitEncode b) ++ bitEncode t))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      simp only [width] at we
      dsimp only at ce
      omega
    exact (length_encode_list_le _ c entry).trans (Nat.mul_le_mul lim (by omega))
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  exact (length_encode_list_le _ C route).trans (Nat.mul_le_mul_right _ (len.trans m))

/-- **K-STACKER CRANE PROBLEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kStackerCrane_mem_NP :
    kStackerCraneDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KStackerCraneInstance) x with
  | none => simp [kStackerCraneDec, verify, hx]
  | some i =>
    simp only [kStackerCraneDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, valid_iff hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, pass, len, rows⟩ := complete hf
      exact ⟨bitEncode C, certificate_size hx pass len rows, by simp, hw,
        (check_iff hx (bitDecode_bitEncode C)).2 pass⟩
    · rintro ⟨w, -, decode, hw, ok⟩
      obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp decode
      exact ⟨hw, sound hw ((check_iff hx hc).1 ok)⟩

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
