/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SatVerifierSpec

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS with fixed `K ≥ 4` belongs to NP

A certificate lists the internal vertices of each path in traversal order. After excluding the
endpoints from each row, one multiplicity check on the flattened list enforces both simplicity
and internal disjointness. Every row is nonempty, so disjointness also makes the paths distinct.
Even when the binary vertex count is large, the flattened list is short: all its entries occur
among the listed edge endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaximumFixedLengthDisjointPaths
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)
public abbrev Rows := List (List ℕ)
public abbrev Bits := List Bool

private def Linked (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def Valid (E : Edges) (s t K : ℕ) (r : List ℕ) : Prop :=
  r.length = K - 1 ∧ s ∉ r ∧ t ∉ r ∧ (s :: (r ++ [t])).IsChain (Linked E)

/-! ### From vertex lists to paths and back -/

private theorem walk_of_chain {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, n))
    {u v : Fin n} {r : List ℕ} (h : (u.val :: (r ++ [v.val])).IsChain (Linked E)) :
    ∃ p : (Cslib.Complexity.Karp.edgeGraph n E).Walk u v,
      p.support.map Fin.val = u.val :: (r ++ [v.val]) := by
  have step : ∀ {a b}, Linked E a b → b < n ∧ a ≠ b := by
    rintro a b (he | he)
    · exact ⟨(hw.2 _ he).2.1, (hw.2 _ he).2.2.1⟩
    · exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.2.1.symm⟩
  induction r generalizing u with
  | nil =>
    have he := (List.isChain_cons_cons.mp h).1
    have ha : (Cslib.Complexity.Karp.edgeGraph n E).Adj u v :=
      ⟨fun e => (step he).2 (congrArg Fin.val e), he⟩
    exact ⟨.cons ha .nil, rfl⟩
  | cons a r ih =>
    obtain ⟨he, hr⟩ := List.isChain_cons_cons.mp h
    let w : Fin n := ⟨a, (step he).1⟩
    have ha : (Cslib.Complexity.Karp.edgeGraph n E).Adj u w :=
      ⟨fun e => (step he).2 (congrArg Fin.val e), he⟩
    obtain ⟨p, hp⟩ := ih (u := w) hr
    exact ⟨.cons ha p, by rw [SimpleGraph.Walk.support_cons, List.map_cons, hp]; rfl⟩

private theorem feasible_of_rows {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hw : WellFormed (n, E, s, t, J, K)) (hK : 4 ≤ K) (hlen : C.length = J)
    (hd : C.flatten.Nodup) (hv : ∀ r ∈ C, Valid E s t K r) :
    MaximumFixedLengthDisjointPathsFeasible (n, E, s, t, J, K) := by
  subst J
  obtain ⟨he, hs, ht, hst, -⟩ := hw
  let u : Fin n := ⟨s, hs⟩
  let v : Fin n := ⟨t, ht⟩
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp hd
  choose P hP using fun i : Fin C.length =>
    walk_of_chain (n := n) (E := E) he (u := u) (v := v) (r := C.get i)
      (hv _ (C.get_mem i)).2.2.2
  have hi (i) : (P i).support.tail.dropLast.map Fin.val = C.get i := by
    rw [List.map_dropLast, List.map_tail, hP, List.tail_cons, List.dropLast_concat]
  have disj {i j : Fin C.length} (hne : i ≠ j) : (C.get i).Disjoint (C.get j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hp.rel_get_of_lt h
    · exact (hp.rel_get_of_lt h).symm
  refine ⟨hs, ht, P, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have heq : C.get i = C.get j := by rw [← hi, ← hi j, hij]
    have hl := (hv _ (C.get_mem i)).1
    have hm := List.head_mem (l := C.get i) (by rw [← List.length_pos_iff]; omega)
    exact List.disjoint_left.mp (disj hne) hm (heq ▸ hm)
  · intro i
    obtain ⟨hl, h₁, h₂, -⟩ := hv _ (C.get_mem i)
    change (P i).IsPath ∧ (P i).length = K
    constructor
    · apply SimpleGraph.Walk.IsPath.mk'
      apply List.Nodup.of_map Fin.val
      rw [hP, List.nodup_cons, List.nodup_append']
      exact ⟨fun h => (List.mem_append.mp h).elim h₁ (fun h' => hst (List.mem_singleton.mp h')),
        hn _ (C.get_mem i), by simp, List.disjoint_left.mpr fun a ha h =>
          h₂ (by have hat : a = t := List.mem_singleton.mp h; rwa [← hat])⟩
    · have hl' := congrArg List.length (hP i)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil] at hl'
      omega
  · intro i j hne
    have h := disj hne
    rw [← hi, ← hi j] at h
    exact List.disjoint_left.mpr fun a ha hb =>
      List.disjoint_left.mp h (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)

private theorem rows_of_feasible {n s t J K : ℕ} {E : Edges} (hK : 4 ≤ K)
    (hf : MaximumFixedLengthDisjointPathsFeasible (n, E, s, t, J, K)) :
    ∃ C : Rows, C.length = J ∧ C.flatten.Nodup ∧ ∀ r ∈ C, Valid E s t K r := by
  obtain ⟨hs, ht, P, -, hp, hd⟩ := hf
  let row (i : Fin J) := (P i).support.tail.dropLast.map Fin.val
  have spec (i : Fin J) : (row i).Nodup ∧ Valid E s t K (row i) := by
    have hlen : (P i).length = K := (hp i).2
    have htail : (P i).support.tail ≠ [] := by
      rw [← List.length_pos_iff, List.length_tail, SimpleGraph.Walk.length_support, hlen]
      omega
    have heq : (P i).support.map Fin.val = s :: (row i ++ [t]) := by
      have h := List.dropLast_append_getLast htail
      rw [List.getLast_tail, SimpleGraph.Walk.getLast_support] at h
      have hh := congrArg (List.map Fin.val) (congrArg (List.cons (⟨s, hs⟩ : Fin n)) h)
      rw [SimpleGraph.Walk.cons_tail_support, List.map_cons, List.map_append] at hh
      exact hh.symm
    have hn := (hp i).1.support_nodup.map Fin.val_injective
    rw [heq, List.nodup_cons, List.nodup_append'] at hn
    refine ⟨hn.2.1, ?_, fun h => hn.1 (List.mem_append_left _ h),
      fun h => List.disjoint_left.mp hn.2.2.2 h (by simp), ?_⟩
    · simp [row, hlen]
    · rw [← heq]
      exact List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) (P i).isChain_adj_support
  refine ⟨List.ofFn row, List.length_ofFn, List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (spec i).1
  · exact List.pairwise_ofFn.mpr fun _ _ h => List.disjoint_map Fin.val_injective (hd h.ne)
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (spec i).2

/-! ### Certificate length -/

private theorem internal_endpoints {E : Edges} {s t : ℕ} {r : List ℕ}
    (hc : (s :: (r ++ [t])).IsChain (Linked E)) : r ⊆ E.map Prod.fst ++ E.map Prod.snd := by
  induction r generalizing s with
  | nil => simp
  | cons a r ih =>
    obtain ⟨he, hr⟩ := List.isChain_cons_cons.mp hc
    refine List.cons_subset.mpr ⟨?_, ih hr⟩
    rcases he with h | h
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)

private theorem short_rows {x : Bits} {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hx : bitDecode x = some (n, E, s, t, J)) (hw : WellFormed (n, E, s, t, J, K))
    (hK : 4 ≤ K) (hd : C.flatten.Nodup) (hv : ∀ r ∈ C, Valid E s t K r) :
    (bitEncode C).length ≤ 2 * x.length * (2 * (K * (2 * (x.length + 1) + 1)) + 1) := by
  have sub : C.flatten ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    exact internal_endpoints (hv r hr).2.2.2 ha
  have hC : C.length ≤ 2 * x.length := by
    have h₁ := hd.length_le_of_subset sub
    simp only [List.length_flatten, List.length_append, List.length_map] at h₁
    have h₂ := List.length_le_sum_of_one_le (C.map List.length) (by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      rw [(hv r hr).1]
      omega)
    rw [List.length_map] at h₂
    have h₃ := decoded_middle_list_length_le hx
    omega
  have hn : n.size ≤ x.length + 1 := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj (decode_pair_fields hx).1] at h
    have := length_frames x
    omega
  refine le_trans (MinimumEquivalentDigraph.length_encode_list_le C
    (K * (2 * (x.length + 1) + 1)) ?_) (Nat.mul_le_mul_right _ hC)
  intro r hr
  refine le_trans (list_nat_encode_length_le r (x.length + 1) ?_)
    (Nat.mul_le_mul_right _ (by rw [(hv r hr).1]; omega))
  intro a ha
  apply le_trans _ hn
  apply Nat.size_le_size
  have hm := sub (List.mem_flatten.mpr ⟨r, hr, ha⟩)
  rcases List.mem_append.mp hm with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  · exact (hw.1.2 e he).1.le
  · exact (hw.1.2 e he).2.1.le

/-! ### Checking the simple edge list with the identity colouring -/

open GraphColoring.Verification in
private theorem graph_check {N D : Bits} {n : ℕ} {E : Edges} (hn : bitDecode N = some n)
    (he : bitDecode D = some E) :
    gcCheck (delimit N ++ (delimit D ++ N)) D = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have hg : bitDecode (delimit N ++ (delimit D ++ N)) = some (n, E, n) := by
    have hdn : bitDecode (delimit D ++ N) = some (E, n) := by
      unfold bitDecode BitstringEncoding.instProd
      simp [he, hn]
    unfold bitDecode BitstringEncoding.instProd
    simp [hn, hdn]
  rw [gcCheck, hg, he]
  change ok n n E E = true ↔ _
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, hr, List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨eq_or_ne n 0, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he'
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hw.1.imp_of_mem fun {a b} ha hb hne => (pairOk_iff ..).mpr ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw.2 a ha).2.2.2
      (by convert hb using 1; exact Prod.ext h.2 h.1), id, id, id, id⟩

/-! ### One multiplicity check across all rows -/

public theorem join_codes {p q : Bits} {r l : List ℕ} (hp : bitDecode p = some r)
    (hq : bitDecode q = some l) : bitDecode (p ++ q) = some (r ++ l) := by
  rw [decode_list_nat] at hp hq ⊢
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [blocks_decode_sound hps, blocks_decode_sound hqs, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

public theorem flatten_decode {w : Bits} {C : Rows} (h : bitDecode w = some C) :
    bitDecode (unframeBits w) = some C.flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hps, unframeBits]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hps hm
  induction hf with
  | nil =>
    rw [List.map_nil, List.flatten_nil, blocks_nil]
    rfl
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.flatten_cons, blocks_frame, List.nil_append]
    exact join_codes (by simpa using h₁) ih

-- A certificate may be required to use canonical numbers. This restriction does not apply to
-- the input. Emit a bit for each nonempty vertex code that ends in zero.
private def badDigits : Bits → Bits :=
  blocks [] (fun _ => []) (fun l => if l = some false then [true] else [])

private theorem badDigits_iff (ps : List Bits) :
    (badDigits (ps.map delimit).flatten).isEmpty = true ↔
      ∀ p ∈ ps, encodeNat (decodeNat p) = p := by
  induction ps with
  | nil => simp [badDigits]
  | cons p ps ih =>
    unfold badDigits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, List.forall_mem_cons,
      Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff, ← List.getLast?_eq_none_iff, ← ih]
    cases h : p.getLast? with
    | none => simp
    | some b => cases b <;> simp

private def unique (w : Bits) : Bool :=
  (badDigits w).isEmpty && FrameCount.countCheck false w [true, true]

private theorem unique_iff {w : Bits} {l : List ℕ} (h : bitDecode w = some l) :
    unique w = true ↔ w = bitEncode l ∧ l.Nodup := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [unique, Bool.and_eq_true, FrameCount.countCheck, hps, blocks_decode_sound hps,
    badDigits_iff]
  have hc : (ps.all fun p => decide ([true, true].length ≤ ps.count p) == false) = true ↔
      ps.Nodup := by
    rw [List.all_eq_true, List.nodup_iff_count_eq_one]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have := List.count_pos_iff.mpr hp
    simp only [beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil]
    omega
  rw [hc]
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  constructor
  · rintro ⟨hcan, hd⟩
    have he : (ps.map decodeNat).map encodeNat = ps := by
      rw [List.map_map]
      simpa only [List.map_id] using (List.map_inj_left.mpr hcan :
        ps.map (encodeNat ∘ decodeNat) = ps.map id)
    refine ⟨?_, (List.nodup_map_iff inj).mp (by rwa [he])⟩
    change _ = (((ps.map decodeNat).map bitEncode).map delimit).flatten
    simp only [show bitEncode (α := ℕ) = encodeNat from rfl, he]
  · rintro ⟨he, hd⟩
    have he' := congrArg undelimitBlocks he
    change undelimitBlocks _ = undelimitBlocks (((ps.map decodeNat).map encodeNat).map
      delimit).flatten at he'
    rw [undelimitBlocks_flatten_delimit, undelimitBlocks_flatten_delimit] at he'
    have hm := Option.some.inj he'
    refine ⟨?_, hm.symm ▸ hd.map inj⟩
    intro p hp
    rw [hm] at hp
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hp
    rw [decode_encodeNat]

private theorem flatten_encode (C : Rows) : unframeBits (bitEncode C) = bitEncode C.flatten := by
  induction C with
  | nil =>
    change blocks [] (fun b => [b]) (fun _ => []) [] = []
    exact blocks_nil ..
  | cons r C ih =>
    change unframeBits (delimit (bitEncode r) ++ bitEncode C) = bitEncode (r ++ C.flatten)
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    change _ = (((r ++ C.flatten).map bitEncode).map delimit).flatten
    rw [List.map_append, List.map_append, List.flatten_append]
    change _ = bitEncode r ++ bitEncode C.flatten
    simp

/-! ### Reading a row of the certificate -/

private def sameEdge (p e : Bits) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let x := decodeNat (firstFrame e)
  let y := decodeNat (afterFrame e)
  (decide (a = x) && decide (b = y)) || (decide (a = y) && decide (b = x))

private def step (D a b : Bits) : Bool := anyF sameEdge (delimit a ++ b) D

private theorem step_eq {D : Bits} {E : Edges} (hE : bitDecode D = some E) (a b : Bits) :
    step D a b = decide ((decodeNat a, decodeNat b) ∈ E ∨ (decodeNat b, decodeNat a) ∈ E) := by
  rw [step, anyF_decode (Q := fun e => decide ((decodeNat a, decodeNat b) = e ∨
    (decodeNat b, decodeNat a) = e)) hE]
  · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    simp only [decide_eq_true_eq, and_or_left, exists_or]
    grind
  · rintro q ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    simp [sameEdge, Option.some.inj hu, Option.some.inj hv, and_comm]

private def avoids (p a : Bits) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat a) &&
    !decide (decodeNat (afterFrame p) = decodeNat a)

-- Check consecutive pairs by zipping the row with a copy offset by one vertex.
private def checkRow (K : ℕ) (c r : Bits) : Bool :=
  let p := afterFrame c
  frameCountEq (encodeNat (K - 1)) r && allF avoids p r &&
    all2 step (firstFrame c) (delimit (firstFrame p) ++ r) (r ++ delimit (afterFrame p))

private theorem row_iff (K : ℕ) {D S T R : Bits} {E : Edges} {r : List ℕ}
    (hE : bitDecode D = some E) (hr : bitDecode R = some r) :
    checkRow K (delimit D ++ (delimit S ++ T)) R = true ↔
      Valid E (decodeNat S) (decodeNat T) K r := by
  have hs : bitDecode (delimit S ++ R) = some (decodeNat S :: r) := by
    rw [decode_list_delimit, hr]
    rfl
  have ht : bitDecode (α := List ℕ) (delimit T) = some [decodeNat T] := by
    rw [← List.append_nil (delimit T), decode_list_delimit]
    rfl
  simp only [checkRow, afterFrame_delimit, firstFrame_delimit, frameCountEq_decode hr,
    decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq]
  rw [allF_decode (Q := fun a => !decide (decodeNat S = a) && !decide (decodeNat T = a)) hr,
    all2_decode (Q := fun a b => decide ((a, b) ∈ E ∨ (b, a) ∈ E)) hs (join_codes hr ht)]
  · rw [Valid, ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Prod.forall, Linked, and_assoc]
    constructor
    · rintro ⟨hl, ha, he⟩
      exact ⟨hl, fun h => (ha _ h).1 rfl, fun h => (ha _ h).2 rfl, he⟩
    · rintro ⟨hl, ha, hb, he⟩
      exact ⟨hl, fun a h => ⟨fun e => ha (e.symm ▸ h), fun e => hb (e.symm ▸ h)⟩, he⟩
  · intro a b u v hu hv
    rw [step_eq hE, Option.some.inj hu, Option.some.inj hv]
  · intro a u hu
    rw [avoids, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu]

/-! ### The verifier on raw bits -/

private def checkFields (K : ℕ) (N D S T J w : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit D ++ N)) D &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    !decide (decodeNat S = decodeNat T) && decide (decodeNat [] < decodeNat J) &&
    !decide (decodeNat N < decodeNat J) && !decide (decodeNat N < decodeNat (encodeNat K)) &&
    frameCountEq J w && unique (unframeBits w) &&
    allF (checkRow K) (delimit D ++ (delimit S ++ T)) w

private def verify (K : ℕ) (q : Bits × Bits) : Bool :=
  let x := q.1
  let r := afterFrame (afterFrame x)
  (bitDecode (α := FixedLengthInstance) x).isSome && (bitDecode (α := Rows) q.2).isSome &&
    checkFields K (firstFrame x) (firstFrame (afterFrame x)) (firstFrame r)
      (firstFrame (afterFrame r)) (afterFrame (afterFrame r)) q.2

private theorem verify_iff {K : ℕ} (hK : 4 ≤ K) {x w : Bits} {n s t J : ℕ} {E : Edges} {C : Rows}
    (hx : bitDecode x = some (n, E, s, t, J)) (hw : bitDecode w = some C) :
    verify K (x, w) = true ↔ WellFormed (n, E, s, t, J, K) ∧ C.length = J ∧
      unframeBits w = bitEncode C.flatten ∧ C.flatten.Nodup ∧ ∀ r ∈ C, Valid E s t K r := by
  classical
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hE, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, h₃⟩ := decode_pair_fields h₂
  obtain ⟨ht, hj⟩ := decode_pair_fields h₃
  have hall := allF_decode (P := checkRow K) (Q := fun r => decide (Valid E s t K r))
    (c := delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++
        firstFrame (afterFrame (afterFrame (afterFrame x))))) hw (by
          intro b r hb
          rw [Bool.eq_iff_iff, row_iff K hE hb, Option.some.inj hs, Option.some.inj ht,
            decide_eq_true_iff])
  have hk : 0 < K := by omega
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkFields, Bool.and_eq_true,
    graph_check hn hE, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    frameCountEq_decode hw, unique_iff (flatten_decode hw), hall, List.all_eq_true,
    Option.some.inj hn, Option.some.inj hs, Option.some.inj ht, Option.some.inj hj,
    decode_encodeNat, not_lt, WellFormed, GraphColoring.WellFormed, hk, true_and, and_assoc]
  rfl

private theorem polyRow (K : ℕ) : IsPolyTime fun x => checkRow K (firstFrame x) (afterFrame x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hEdge : IsPolyTime fun x => sameEdge (firstFrame x) (afterFrame x) :=
    combine Bool.or (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
      (polyNatEq (f.comp a) (a.comp a))) (combine Bool.and (polyNatEq (f.comp f) (a.comp a))
      (polyNatEq (f.comp a) (a.comp f)))
  have hStep : IsPolyTime fun x => step (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) := polyAnyF hEdge (polyPack (a.comp f) (a.comp a)) f
  have hAvoid : IsPolyTime fun x => avoids (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNotB (polyNatEq (f.comp f) a)) (polyNotB (polyNatEq (f.comp a) a))
  have p := f.comp a
  exact combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst (encodeNat (K - 1))) a)
    (polyAllF hAvoid p a)) (polyAll2 hStep (f.comp f) (polyPack (p.comp f) a)
      (polyAppend a ((p.comp a).comp polyDelimit)))

private theorem polyFields (K : ℕ) {N D S T J W : Bits → Bits}
    (hn : IsPolyTime N) (hd : IsPolyTime D) (hs : IsPolyTime S) (ht : IsPolyTime T)
    (hj : IsPolyTime J) (hw : IsPolyTime W) :
    IsPolyTime fun x => checkFields K (N x) (D x) (S x) (T x) (J x) (W x) := by
  have hg := (polyPair (polyPack hn (polyPack hd hn)) hd).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hflat := hw.comp (show IsPolyTime unframeBits from polyBlocks _ _ _)
  have hb := (hflat.comp (show IsPolyTime badDigits from polyBlocks _ _ _)).comp polyIsEmpty
  have hc := (polyPair hflat (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hv := polyAllF (polyRow K) (polyPack hd (polyPack hs ht)) hw
  have endpoints := combine Bool.and (combine Bool.and (combine Bool.and hg (polyNatLt hs hn))
    (polyNatLt ht hn)) (polyNotB (polyNatEq hs ht))
  have bounds := combine Bool.and (combine Bool.and (combine Bool.and endpoints
    (polyNatLt (polyConst []) hj)) (polyNotB (polyNatLt hn hj)))
    (polyNotB (polyNatLt hn (polyConst (encodeNat K))))
  exact combine Bool.and (combine Bool.and (combine Bool.and bounds (polyFrameCountEq hj hw))
    (combine Bool.and hb hc)) hv

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hbits
  have w := polyAfterFrame.comp hbits
  have edges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable FixedLengthInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod edges (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have rows : PolyDecodable Rows := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have r := (x.comp polyAfterFrame).comp polyAfterFrame
  have h := polyFields K (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    (r.comp polyFirstFrame) ((r.comp polyAfterFrame).comp polyFirstFrame)
    ((r.comp polyAfterFrame).comp polyAfterFrame) w
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (rows _ w)) h) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    fixedLengthDec K ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨2 * Polynomial.X * (2 * (Polynomial.C K * (2 * (Polynomial.X + 1) + 1)) + 1),
    verify K, polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := FixedLengthInstance) x with
  | none => simp [fixedLengthDec, hx, verify]
  | some i =>
    obtain ⟨n, E, s, t, J⟩ := i
    simp only [fixedLengthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hl, hd, hv⟩ := rows_of_feasible (n := n) (E := E) (s := s) (t := t) (J := J) hK hf
      refine ⟨bitEncode C, ?_, (verify_iff hK hx (bitDecode_bitEncode C)).mpr
        ⟨hw, hl, flatten_encode C, hd, hv⟩⟩
      simpa using short_rows hx hw hK hd hv
    · rintro ⟨w, -, h⟩
      have hdec : (bitDecode (α := Rows) w).isSome = true := by
        simp only [verify, Bool.and_eq_true] at h
        exact h.1.2
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨hw, hl, -, hd, hv⟩ := (verify_iff hK hx hC).mp h
      exact ⟨hw, feasible_of_rows hw hK hl hd hv⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK
