/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# HAMILTONIAN CIRCUIT on regular graphs belongs to NP

The witness lists the vertices between the two visits to vertex zero. The verifier compares
`0 :: U` and `U ++ [0]` in lockstep, checking adjacency, and checks that the latter lists every
vertex once. It uses that same list to enumerate neighbours: for fixed `k`, searching for a
strictly decreasing sequence of `k` neighbours, but not `k + 1`, takes a fixed nesting depth of
polynomial-time loops. No loop runs up to the potentially exponential binary vertex count.

The witness is short because positive regular degree puts every vertex among the endpoints of
the explicit edge list. All comparisons use decoded numbers, even on noncanonical inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### Comparing decoded entries without assuming canonical payloads -/

-- Drop a frame only if it is absent from the rest. At the first duplicate the scan stalls.
private def peel (eq : Bits → Bits → Bool) (s : Bits) : Bits :=
  if anyF eq (firstFrame s) (afterFrame s) then s else afterFrame s

private def distinctFrames (eq : Bits → Bits → Bool) (s : Bits) : Bool :=
  ((peel eq)^[(bitEncode s).length + 1] s).isEmpty

private theorem polyDistinct {eq : Bits → Bits → Bool}
    (heq : IsPolyTime fun s => eq (firstFrame s) (afterFrame s)) :
    IsPolyTime (distinctFrames eq) := by
  have h : IsPolyTime (peel eq) :=
    polyIte (polyAnyF heq polyFirstFrame polyAfterFrame)
      (show IsPolyTime (fun s : Bits => s) from ⟨Turing.idComputableInPolyTime bitEncode⟩)
      polyAfterFrame
  refine (h.iterate 0 fun s => ?_).comp polyIsEmpty
  rw [length_bitEncode_bits, length_bitEncode_bits, peel]
  have := length_afterFrame_le s
  split <;> omega

private theorem distinctFrames_iff {α : Type} [BitstringEncoding α]
    {eq : Bits → Bits → Bool}
    (heq : ∀ {p q : Bits} {a b : α}, bitDecode p = some a → bitDecode q = some b →
      (eq p q = true ↔ a = b)) {s : Bits} {L : List α} (hs : bitDecode s = some L) :
    distinctFrames eq s = true ↔ L.Nodup := by
  classical
  suffices ∀ (m : ℕ) (t : Bits) (l : List α), bitDecode t = some l → l.length ≤ m →
      ((peel eq)^[m] t = [] ↔ l.Nodup) by
    have hl := decoded_list_length_le hs
    simpa [distinctFrames] using this ((bitEncode s).length + 1) s L hs
      (by rw [length_bitEncode_bits]; omega)
  intro m
  induction m with
  | zero =>
    intro t l h hl
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hlen := length_eq_of_mapM_eq_some bitDecode hm
    have : bs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [blocks_decode_sound hb, this, show l = [] from List.length_eq_zero_iff.mp (by omega)]
    simp
  | succ m ih =>
    intro t l h hl
    rw [Function.iterate_succ_apply]
    by_cases ht : t = []
    · subst t
      exact ih [] l h ((decoded_list_length_le h).trans (Nat.zero_le m))
    cases hu : undelimit t with
    | none => rw [decode_list_none_of_undelimit_none ht hu] at h; contradiction
    | some pr =>
      obtain ⟨p, r⟩ := pr
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu] at h ht ⊢
      rw [decode_list_delimit] at h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp h
      have hm : anyF eq p r = as.any (fun b => decide (a = b)) := by
        apply anyF_decode has
        intro q b hb
        rw [Bool.eq_iff_iff, heq ha hb, decide_eq_true_iff]
      have step : peel eq (delimit p ++ r) = if a ∈ as then delimit p ++ r else r := by
        simp [peel, hm]
      rw [List.nodup_cons]
      by_cases hmem : a ∈ as
      · rw [ite_eq_left hmem] at step
        rw [step, Function.iterate_fixed step]
        simp [ht, hmem]
      · rw [step, ite_eq_right hmem, ih r as has (by simpa using hl)]
        simp [hmem]

private def sameNat (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def sameEdge (a b : Bits) : Bool :=
  sameNat (firstFrame a) (firstFrame b) && sameNat (afterFrame a) (afterFrame b)

private theorem sameEdge_iff {p q : Bits} {a b : ℕ × ℕ}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    sameEdge p q = true ↔ a = b := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  obtain ⟨hc, hd⟩ := decode_pair_fields hq
  simp [sameEdge, sameNat, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Prod.ext_iff]

private theorem polySameEdge : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

/-! ### Adjacency and degree -/

private def linked (E : Edges) (a b : ℕ) : Bool :=
  decide (a ≠ b) && (E.contains (a, b) || E.contains (b, a))

private theorem linked_iff {i : HamiltonianCycleUndirectedInstance} (a b : Fin i.1) :
    linked i.2 a b = true ↔ (Graph i).Adj a b := by
  change _ ↔ a ≠ b ∧ ((a.val, b.val) ∈ i.2 ∨ (b.val, a.val) ∈ i.2)
  simp [linked, Fin.ext_iff]

-- A strictly decreasing sequence of `j` neighbours, all below `b`.
private def neighbours (E : Edges) (V : List ℕ) (v : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | j + 1, b => V.any fun y => decide (y < b) && linked E v y && neighbours E V v j y

open Classical in
private theorem neighbours_iff {i : HamiltonianCycleUndirectedInstance} {V : List ℕ}
    (hb : ∀ a ∈ V, a < i.1) (hall : ∀ y : Fin i.1, y.val ∈ V) (v : Fin i.1) (j b : ℕ) :
    neighbours i.2 V v j b = true ↔
      j ≤ ((Graph i).neighborFinset v |>.filter fun y => y.val < b).card := by
  induction j generalizing b with
  | zero => simp [neighbours]
  | succ j ih =>
    let S (u : ℕ) := (Graph i).neighborFinset v |>.filter fun y => y.val < u
    change _ ↔ j + 1 ≤ (S b).card
    simp only [neighbours, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨a, ha, ⟨hlt, hadj⟩, hj⟩
      let y : Fin i.1 := ⟨a, hb a ha⟩
      have hy : y ∈ S b := Finset.mem_filter.mpr
        ⟨((Graph i).mem_neighborFinset v y).mpr ((linked_iff v y).mp hadj), hlt⟩
      have hsub : S a ⊂ S b := by
        refine ⟨Finset.monotone_filter_right _ (fun z _ hz => lt_trans hz hlt), ?_⟩
        intro h
        exact (lt_irrefl a) (Finset.mem_filter.mp (h hy)).2
      exact lt_of_le_of_lt hj (Finset.card_lt_card hsub)
    · intro h
      have hn : (S b).Nonempty := Finset.card_pos.mp (by omega)
      let y := (S b).max' hn
      have hy : y ∈ S b := (S b).max'_mem hn
      obtain ⟨hadj, hlt⟩ := Finset.mem_filter.mp hy
      have hadj' := ((Graph i).mem_neighborFinset v y).mp hadj
      refine ⟨y, hall y, ⟨hlt, (linked_iff v y).mpr hadj'⟩, ?_⟩
      have hsub : (S b).erase y ⊆ S y.val := fun z hz =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).1,
          (S b).lt_max'_of_mem_erase_max' hn hz⟩
      apply le_trans _ (Finset.card_le_card hsub)
      rw [Finset.card_erase_of_mem hy]
      omega

open Classical in
private theorem degree_iff {i : HamiltonianCycleUndirectedInstance} {V : List ℕ}
    (hb : ∀ a ∈ V, a < i.1) (hall : ∀ y : Fin i.1, y.val ∈ V) (k : ℕ) :
    (V.all fun v => neighbours i.2 V v k i.1 && !neighbours i.2 V v (k + 1) i.1) = true ↔
      (Graph i).IsRegularOfDegree k := by
  have h (v : Fin i.1) (j : ℕ) : neighbours i.2 V v j i.1 = true ↔ j ≤ (Graph i).degree v := by
    rw [neighbours_iff hb hall v, Finset.filter_true_of_mem (fun y _ => y.isLt),
      SimpleGraph.card_neighborFinset_eq_degree]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · intro hv v
    have := hv v (hall v)
    rw [h, h] at this
    omega
  · intro hr a ha
    let v : Fin i.1 := ⟨a, hb a ha⟩
    exact ⟨(h v k).mpr (hr v).ge, fun ht => by
      have := (h v (k + 1)).mp ht
      rw [hr v] at this
      omega⟩

/-! ### Passing orders and Hamiltonian walks -/

private def Passes (k : ℕ) (i : HamiltonianCycleUndirectedInstance) (U : List ℕ) : Prop :=
  let V := U ++ [0]
  3 ≤ i.1 ∧ i.2.Nodup ∧
    (∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    V.Nodup ∧ V.length = i.1 ∧ (∀ a ∈ V, a < i.1) ∧
    (0 :: V).IsChain (fun x y => linked i.2 x y = true) ∧
    (V.all fun v => neighbours i.2 V v k i.1 && !neighbours i.2 V v (k + 1) i.1) = true

private theorem sound {k : ℕ} {i : HamiltonianCycleUndirectedInstance} {U : List ℕ}
    (h : Passes k i U) : WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨hn, hE, he, hd, hl, hb, hc, hr⟩ := h
  let V := U ++ [0]
  have hall (y : Fin i.1) : y.val ∈ V := by
    have hsub : V.Subperm (List.range i.1) :=
      hd.subperm (fun a ha => List.mem_range.mpr (hb a ha))
    exact (hsub.perm_of_length_le (by rw [List.length_range]; exact hl.ge)).mem_iff.mpr
      (List.mem_range.mpr y.isLt)
  refine ⟨⟨⟨by omega, hE, he⟩, (degree_iff hb hall k).mp hr⟩, hn, ?_⟩
  let z : Fin i.1 := ⟨0, by omega⟩
  let L : List (Fin i.1) := V.pmap (fun a ha => ⟨a, ha⟩) hb
  have hL : L.map Fin.val = V := by
    unfold L
    rw [List.map_pmap]
    simp
  have hlen : L.length = i.1 := by rw [← List.length_map (f := Fin.val), hL]; exact hl
  apply SimpleGraph.IsHamiltonian.of_cyclic_list (Graph i) (z :: L) (by simp)
  · apply Fin.ext
    have hmap : (z :: L).map Fin.val = (0 :: U) ++ [0] := by rw [List.map_cons, hL]; rfl
    have hend := congrArg List.getLast? hmap
    rw [List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
      Option.map_some, List.getLast?_concat] at hend
    exact (Option.some.inj hend).symm
  · apply List.isChain_of_isChain_map (S := fun a b => linked i.2 a b = true)
      Fin.val (fun a b => (linked_iff a b).mp)
    rw [List.map_cons, hL]
    exact hc
  · exact List.Nodup.of_map Fin.val (hL ▸ hd : (L.map Fin.val).Nodup)
  · intro v
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp (show v.val ∈ L.map Fin.val by rw [hL]; exact hall v)
    exact Fin.ext heq ▸ hw
  · simpa [hlen] using hn

private theorem complete {k : ℕ} {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed k i)
    (hf : HamiltonianCycleUndirectedFeasible i) : ∃ U, Passes k i U := by
  classical
  obtain ⟨hn, hG⟩ := hf
  let z : Fin i.1 := ⟨0, by omega⟩
  let _ : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle z
  let U := p.tail.support.dropLast.map Fin.val
  have eq : U ++ [0] = p.tail.support.map Fin.val := by
    have he := List.dropLast_append_getLast p.tail.support_ne_nil
    rw [SimpleGraph.Walk.getLast_support] at he
    exact (List.map_append (f := Fin.val) ..).symm.trans (congrArg (List.map Fin.val) he)
  have ht := hp.isHamiltonian_tail
  have hb (a : ℕ) (ha : a ∈ p.tail.support.map Fin.val) : a < i.1 := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  refine ⟨U, ?_⟩
  unfold Passes
  rw [eq]
  refine ⟨hn, hw.1.2.1, hw.1.2.2, ht.isPath.support_nodup.map Fin.val_injective,
    by rw [List.length_map, ht.length_support, Fintype.card_fin], hb, ?_, ?_⟩
  · have hc := List.isChain_map_of_isChain (S := fun a b => linked i.2 a b = true)
      Fin.val (fun a b => (linked_iff a b).mpr) p.isChain_adj_support
    rw [← SimpleGraph.Walk.cons_support_tail hp.not_nil, List.map_cons] at hc
    exact hc
  · exact (degree_iff hb (fun y => List.mem_map_of_mem (ht.mem_support y)) k).mpr hw.2

/-! ### The verifier on raw frames -/

private def hasEdge (E a b : Bits) : Bool := anyF sameEdge (delimit a ++ b) E

private def linkedRaw (E a b : Bits) : Bool :=
  !sameNat a b && (hasEdge E a b || hasEdge E b a)

private def proper (x e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame x)) &&
    !sameNat (firstFrame e) (afterFrame e) && !hasEdge (afterFrame x) (afterFrame e) (firstFrame e)

-- Each recursive call sees a smaller fixed depth. The context holds the bound, vertex,
-- edge list and vertex enumeration, in that order.
private def search : ℕ → Bits → Bits → Bits → Bits → Bool
  | 0, _, _, _, _ => true
  | j + 1, E, V, v, b =>
    anyF (fun c y =>
      let d := afterFrame c
      let t := afterFrame d
      decide (decodeNat y < decodeNat (firstFrame c)) &&
        linkedRaw (firstFrame t) (firstFrame d) y &&
        search j (firstFrame t) (afterFrame t) (firstFrame d) y)
      (delimit b ++ (delimit v ++ (delimit E ++ V))) V

private def regularAt (k : ℕ) (c v : Bits) : Bool :=
  let x := firstFrame c
  let V := afterFrame c
  search k (afterFrame x) V v (firstFrame x) && !search (k + 1) (afterFrame x) V v (firstFrame x)

private def checkRaw (k : ℕ) (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := afterFrame x
  let V := w ++ delimit []
  decide (decodeNat (bitEncode 2) < decodeNat N) && distinctFrames sameEdge E &&
    allF proper x E && distinctFrames sameNat V && frameCountEq N V &&
    allF (fun b y => decide (decodeNat y < decodeNat b)) N V &&
    all2 linkedRaw E (delimit [] ++ w) V && allF (regularAt k) (delimit x ++ V) V

private def verify (k : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkRaw k q.1 q.2

private theorem hasEdge_eq {r : Bits} {E : Edges} (hE : bitDecode r = some E) (a b : Bits) :
    hasEdge r a b = E.contains (decodeNat a, decodeNat b) := by
  rw [hasEdge, ← List.any_beq', anyF_decode hE]
  intro p e he
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  rw [Bool.eq_iff_iff, beq_iff_eq]
  simp only [sameEdge, sameNat, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
    Option.some.inj hb, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  exact and_congr eq_comm eq_comm

private theorem linkedRaw_eq {r : Bits} {E : Edges} (hE : bitDecode r = some E) (a b : Bits) :
    linkedRaw r a b = linked E (decodeNat a) (decodeNat b) := by
  simp [linkedRaw, linked, sameNat, hasEdge_eq hE]

private theorem search_eq {r s : Bits} {E : Edges} {V : List ℕ} (hE : bitDecode r = some E)
    (hV : bitDecode s = some V) (j : ℕ) (v b : Bits) :
    search j r s v b = neighbours E V (decodeNat v) j (decodeNat b) := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    rw [search, neighbours, anyF_decode hV]
    intro y a ha
    simp only [firstFrame_delimit, afterFrame_delimit, linkedRaw_eq hE, ih, Option.some.inj ha]

private theorem decode_zero_ends {w : Bits} {U : List ℕ} (hw : bitDecode w = some U) :
    bitDecode (delimit [] ++ w) = some (0 :: U) ∧
    bitDecode (w ++ delimit []) = some (U ++ [0]) := by
  rw [decode_list_nat] at hw
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  have h (qs : List Bits) : bitDecode (α := List ℕ) (qs.map delimit).flatten =
      some (qs.map decodeNat) := by rw [decode_list_nat, undelimitBlocks_flatten_delimit]; rfl
  rw [blocks_decode_sound hp]
  refine ⟨h ([] :: ps), ?_⟩
  have ha := h (ps ++ [[]])
  rw [List.map_append, List.flatten_append, List.map_append] at ha
  simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, show decodeNat [] = 0 from rfl] using ha

private theorem checkRaw_iff {x w : Bits} {i : HamiltonianCycleUndirectedInstance} {U : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some U) (k : ℕ) :
    checkRaw k x w = true ↔ Passes k i U := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hL, hV⟩ := decode_zero_ends hw
  have h2 : decodeNat (bitEncode 2) = 2 := Option.some.inj (bitDecode_bitEncode (2 : ℕ))
  have hn := Option.some.inj hN
  have proper_iff : allF proper x (afterFrame x) = true ↔
      ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2 := by
    rw [allF_decode (Q := fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ i.2)) hE]
    · simp
    · intro q e he
      obtain ⟨ha, hb⟩ := decode_pair_fields he
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp [proper, sameNat, hasEdge_eq hE, hn, Option.some.inj ha,
        Option.some.inj hb, and_assoc]
  have hd : distinctFrames sameNat (w ++ delimit []) = true ↔ (U ++ [0]).Nodup := by
    apply distinctFrames_iff _ hV
    intro p q a b hp hq
    simp [sameNat, Option.some.inj hp, Option.some.inj hq]
  have hlt : allF (fun b y => decide (decodeNat y < decodeNat b)) (firstFrame x)
      (w ++ delimit []) = (U ++ [0]).all (fun y => decide (y < i.1)) := by
    apply allF_decode hV
    intro y a ha
    rw [Option.some.inj ha, hn]
  have hc : all2 linkedRaw (afterFrame x) (delimit [] ++ w) (w ++ delimit []) = true ↔
      (0 :: (U ++ [0])).IsChain (fun a b => linked i.2 a b = true) := by
    rw [all2_decode (Q := linked i.2) hL hV (fun a b v u ha hb => by
      rw [linkedRaw_eq hE, Option.some.inj ha, Option.some.inj hb]),
      ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip,
      Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    exact and_congr_right fun _ => ⟨fun h _ _ hmem => h _ hmem, fun h ⟨_, _⟩ hmem => h hmem⟩
  have hr : allF (regularAt k) (delimit x ++ (w ++ delimit [])) (w ++ delimit []) =
      (U ++ [0]).all fun v => neighbours i.2 (U ++ [0]) v k i.1 &&
        !neighbours i.2 (U ++ [0]) v (k + 1) i.1 := by
    apply allF_decode hV
    intro v a ha
    simp only [regularAt, firstFrame_delimit, afterFrame_delimit, search_eq hE hV,
      Option.some.inj ha, hn]
  simp only [checkRaw, Passes, Bool.and_eq_true, decide_eq_true_eq, h2, hn,
    distinctFrames_iff sameEdge_iff hE, proper_iff, hd, frameCountEq_decode hV, hlt, hc, hr,
    List.all_eq_true, and_assoc]
  rfl

/-! ### Polynomial time -/

private theorem polyHasEdge {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => hasEdge (E s) (a s) (b s) :=
  polyAnyF polySameEdge (polyPack ha hb) hE

private theorem polyLinked {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => linkedRaw (E s) (a s) (b s) :=
  combine Bool.and (polyNotB (polyNatEq ha hb))
    (combine Bool.or (polyHasEdge hE ha hb) (polyHasEdge hE hb ha))

private theorem polySearch (j : ℕ) {E V v b : Bits → Bits} (hE : IsPolyTime E) (hV : IsPolyTime V)
    (hv : IsPolyTime v) (hb : IsPolyTime b) :
    IsPolyTime fun s => search j (E s) (V s) (v s) (b s) := by
  induction j generalizing E V v b with
  | zero => exact (polyConst []).comp polyIsEmpty
  | succ j ih =>
    have hF := polyFirstFrame
    have hA := polyAfterFrame
    have hd := hF.comp hA
    have ht := hd.comp hA
    simp only [search]
    exact polyAnyF (combine Bool.and (combine Bool.and (polyNatLt hA (hF.comp hF))
      (polyLinked (ht.comp hF) (hd.comp hF) hA)) (ih (ht.comp hF) (ht.comp hA) (hd.comp hF) hA))
      (polyPack hb (polyPack hv (polyPack hE hV))) hV

private theorem polyCheck (k : ℕ) {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw k (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hx.comp hF
  have hE := hx.comp hA
  have hV := polyAppend hw (polyConst (delimit []))
  have hp : IsPolyTime fun s => proper (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
      (polyNatLt (hA.comp hA) (hF.comp hF))) (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyHasEdge (hF.comp hA) (hA.comp hA) (hA.comp hF)))
  have heq : IsPolyTime fun s => sameNat (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hr : IsPolyTime fun s => regularAt k (firstFrame s) (afterFrame s) := by
    have h := fun j => polySearch j ((hF.comp hF).comp hA) (hF.comp hA) hA ((hF.comp hF).comp hF)
    exact combine Bool.and (h k) (polyNotB (h (k + 1)))
  have h₁ := combine Bool.and (polyNatLt (polyConst (bitEncode 2)) hN)
    (hE.comp (polyDistinct polySameEdge))
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyAllF hp hx hE))
    (hV.comp (polyDistinct heq))
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameCountEq hN hV))
    (polyAllF (P := fun b y => decide (decodeNat y < decodeNat b)) (polyNatLt hA hF) hN hV)
  have h₄ := polyAll2 (P := linkedRaw) (polyLinked hF (hA.comp hF) (hA.comp hA)) hE
    (polyPack (polyConst []) hw) hV
  exact combine Bool.and (combine Bool.and h₃ h₄) (polyAllF hr (polyPack hx hV) hV)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hI : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hU := polyDecodable_list polyDecodable_nat
  have hdec := combine Bool.and (hI _ hx) (hU _ hw)
  refine polyFromRaw (combine Bool.and hdec (polyCheck k hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Witness length and NP membership -/

-- The endpoints cover all vertices. This is where a positive lower bound on `k` is used.
private theorem short {k : ℕ} (hk : 0 < k) {x : Bits} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) (hw : WellFormed k i) {U : List ℕ} (h : Passes k i U) :
    (bitEncode U).length ≤ 10 * (x.length + 1) ^ 2 := by
  classical
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  have hsub : List.range i.1 ⊆ ends := by
    intro a ha
    let v : Fin i.1 := ⟨a, List.mem_range.mp ha⟩
    have hpos : 0 < (Graph i).degree v := by rw [hw.2 v]; exact hk
    obtain ⟨u, hu⟩ := ((Graph i).degree_pos_iff_exists_adj v).mp hpos
    change v ≠ u ∧ ((a, u.val) ∈ i.2 ∨ (u.val, a) ∈ i.2) at hu
    rcases hu.2 with h₁ | h₂
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (f := Prod.fst) h₁))
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem (f := Prod.snd) h₂))
  have hn := (List.nodup_range.subperm hsub).length_le
  simp only [List.length_range, ends, List.length_append, List.length_map] at hn
  have he := decoded_snd_list_length_le hx
  obtain ⟨-, -, -, -, hl, hb, -⟩ := h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  apply (bounded_nat_list_encode_length_le U i.1 (by omega)
    (fun a ha => hb a (List.mem_append.mpr (.inl ha)))).trans
  have hmul := Nat.mul_le_mul (show i.1 ≤ 2 * x.length by omega)
    (show 2 * i.1 + 1 ≤ 4 * x.length + 1 by omega)
  nlinarith

/-- **HAMILTONIAN CIRCUIT on `k`-regular graphs belongs to NP for every fixed `k ≥ 4`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitRegular_mem_NP (k : ℕ) (_hk : 4 ≤ k) :
    hamiltonianCircuitRegularDec k ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [hamiltonianCircuitRegularDec, hx, verify]
  | some i =>
    simp only [hamiltonianCircuitRegularDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨U, hU⟩ := complete hw hf
      refine ⟨bitEncode U, ?_, ?_⟩
      · simpa using short (by omega) hx hw hU
      · simp [verify, hx, (checkRaw_iff hx (bitDecode_bitEncode U) k).mpr hU]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some U =>
        apply sound (U := U)
        simp only [verify, Bool.and_eq_true] at hv
        exact (checkRaw_iff hx hw k).mp hv.2

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitRegular
