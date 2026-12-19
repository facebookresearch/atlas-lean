/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# DOMINATING SET on locally connected graphs belongs to NP

This module proves `dominatingSetLocallyConnected_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  gcInst gcCheck_eq decode_shift)

private abbrev Row := ℕ × ℕ × List ℕ
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List Row

private def linked (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !(decide (a = b)) && E.any fun e => decide (e = (a, b)) || decide (e = (b, a))

private theorem linked_iff {i : DominatingSetInstance} {a b : Fin i.1} :
    linked i.2.1 a b = true ↔ (Graph i).Adj a b := by
  simp [linked, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff, and_or_left, exists_or]

private def descent (E : List (ℕ × ℕ)) (R : List Row) (t : Row) : Bool :=
  linked E t.1 t.2.1 && R.all fun u =>
    !linked E t.1 u.1 || decide (u.1 = t.2.1) || R.any fun w =>
      linked E t.1 w.1 && linked E u.1 w.1 &&
        decide (t.2.2.getD w.1 0 < t.2.2.getD u.1 0)

private def check (i : DominatingSetInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 &&
    decide (0 < i.2.2) && !(decide (i.1 < i.2.2)) && !(decide (i.2.2 < c.2.1.length)) &&
    decide (c.2.2.length = i.1) && ascending Prod.fst c.2.2 (i.1, 0, []) &&
    c.2.2.all fun t => decide (t.2.1 < i.1) && descent i.2.1 c.2.2 t &&
      c.2.1.any fun u => decide (u < i.1) && (decide (u = t.1) || linked i.2.1 u t.1)

/-! ### Correctness of the checks on decoded data -/

private theorem connected_of_descent {i : DominatingSetInstance} {R : List Row}
    (cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val) (bound : ∀ t ∈ R, t.1 < i.1)
    {v r : Fin i.1} {D : List ℕ} (h : descent i.2.1 R (v.val, r.val, D) = true) :
    ((Graph i).induce ((Graph i).neighborSet v)).Connected := by
  simp only [descent, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  let N := (Graph i).neighborSet v
  let root : N := ⟨r, linked_iff.mp h.1⟩
  let H := (Graph i).induce N
  have reach : ∀ d, ∀ u : N, D.getD u.val.val 0 = d → H.Reachable u root := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u hu
      obtain ⟨t, ht, he⟩ := cover u.val
      have step := h.2 t ht
      rw [he, linked_iff.mpr (show (Graph i).Adj v u.val from u.property)] at step
      rcases step with (hf | hr) | ⟨w, hw, ⟨hv, ha⟩, hd⟩
      · contradiction
      · exact (show u = root from Subtype.ext (Fin.ext hr)) ▸ SimpleGraph.Reachable.rfl
      · let p : Fin i.1 := ⟨w.1, bound w hw⟩
        let q : N := ⟨p, (linked_iff (i := i) (a := v) (b := p)).mp hv⟩
        have hadj : H.Adj u q := (linked_iff (i := i) (a := u.val) (b := p)).mp ha
        exact hadj.reachable.trans (ih _ (hd.trans_eq hu) q rfl)
  have : Nonempty N := ⟨root⟩
  exact ⟨fun a b => (reach _ a rfl).trans (reach _ b rfl).symm⟩

private theorem sound {i : DominatingSetInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨C, L, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hk⟩, hkn⟩, hl⟩, hlen⟩, ha⟩, rows⟩ := h
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
  have cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val := by
    intro v
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    refine mem_of_pairwise hp ?_ (by simpa using hlen) v.isLt
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact hb t ht
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ L
  refine ⟨⟨(GraphColoring.Verification.sound hc).1, hk, hkn, ?_⟩, S, ?_, ?_⟩
  · intro v
    obtain ⟨⟨a, r, D⟩, ht, he⟩ := cover v
    dsimp only at he
    subst a
    obtain ⟨⟨hr, hd⟩, -⟩ := rows _ ht
    exact connected_of_descent cover hb (r := ⟨r, hr⟩) (D := D) hd
  · have hsub : S.map Fin.valEmbedding ⊆ L.toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_map Fin.valEmbedding]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le L).trans hl)
  · intro v
    obtain ⟨t, ht, he⟩ := cover v
    obtain ⟨u, hu, hub, hdom⟩ := (rows t ht).2
    rw [he] at hdom
    have hm : (⟨u, hub⟩ : Fin i.1) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rcases hdom with heq | hadj
    · exact Or.inl ((show (⟨u, hub⟩ : Fin i.1) = v from Fin.ext heq) ▸ hm)
    · exact Or.inr ⟨_, hm, linked_iff.mp hadj⟩

-- A row can be chosen independently of the other rows: only their keys matter.
private theorem row_exists {i : DominatingSetInstance} (v : Fin i.1)
    (h : ((Graph i).induce ((Graph i).neighborSet v)).Connected) :
    ∃ t : Row, t.1 = v.val ∧ t.2.1 < i.1 ∧ (bitEncode t.2.2).length ≤ i.1 * (2 * i.1 + 1) ∧
      ∀ R : List Row, (∀ u : Fin i.1, ∃ s ∈ R, s.1 = u.val) →
        (∀ s ∈ R, s.1 < i.1) → descent i.2.1 R t = true := by
  classical
  let N := (Graph i).neighborSet v
  let H := (Graph i).induce N
  obtain ⟨r⟩ := h.nonempty
  let depth (u : Fin i.1) := if hu : u ∈ N then H.dist r ⟨u, hu⟩ else 0
  let D := List.ofFn depth
  have hd (u : N) : D.getD u.val.val 0 = H.dist r u := by
    rw [List.getD_eq_getElem _ _ (by simp [D])]
    simp [D, depth, u.property]
  refine ⟨(v.val, r.val.val, D), rfl, r.val.isLt, ?_, ?_⟩
  · refine bounded_nat_list_encode_length_le D i.1 (by simp [D]) ?_
    intro d hd'
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hd'
    unfold depth
    split
    · rename_i hu
      obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist r ⟨u, hu⟩
      have hlt := hp.length_lt
      rw [hl] at hlt
      exact hlt.trans_le (by
        simpa only [Fintype.card_fin] using
          Fintype.card_le_of_injective (Subtype.val : N → Fin i.1) Subtype.val_injective)
    · exact Nat.zero_lt_of_lt v.isLt
  · intro R cover bound
    simp only [descent, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨linked_iff.mpr (show (Graph i).Adj v r.val from r.property), fun s hs => ?_⟩
    by_cases hs' : linked i.2.1 v.val s.1 = true
    · let u : N := ⟨⟨s.1, bound s hs⟩,
        (linked_iff (i := i) (a := v) (b := ⟨s.1, bound s hs⟩)).mp hs'⟩
      by_cases hur : u = r
      · exact Or.inl (Or.inr (congrArg (fun z : N => z.val.val) hur))
      obtain ⟨p, hadj, hdist⟩ := SimpleGraph.exists_parent h hur
      obtain ⟨w, hw, he⟩ := cover p.val
      refine Or.inr ⟨w, hw, ?_⟩
      rw [he]
      refine ⟨⟨linked_iff.mpr (show (Graph i).Adj v p.val from p.property),
        linked_iff.mpr (show (Graph i).Adj u.val p.val from hadj)⟩, ?_⟩
      change D.getD p.val.val 0 < D.getD u.val.val 0
      rw [hd p, hd u]
      exact Nat.lt_of_succ_le hdist.le
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hs'))

-- Nonempty neighbourhoods bound the binary vertex count by the length of the edge list.
private theorem vertex_bound {i : DominatingSetInstance} (h : WellFormed i) :
    i.1 ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : Finset.range i.1 ⊆ ends.toFinset := by
    intro a ha
    let v : Fin i.1 := ⟨a, Finset.mem_range.mp ha⟩
    obtain ⟨u⟩ := (h.2.2.2 v).nonempty
    have hu : (Graph i).Adj v u.val := u.property
    change v ≠ u.val ∧ ((a, u.val.val) ∈ i.2.1 ∨ (u.val.val, a) ∈ i.2.1) at hu
    apply List.mem_toFinset.mpr
    rcases hu.2 with he | he
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩))
  simpa [ends, two_mul] using (Finset.card_le_card hs).trans (List.toFinset_card_le ends)

private theorem complete {x : List Bool} {i : DominatingSetInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DominatingSetFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 160 * (x.length + 1) ^ 3 := by
  classical
  have hcol : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).colorable_of_fintype
  obtain ⟨C, hc, hcl, hcb⟩ := GraphColoring.Verification.complete (K := i.1) hw.1 hcol
  obtain ⟨S, hs, hdom⟩ := hf
  let L := S.toList.map Fin.val
  have hL : L.length ≤ i.2.2 := by simpa [L] using hs
  choose row hkey hroot hdepth hdesc using fun v => row_exists v (hw.2.2.2 v)
  let R := List.ofFn row
  have hr : R.length = i.1 := List.length_ofFn
  have hkeys : R.map Prod.fst = List.range i.1 := by
    apply List.ext_getElem
    · simp [hr]
    · intro j hj hj'
      simp [R, hkey]
  have cover : ∀ v : Fin i.1, ∃ t ∈ R, t.1 = v.val :=
    fun v => ⟨row v, List.mem_ofFn.mpr ⟨v, rfl⟩, hkey v⟩
  have bound : ∀ t ∈ R, t.1 < i.1 := by
    intro t ht
    rw [← List.mem_range, ← hkeys]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  refine ⟨(C, L, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hc, hw.2.1⟩, hw.2.2.1⟩, hL⟩, hr⟩, ?_⟩, ?_⟩
    · refine ascending_iff.mpr ⟨?_, hkeys.symm ▸ List.pairwise_lt_range, bound⟩
      exact List.ne_nil_of_length_pos (hr.symm ▸ hw.2.1.trans_le hw.2.2.1)
    · intro t ht
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
      refine ⟨⟨hroot v, hdesc v R cover bound⟩, ?_⟩
      rw [hkey v]
      have mem (u : Fin i.1) (hu : u ∈ S) : u.val ∈ L :=
        List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩
      rcases hdom v with hv | ⟨u, hu, ha⟩
      · exact ⟨v.val, mem v hv, v.isLt, Or.inl rfl⟩
      · exact ⟨u.val, mem u hu, u.isLt, Or.inr (linked_iff.mpr ha)⟩
  · have hC := GraphColoring.Verification.witness_length_le C (2 * i.2.1.length) hcb
    rw [hcl] at hC
    have hL' := bounded_nat_list_encode_length_le L i.1 (hL.trans hw.2.2.1) (by
      intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      exact u.isLt)
    have hR : (bitEncode R).length ≤ R.length * (2 * (4 * i.1 + 2 + i.1 * (2 * i.1 + 1)) + 1) := by
      refine length_encode_list_le R fun t ht => ?_
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
      change (delimit (bitEncode (row v).1) ++ (delimit (bitEncode (row v).2.1) ++
        bitEncode (row v).2.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hkey]
      have hv := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
      have hu := Nat.size_le.mpr ((hroot v).trans Nat.lt_two_pow_self)
      have := hdepth v
      omega
    rw [hr] at hR
    have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn := (vertex_bound hw).trans (Nat.mul_le_mul_left 2 he)
    change (delimit (bitEncode C) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit]
    calc
      _ ≤ 2 * (x.length * (6 * (2 * x.length) + 3)) + 1 +
          (2 * (2 * x.length * (2 * (2 * x.length) + 1)) + 1 +
            2 * x.length * (2 * (4 * (2 * x.length) + 2 +
              2 * x.length * (2 * (2 * x.length) + 1)) + 1)) := by
        apply Nat.add_le_add
        · gcongr; exact hC.trans (by gcongr)
        · apply Nat.add_le_add
          · gcongr; exact hL'.trans (by gcongr)
          · exact hR.trans (by gcongr)
      _ ≤ _ := by ring_nf; omega

/-! ### Reading the checks on raw bit strings

Each loop over frames takes a context and an entry. The context packs precisely the fields
needed in that loop, with each field except the last delimited. Numeric comparisons decode
both arguments, even on noncanonical encodings.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

-- Context: the endpoints `a, b`.
private def endpointMatch (c e : Bits) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

private def linkedBits (E a b : Bits) : Bool :=
  !(decide (decodeNat a = decodeNat b)) && anyF endpointMatch (delimit a ++ b) E

-- Context: `E, t, u`, where `t` is the centre row and `u` is the vertex seeking a parent.
private def lower (c w : Bits) : Bool :=
  let t := firstFrame (afterFrame c)
  let u := afterFrame (afterFrame c)
  let D := afterFrame (afterFrame t)
  linkedBits (firstFrame c) (firstFrame t) (firstFrame w) &&
    linkedBits (firstFrame c) u (firstFrame w) &&
    decide (decodeNat (frameAt (firstFrame w) D) < decodeNat (frameAt u D))

-- Context: `E, R, t`.
private def step (c u : Bits) : Bool :=
  let t := afterFrame (afterFrame c)
  !linkedBits (firstFrame c) (firstFrame t) (firstFrame u) ||
    decide (decodeNat (firstFrame u) = decodeNat (firstFrame (afterFrame t))) ||
    anyF lower (delimit (firstFrame c) ++ (delimit t ++ firstFrame u)) (firstFrame (afterFrame c))

-- Context: `n, E, v`.
private def dominates (c u : Bits) : Bool :=
  let v := afterFrame (afterFrame c)
  decide (decodeNat u < decodeNat (firstFrame c)) &&
    (decide (decodeNat u = decodeNat v) || linkedBits (firstFrame (afterFrame c)) u v)

-- Context: `n, E, L, R`.
private def rowBits (c t : Bits) : Bool :=
  let E := firstFrame (afterFrame c)
  let R := afterFrame (afterFrame (afterFrame c))
  let r := firstFrame (afterFrame t)
  decide (decodeNat r < decodeNat (firstFrame c)) &&
    (linkedBits E (firstFrame t) r && allF step (delimit E ++ (delimit R ++ t)) R) &&
    anyF dominates (delimit (firstFrame c) ++ (delimit E ++ firstFrame t))
      (firstFrame (afterFrame (afterFrame c)))

private def increasing (_c t u : Bits) : Bool :=
  decide (decodeNat (firstFrame t) < decodeNat (firstFrame u))

private def fields (N E K C L R : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C &&
    decide (decodeNat [] < decodeNat K) && !(decide (decodeNat N < decodeNat K)) &&
    !frameLt K L && frameCountEq N R &&
    all2 increasing [] R (afterFrame R ++ delimit (delimit N ++ [false])) &&
    allF rowBits (delimit N ++ (delimit E ++ (delimit L ++ R))) R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DominatingSetInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem linkedBits_eq {E a b : Bits} {es : List (ℕ × ℕ)} {x y : ℕ}
    (hE : bitDecode E = some es) (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    linkedBits E a b = linked es x y := by
  unfold linkedBits linked
  rw [Option.some.inj ha, Option.some.inj hb]
  congr 1
  refine anyF_decode hE fun e p hp => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  simp only [endpointMatch, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj ha, Option.some.inj hb, Prod.ext_iff, Bool.decide_and]

private theorem depth_eq {D u : Bits} {ds : List ℕ} {a : ℕ} (hD : bitDecode D = some ds)
    (hu : bitDecode u = some a) : decodeNat (frameAt u D) = ds.getD a 0 := by
  rw [← Option.some.inj hu]
  by_cases h : decodeNat u < ds.length
  · rw [List.getD_eq_getElem _ _ h]
    exact Option.some.inj (frameAt_decode hD h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    have ht := frameLt_decode hD u
    rw [decide_eq_false h] at ht
    suffices frameAt u D = [] by rw [this]; rfl
    cases he : undelimitBlocks D with
    | none => simp [frameAt, he]
    | some bs =>
      simp only [frameLt, he, decide_eq_false_iff_not, not_lt] at ht
      simp [frameAt, he, List.getElem?_eq_none ht]

private theorem rowBits_eq {N E L R t : Bits} {n : ℕ} {es : List (ℕ × ℕ)} {l : List ℕ}
    {rows : List Row} {z : Row} (hN : bitDecode N = some n) (hE : bitDecode E = some es)
    (hL : bitDecode L = some l) (hR : bitDecode R = some rows) (ht : bitDecode t = some z) :
    rowBits (delimit N ++ (delimit E ++ (delimit L ++ R))) t =
      (decide (z.2.1 < n) && descent es rows z &&
        l.any fun u => decide (u < n) && (decide (u = z.1) || linked es u z.1)) := by
  obtain ⟨hv, ht'⟩ := decode_pair_fields ht
  obtain ⟨hr, hD⟩ := decode_pair_fields ht'
  simp only [rowBits, firstFrame_delimit, afterFrame_delimit, Option.some.inj hr,
    Option.some.inj hN, linkedBits_eq hE hv hr, descent]
  congr 1
  · congr 1
    congr 1
    refine allF_decode hR fun u p hp => ?_
    have hu := (decode_pair_fields hp).1
    simp only [step, firstFrame_delimit, afterFrame_delimit, linkedBits_eq hE hv hu,
      Option.some.inj hu, Option.some.inj hr]
    congr 1
    refine anyF_decode hR fun w q hq => ?_
    have hw := (decode_pair_fields hq).1
    simp only [lower, firstFrame_delimit, afterFrame_delimit, linkedBits_eq hE hv hw,
      linkedBits_eq hE hu hw, depth_eq hD hw, depth_eq hD hu]
  · refine anyF_decode hL fun u a hu => ?_
    simp only [dominates, firstFrame_delimit, afterFrame_delimit, linkedBits_eq hE hu hv,
      Option.some.inj hu, Option.some.inj hv, Option.some.inj hN]

private theorem verify_eq {x w : Bits} {i : DominatingSetInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, l, rows⟩ := c
  obtain ⟨hN, hx'⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx'
  obtain ⟨hC, hw'⟩ := decode_pair_fields hw
  obtain ⟨hL, hR⟩ := decode_pair_fields hw'
  have hs : bitDecode (α := Row) (delimit (firstFrame x) ++ [false]) = some (n, 0, []) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN]
    rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check,
    gcCheck_eq hN hE hC, frameLt_decode hL, frameCountEq_decode hR,
    Option.some.inj hN, Option.some.inj hK]
  rw [allF_decode hR (fun t z ht => rowBits_eq hN hE hL hR ht)]
  have hinc := all2_decode (P := increasing) (c := [])
    (Q := fun t u => decide (t.1 < u.1)) hR (decode_shift hR hs) (by
      intro t u a b ha hb
      simp only [increasing, Option.some.inj (decode_pair_fields ha).1,
        Option.some.inj (decode_pair_fields hb).1])
  rw [hinc]
  rfl

/-! ### Polynomial time -/

private theorem polyLinked {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => linkedBits (E s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hm : IsPolyTime fun s => endpointMatch (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g)))
      (combine Bool.and (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f)))
  exact combine Bool.and (polyNotB (polyNatEq ha hb)) (polyAnyF hm (polyPack ha hb) he)

private theorem polyLower : IsPolyTime fun s => lower (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := f.comp f
  have t := (f.comp g).comp f
  have u := (f.comp g).comp g
  have w := g.comp f
  have d := (t.comp g).comp g
  exact combine Bool.and (combine Bool.and (polyLinked e (t.comp f) w) (polyLinked e u w))
    (polyNatLt (polyFrameAt w d) (polyFrameAt u d))

private theorem polyStep : IsPolyTime fun s => step (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := f.comp f
  have t := (f.comp g).comp g
  have u := g.comp f
  exact combine Bool.or (combine Bool.or (polyNotB (polyLinked e (t.comp f) u))
    (polyNatEq u ((t.comp g).comp f)))
    (polyAnyF polyLower (polyPack e (polyPack t u)) ((f.comp g).comp f))

private theorem polyRow : IsPolyTime fun s => rowBits (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have n := f.comp f
  have e := (f.comp g).comp f
  have a := (f.comp g).comp g
  have hd : IsPolyTime fun s => dominates (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt g n) (combine Bool.or (polyNatEq g a) (polyLinked e g a))
  have r := (g.comp g).comp f
  have v := g.comp f
  have rows := a.comp g
  exact combine Bool.and (combine Bool.and (polyNatLt r n)
    (combine Bool.and (polyLinked e v r) (polyAllF polyStep (polyPack e (polyPack rows g)) rows)))
    (polyAnyF hd (polyPack n (polyPack e v)) (a.comp f))

private theorem polyFields {N E K C L R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hc : IsPolyTime C) (hl : IsPolyTime L) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (L s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have z := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have gc := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (hn.comp StreamScan.polyDelimit) (he.comp StreamScan.polyDelimit)) hn)
    hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hi : IsPolyTime fun s => increasing (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  have asc := polyAll2 hi (z []) hr (StreamScan.polyAppend (hr.comp g)
    ((polyPack hn (z [false])).comp StreamScan.polyDelimit))
  have rows := polyAllF polyRow (polyPack hn (polyPack he (polyPack hl hr))) hr
  have budget := combine Bool.and (combine Bool.and gc (polyNatLt (z []) hk))
    (polyNotB (polyNatLt hn hk))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and budget
    (polyNotB (polyFrameLt hk hl))) (polyFrameCountEq hn hr)) asc) rows

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := f.comp unframe
  have w := g.comp unframe
  have n := polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod n n)
  have nums := polyDecodable_list n
  have inst : PolyDecodable DominatingSetInstance :=
    polyDecodable_prod n (polyDecodable_prod edges n)
  have cert : PolyDecodable Cert := polyDecodable_prod edges (polyDecodable_prod nums
    (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n nums))))
  have run := polyFields (x.comp f) ((x.comp g).comp f) ((x.comp g).comp g)
    (w.comp f) ((w.comp g).comp f) ((w.comp g).comp g)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) run) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **DOMINATING SET on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem dominatingSetLocallyConnected_mem_NP :
    dominatingSetLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 160 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [dominatingSetLocallyConnectedDec, hx, verify]
  | some i =>
    simp only [dominatingSetLocallyConnectedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hb⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hb, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected
