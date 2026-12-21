/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership of BOUNDED COMPONENT SPANNING FOREST with unit weights and fixed bound

Alongside a GRAPH COLORING witness for the validity of the edge list, give a list of at most
`K` roots and one record `(vertex, root, slot, depth)` per vertex, in vertex order. Slots below
`B` must be distinct within each root class. Each non-root must have a neighbour of smaller
depth in the same class. Hence the classes are connected and have size at most `B`. Conversely,
number each part's vertices and use distances to any chosen root as depths. The explicit list
of weights bounds the number of vertices even though the vertex count is encoded in binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open BoundedComponentSpanningForest (BoundedComponentSpanningForestFeasible)
open MaximumLeafSpanningTree (VRec ascending ascending_iff mem_of_pairwise length_encode_list_le
  length_encode_vrec_le gcInst gcCheck_eq sentinel decode_sentinel decode_shift keyLtRaw
  keyLtRaw_eq)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- A colouring, a list of component roots, and the per-vertex records.
local notation "ForestCert" => List (ℕ × ℕ) × List ℕ × List VRec

private def separate (a b : VRec) : Bool :=
  !decide (a.2.1 = b.2.1) || !decide (a.2.2.1 = b.2.2.1) || decide (a.1 = b.1)

private def links (v w : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 = v) && decide (e.2 = w)) || (decide (e.1 = w) && decide (e.2 = v))

private def row (B : ℕ) (E : List (ℕ × ℕ)) (L : List ℕ) (R : List VRec) (a : VRec) : Bool :=
  L.any (fun r => decide (a.2.1 = r)) && decide (a.2.2.1 < B) && R.all (separate a) &&
    (decide (a.1 = a.2.1) || R.any fun b => decide (a.2.1 = b.2.1) &&
      decide (b.2.2.2 < a.2.2.2) && E.any (links a.1 b.1))

private def check (B : ℕ) (i : FixedBoundInstance) (c : ForestCert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 &&
    decide (i.2.2.1.length = i.1) && i.2.2.1.all (fun t => decide (t = 1)) &&
    decide (0 < i.2.2.2) && !decide (i.1 < i.2.2.2) && !decide (i.2.2.2 < c.2.1.length) &&
    decide (c.2.2.length = i.1) && ascending Prod.fst c.2.2 (i.1, 0, 0, 0) &&
    c.2.2.all (row B i.2.1 c.2.1 c.2.2)

private theorem weight_eq_card {n k : ℕ} {W : List ℕ} (hl : W.length = n)
    (hw : ∀ t ∈ W, t = 1) (c : Fin n → Fin k) (j : Fin k) :
    (∑ v with c v = j, W.getD v 0) = Fintype.card {v // c v = j} := by
  have h : ∀ v : Fin n, W.getD v 0 = 1 := by
    intro v
    rw [List.getD_eq_getElem _ _ (hl.symm ▸ v.isLt)]
    exact hw _ (List.getElem_mem _)
  simp only [h, Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_subtype]

private theorem sound {B : ℕ} (hB : 3 ≤ B) {i : FixedBoundInstance} {w : ForestCert}
    (h : check B i w = true) :
    WellFormed B i ∧ BoundedComponentSpanningForestFeasible (withBound i B) := by
  classical
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨C, L, R⟩ := w
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hW⟩, hu⟩, hK⟩, hKn⟩, hL⟩, hR⟩, ha⟩, hr⟩ := h
  have hE := (GraphColoring.Verification.sound hg).1
  refine ⟨⟨⟨hE, hW, hK, hKn, show 0 < B by omega⟩, hu⟩, ?_⟩
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
  have cover : ∀ v : Fin n, ∃ a ∈ R, a.1 = v.val := by
    intro v
    apply (List.mem_map (f := Prod.fst) (l := R)).mp
    exact mem_of_pairwise hp (by simpa using hb) (by simp [hR]) v.isLt
  choose a ha hv using cover
  simp only [row, separate, links, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hr
  let root (v : Fin n) := (a v).2.1
  let S := Finset.univ.image root
  have hS : S.card ≤ K := by
    have hs : S ⊆ L.toFinset := by
      intro r h
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨t, ht, he⟩ := (hr _ (ha v)).1.1.1
      simpa only [List.mem_toFinset, root, he] using ht
    exact (Finset.card_le_card hs).trans (L.toFinset_card_le.trans hL)
  let e := Fintype.equivFin ↥S
  let c (v : Fin n) := e ⟨root v, Finset.mem_image_of_mem root (Finset.mem_univ v)⟩
  have ce : ∀ v j, c v = j ↔ root v = (e.symm j).val := by
    intro v j
    unfold c
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  have cs : Function.Surjective c := by
    intro j
    obtain ⟨v, -, he⟩ := Finset.mem_image.mp (e.symm j).property
    exact ⟨v, (ce v j).mpr he⟩
  refine ⟨Fintype.card ↥S, by simpa using hS, c, cs, fun j => ?_⟩
  let V := {v : Fin n // c v = j}
  have eqRoot (v : V) : (a v.val).2.1 = (e.symm j).val := (ce _ _).mp v.property
  constructor
  · let G := (Cslib.Complexity.Karp.edgeGraph n E).induce {v | c v = j}
    have reaches : ∀ d, ∀ v : V, (a v.val).2.2.2 = d →
        ∃ r : V, r.val.val = (e.symm j).val ∧ G.Reachable v r := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hd
        rcases (hr _ (ha v.val)).2 with hrfl | ⟨b, hbr, ⟨he, hlt⟩, p, hpe, hlink⟩
        · exact ⟨v, (hv _).symm.trans (hrfl.trans (eqRoot v)), .refl _⟩
        let u : Fin n := ⟨b.1, hb b hbr⟩
        have au : a u = b := List.inj_on_of_nodup_map (hp.imp ne_of_lt) (ha u) hbr (hv u)
        have huj : c u = j := (ce u j).mpr (by unfold root; rw [au, ← he, eqRoot v])
        let z : V := ⟨u, huj⟩
        obtain ⟨r, hre, hzr⟩ := ih _ (hd ▸ hlt) z (by change (a u).2.2.2 = _; rw [au])
        have hadj : G.Adj v z := by
          change (Cslib.Complexity.Karp.edgeGraph n E).Adj v.val u
          rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
          refine ⟨fun h => ?_, ?_⟩
          · rw [← au, ← h] at hlt
            exact (lt_irrefl _ hlt)
          · obtain ⟨p, q⟩ := p
            simp only [hv] at hlink
            rcases hlink with h | h
            · exact Or.inl (by rwa [← h.1, show u.val = b.1 from rfl, ← h.2])
            · exact Or.inr (by rwa [show u.val = b.1 from rfl, ← h.1, ← h.2])
        exact ⟨r, hre, hadj.reachable.trans hzr⟩
    obtain ⟨v, hvj⟩ := cs j
    have : Nonempty V := ⟨⟨v, hvj⟩⟩
    change G.Connected
    refine ⟨fun x y => ?_⟩
    obtain ⟨r, hrx, hx⟩ := reaches _ x rfl
    obtain ⟨s, hsy, hy⟩ := reaches _ y rfl
    have hrs : r = s := Subtype.ext (Fin.ext (hrx.trans hsy.symm))
    exact hx.trans (hrs.symm ▸ hy.symm)
  · change (∑ v with c v = j, W.getD v 0) ≤ B
    rw [weight_eq_card hW hu]
    let slot : V → Fin B := fun v => ⟨(a v.val).2.2.1, (hr _ (ha v.val)).1.1.2⟩
    have inj : Function.Injective slot := by
      intro v u he
      rcases (hr _ (ha v.val)).1.2 _ (ha u.val) with (hne | hne) | heq
      · exact (hne ((eqRoot v).trans (eqRoot u).symm)).elim
      · exact (hne (congrArg Fin.val he)).elim
      · exact Subtype.ext (Fin.ext ((hv _).symm.trans (heq.trans (hv _))))
    simpa using Fintype.card_le_of_injective slot inj

private theorem complete {B n K : ℕ} {E : List (ℕ × ℕ)} {W : List ℕ} {x : List Bool}
    (hx : bitDecode x = some ((n, E, W, K) : FixedBoundInstance))
    (hw : WellFormed B (n, E, W, K))
    (hf : BoundedComponentSpanningForestFeasible (withBound (n, E, W, K) B)) :
    ∃ w : ForestCert, check B (n, E, W, K) w = true ∧
      (bitEncode w).length ≤ 64 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨⟨hE, hW, hK, hKn, -⟩, hu⟩ := hw
  obtain ⟨k, hk, c, hs, hf⟩ := hf
  dsimp only [withBound] at hE hW hK hKn hu hk c hs hf
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hC, hlC, hbC⟩ := GraphColoring.Verification.complete hE hcol
  let V (j : Fin k) := {v : Fin n // c v = j}
  let G (j : Fin k) := (Cslib.Complexity.Karp.edgeGraph n E).induce {v | c v = j}
  let r (j : Fin k) : V j := ⟨(hs j).choose, (hs j).choose_spec⟩
  let slot (j : Fin k) := Fintype.equivFin (V j)
  have conn (j : Fin k) : (G j).Connected := (hf j).1
  have bound (j : Fin k) : Fintype.card (V j) ≤ B := by
    rw [← weight_eq_card hW hu c j]
    exact (hf j).2
  have small (j : Fin k) : Fintype.card (V j) ≤ n := by
    simpa using Fintype.card_subtype_le (fun v => c v = j)
  let data (j : Fin k) (u : V j) : VRec :=
    (u.val.val, (r j).val.val, (slot j u).val, (G j).dist (r j) u)
  let recOf (v : Fin n) := data (c v) ⟨v, rfl⟩
  have rec_eq (j : Fin k) (u : V j) : recOf u.val = data j u := by
    obtain ⟨v, hv⟩ := u
    subst j
    rfl
  let L := List.ofFn fun j => (r j).val.val
  let R := List.ofFn recOf
  have record (j : Fin k) (u : V j) : data j u ∈ R :=
    List.mem_ofFn.mpr ⟨u.val, rec_eq j u⟩
  have rows (j : Fin k) (u : V j) : row B E L R (data j u) = true := by
    simp only [row, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩,
      (slot j u).isLt.trans_le (bound j)⟩, ?_⟩, ?_⟩
    · intro b hb
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
      simp only [separate, data, recOf, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      by_cases he : (r j).val.val = (r (c v)).val.val
      · have hj : j = c v := (r j).property.symm.trans
          ((congrArg c (Fin.ext he)).trans (r (c v)).property)
        subst j
        by_cases heq : (slot (c v) u).val = (slot (c v) ⟨v, rfl⟩).val
        · exact Or.inr (congrArg (fun z : V (c v) => z.val.val)
            ((slot (c v)).injective (Fin.ext heq)))
        · exact Or.inl (Or.inr heq)
      · exact Or.inl (Or.inl he)
    · by_cases h : u = r j
      · exact Or.inl (by rw [h])
      obtain ⟨z, hadj, hd⟩ := SimpleGraph.exists_parent (conn j) h
      refine Or.inr ⟨_, record j z, ⟨rfl, Nat.lt_of_succ_le hd.le⟩, ?_⟩
      change (Cslib.Complexity.Karp.edgeGraph n E).Adj u.val z.val at hadj
      rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      simp only [links, data, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hadj.2 with he | he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, he, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨(C, L, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hC, hW⟩, hu⟩, hK⟩, hKn⟩, by simpa [L] using hk⟩, by simp [R]⟩,
      ascending_iff.mpr ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · exact List.ne_nil_of_length_pos (by simpa [R] using hK.trans_le hKn)
    · rw [List.map_ofFn, List.pairwise_ofFn]
      exact fun _ _ h => h
    · intro b hb
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
      exact v.isLt
    · intro b hb
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
      exact rows (c v) ⟨v, rfl⟩
  · have hElen := decoded_middle_list_length_le hx
    have hn : n ≤ x.length := by
      have hl := decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
      rw [hW] at hl
      exact hl.trans ((length_afterFrame_le _).trans (length_afterFrame_le _))
    have bC := GraphColoring.Verification.witness_length_le C _ hbC
    rw [hlC] at bC
    have bL : (bitEncode L).length ≤ n * (2 * n + 1) := by
      refine bounded_nat_list_encode_length_le L n (by simpa [L] using hk.trans hKn) ?_
      intro t ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      exact (r j).val.isLt
    have bR : (bitEncode R).length ≤ n * (2 * (7 * n + 3) + 1) := by
      conv_rhs => lhs; rw [← show R.length = n from List.length_ofFn]
      apply length_encode_list_le R
      intro b hb
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
      let u : V (c v) := ⟨v, rfl⟩
      obtain ⟨p, hp, hlen⟩ := (conn (c v)).exists_path_of_dist (r (c v)) u
      exact length_encode_vrec_le _ v.isLt (r (c v)).val.isLt
        ((slot (c v) u).isLt.trans_le (small _))
        (hlen.ge.trans_lt (hp.length_lt.trans_le (small _)))
    change (delimit (bitEncode C) ++ (delimit (bitEncode L) ++ bitEncode R)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith [Nat.mul_self_le_mul_self hn, Nat.mul_self_le_mul_self hElen]

/-! ### Checking the original bit strings, including noncanonical payloads -/

private def readRecord (a : List Bool) : VRec :=
  (decodeNat (firstFrame a), decodeNat (firstFrame (afterFrame a)),
    decodeNat (firstFrame (afterFrame (afterFrame a))),
    decodeNat (afterFrame (afterFrame (afterFrame a))))

private theorem readRecord_eq {a : List Bool} {u : VRec} (ha : bitDecode a = some u) :
    readRecord a = u := by
  obtain ⟨hv, h₁⟩ := decode_pair_fields ha
  obtain ⟨hr, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hs, hd⟩ := decode_pair_fields h₂
  simp only [readRecord, Option.some.inj hv, Option.some.inj hr, Option.some.inj hs,
    Option.some.inj hd]

private def linksRaw (c p : List Bool) : Bool :=
  links (decodeNat (firstFrame c)) (decodeNat (afterFrame c))
    (decodeNat (firstFrame p), decodeNat (afterFrame p))

-- Context: edge list, then the record seeking a neighbour.
private def closerRaw (c b : List Bool) : Bool :=
  decide ((readRecord (afterFrame c)).2.1 = (readRecord b).2.1) &&
    decide ((readRecord b).2.2.2 < (readRecord (afterFrame c)).2.2.2) &&
    anyF linksRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame b) (firstFrame c)

-- Context: edge list, roots and records.
private def rowRaw (B : ℕ) (c a : List Bool) : Bool :=
  anyF (fun u v => decide (decodeNat u = decodeNat v)) (firstFrame (afterFrame a))
      (firstFrame (afterFrame c)) && decide ((readRecord a).2.2.1 < B) &&
    allF (fun p q => separate (readRecord p) (readRecord q)) a (afterFrame (afterFrame c)) &&
    (decide ((readRecord a).1 = (readRecord a).2.1) ||
      anyF closerRaw (delimit (firstFrame c) ++ a) (afterFrame (afterFrame c)))

private theorem rowRaw_eq {Ew Lw Rw a : List Bool} {E : List (ℕ × ℕ)} {L : List ℕ}
    {R : List VRec} {u : VRec} (B : ℕ) (hE : bitDecode Ew = some E) (hL : bitDecode Lw = some L)
    (hR : bitDecode Rw = some R) (ha : bitDecode a = some u) :
    rowRaw B (delimit Ew ++ (delimit Lw ++ Rw)) a = row B E L R u := by
  have hv := Option.some.inj (decode_pair_fields ha).1
  have hr := Option.some.inj (decode_pair_fields (decode_pair_fields ha).2).1
  simp only [rowRaw, row, firstFrame_delimit, afterFrame_delimit, readRecord_eq ha]
  rw [anyF_decode (Q := fun t => decide (u.2.1 = t)) hL (fun b t hb => by
      simp only [hr, Option.some.inj hb]),
    allF_decode (Q := separate u) hR (fun b t hb => by rw [readRecord_eq ha, readRecord_eq hb])]
  congr 2
  refine anyF_decode hR fun b v hb => ?_
  simp only [closerRaw, firstFrame_delimit, afterFrame_delimit, readRecord_eq ha, readRecord_eq hb]
  congr 1
  refine anyF_decode hE fun p e hp => ?_
  obtain ⟨hx, hy⟩ := decode_pair_fields hp
  simp only [linksRaw, firstFrame_delimit, afterFrame_delimit, hv,
    Option.some.inj (decode_pair_fields hb).1, Option.some.inj hx, Option.some.inj hy]

private def ordered (N R : List Bool) : Bool :=
  all2 keyLtRaw [] R (afterFrame R ++ delimit (sentinel N))

private theorem ordered_eq {R : List VRec} {Rw : List Bool} (N : List Bool)
    (hR : bitDecode Rw = some R) : ordered N Rw = ascending Prod.fst R (decodeNat N, 0, 0, 0) := by
  unfold ordered
  exact all2_decode hR (decode_shift hR (decode_sentinel N))
    (fun _ _ _ _ ha hb => keyLtRaw_eq [] ha hb)

private def fields (B : ℕ) (N E W K C L R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && frameCountEq N W &&
    allF (fun _ t => decide (decodeNat t = 1)) [] W && decide (0 < decodeNat K) &&
    !decide (decodeNat N < decodeNat K) && !frameLt K L && frameCountEq N R && ordered N R &&
    allF (rowRaw B) (delimit E ++ (delimit L ++ R)) R

private def raw (B : ℕ) (x w : List Bool) : Bool :=
  fields B (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
    (afterFrame (afterFrame w))

private theorem raw_eq {x w : List Bool} {i : FixedBoundInstance} {t : ForestCert} (B : ℕ)
    (hx : bitDecode x = some i) (hw : bitDecode w = some t) : raw B x w = check B i t := by
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨C, L, R⟩ := t
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hE, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hW, hK⟩ := decode_pair_fields h₂
  obtain ⟨hC, h₃⟩ := decode_pair_fields hw
  obtain ⟨hL, hR⟩ := decode_pair_fields h₃
  simp only [raw, fields, check, gcCheck_eq hn hE hC,
    frameCountEq_decode hW, frameLt_decode hL, frameCountEq_decode hR, ordered_eq _ hR,
    Option.some.inj hn, Option.some.inj hK]
  rw [allF_decode (Q := fun t => decide (t = 1)) hW (fun _ _ h => by rw [Option.some.inj h]),
    allF_decode hR (fun _ _ h => rowRaw_eq B hE hL hR h)]

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyRow (B : ℕ) :
    IsPolyTime fun s => rowRaw B (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have left := f.comp f
  have right := f.comp t
  have v := t.comp f
  have rest := t.comp t
  have edges : IsPolyTime fun s => linksRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq v left) (polyNatEq rest right))
      (combine Bool.and (polyNatEq v right) (polyNatEq rest left))
  have closer : IsPolyTime fun s => closerRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyNatEq ((right.comp t).comp f) (rest.comp f))
      (polyNatLt ((rest.comp t).comp t) (((right.comp t).comp t).comp t)))
      (polyAnyF edges (polyPack (right.comp f) v) left)
  have slots : IsPolyTime fun s =>
      separate (readRecord (firstFrame s)) (readRecord (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq (right.comp f) (rest.comp f)))
      (polyNotB (polyNatEq ((right.comp t).comp f) ((rest.comp t).comp f)))) (polyNatEq left v)
  have roots := polyAnyF (P := fun p q => decide (decodeNat p = decodeNat q))
    (polyNatEq f t) (rest.comp f) (right.comp f)
  have limit : IsPolyTime fun s => decide ((readRecord (afterFrame s)).2.2.1 < B) := by
    have h := polyNatLt ((rest.comp t).comp f) (polyConst (encodeNat B))
    simp only [decode_encodeNat] at h
    exact h
  have unique := polyAllF (P := fun p q => separate (readRecord p) (readRecord q)) slots
    t (right.comp t)
  have path := combine Bool.or (polyNatEq v (rest.comp f))
    (polyAnyF closer (polyPack left t) (right.comp t))
  exact combine Bool.and (combine Bool.and (combine Bool.and roots limit) unique) path

private theorem polyFields (B : ℕ) {N E W K C L R : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hw : IsPolyTime W) (hk : IsPolyTime K)
    (hc : IsPolyTime C) (hl : IsPolyTime L) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields B (N s) (E s) (W s) (K s) (C s) (L s) (R s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have d := StreamScan.polyDelimit
  have gc : IsPolyTime fun s => gcInst (N s) (E s) :=
    StreamScan.polyAppend (StreamScan.polyAppend (hn.comp d) (he.comp d)) hn
  have graph := (StreamScan.polyPair gc hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have ones := polyAllF (P := fun _ x => decide (decodeNat x = 1))
    (polyNatEq t (polyConst (encodeNat 1))) (polyConst []) hw
  have valid := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and graph (polyFrameCountEq hn hw)) ones)
    (polyNatLt (polyConst []) hk)) (polyNotB (polyNatLt hn hk))
  have counts := combine Bool.and (combine Bool.and valid (polyNotB (polyFrameLt hk hl)))
    (polyFrameCountEq hn hr)
  have sorted : IsPolyTime fun s => ordered (N s) (R s) :=
    polyAll2 (P := keyLtRaw)
      (polyNatLt ((t.comp f).comp f) ((t.comp t).comp f)) (polyConst []) hr
      (StreamScan.polyAppend (hr.comp t) ((polyPack hn (polyConst [false, false])).comp d))
  exact combine Bool.and (combine Bool.and counts sorted)
    (polyAllF (P := rowRaw B) (polyRow B) (polyPack he (polyPack hl hr)) hr)

private def verify (B : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FixedBoundInstance) q.1).isSome &&
    (bitDecode (α := ForestCert) q.2).isSome && raw B q.1 q.2

private theorem polyVerify (B : ℕ) : IsPolyTime (verify B) := by
  have decode : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have t := polyAfterFrame
  have x := f.comp decode
  have w := t.comp decode
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ns := polyDecodable_list polyDecodable_nat
  have ps := polyDecodable_list pair
  have input : PolyDecodable FixedBoundInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod ps (polyDecodable_prod ns polyDecodable_nat))
  have witness : PolyDecodable ForestCert := polyDecodable_prod ps (polyDecodable_prod ns
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat pair))))
  have test := polyFields B (x.comp f) ((x.comp t).comp f) (((x.comp t).comp t).comp f)
    (((x.comp t).comp t).comp t) (w.comp f) ((w.comp t).comp f) ((w.comp t).comp t)
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (witness _ w)) test) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, raw]

/-- **BOUNDED COMPONENT SPANNING FOREST with unit weights belongs to NP for every fixed `B ≥ 3`.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedComponentSpanningForestUnitWeightsFixedB_mem_NP (B : ℕ) (hB : 3 ≤ B) :
    boundedComponentSpanningForestUnitWeightsDec B ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify B, polyVerify B, fun x => ?_⟩
  cases hx : bitDecode (α := FixedBoundInstance) x with
  | none => simp [boundedComponentSpanningForestUnitWeightsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, W, K⟩ := i
    simp only [boundedComponentSpanningForestUnitWeightsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, ht, hl⟩ := complete hx hw hf
      exact ⟨bitEncode t, by simpa using hl, by
        simp [verify, hx, raw_eq B hx (bitDecode_bitEncode t), ht]⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := ForestCert) w with
      | none => simp [verify, hw] at h
      | some t =>
        apply sound (w := t) hB
        simpa [verify, hx, hw, raw_eq B hx hw] using h

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
