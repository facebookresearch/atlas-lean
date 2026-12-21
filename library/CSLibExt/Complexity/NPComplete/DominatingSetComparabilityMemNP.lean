/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetComparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# DOMINATING SET on comparability graphs belongs to NP

Proves `dominatingSetComparability_mem_NP`. Membership is derived here.
-/

-- A certificate consists of a GRAPH COLORING certificate for the edge list with as many colors as
-- vertices, the size `m` of a dominating set, the vertices outside it in increasing order, and a
-- list of ordered pairs, one per edge.

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
  (natMemRaw natMemRaw_eq polyNatMemRaw)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance Graph DominatingSetFeasible)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending ascending_iff)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)

/-! ### The check on decoded data -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- Every listed vertex has an edge to an unlisted vertex.
private def Covered (es : List (ℕ × ℕ)) (ds : List ℕ) : Prop :=
  ∀ v ∈ ds, ∃ e ∈ es, (e.1 = v ∧ e.2 ∉ ds) ∨ (e.2 = v ∧ e.1 ∉ ds)

-- The pairs `os` orient the edges `es` transitively.
private def Oriented (es os : List (ℕ × ℕ)) : Prop :=
  (∀ o ∈ os, adj es o.1 o.2) ∧ (∀ e ∈ es, e ∈ os ∨ (e.2, e.1) ∈ os) ∧
    (∀ o ∈ os, (o.2, o.1) ∉ os) ∧
    ∀ o ∈ os, ∀ o' ∈ os, o.2 = o'.1 → o.1 ≠ o'.2 → (o.1, o'.2) ∈ os

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (m : ℕ) (ds : List ℕ)
    (os : List (ℕ × ℕ)) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ 0 < k ∧ k ≤ n ∧ m ≤ k ∧ m + ds.length = n ∧
    ds.Pairwise (· < ·) ∧ (∀ v ∈ ds, v < n) ∧ Covered es ds ∧ Oriented es os

private theorem adj_symm {es : List (ℕ × ℕ)} {u v : ℕ} (h : adj es u v) : adj es v u :=
  h.symm

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ adj es u v :=
  Iff.rfl

private theorem good_sound {n k m : ℕ} {es cs os : List (ℕ × ℕ)} {ds : List ℕ}
    (h : Good n es k cs m ds os) :
    WellFormed (n, es, k) ∧ DominatingSetFeasible (n, es, k) := by
  classical
  obtain ⟨hok, hk0, hkn, hmk, hsum, hord, hlt, hcov, ho1, ho2, ho3, ho4⟩ := h
  have hwf : DominatingSet.WellFormed (n, es, k) := (GraphColoring.Verification.sound hok).1
  have hne : ∀ u v, adj es u v → u ≠ v := by
    rintro u v (h | h)
    · exact (hwf.2 _ h).2.2.1
    · exact fun e => (hwf.2 _ h).2.2.1 e.symm
  refine ⟨⟨hwf, ?_, hk0, hkn⟩, ?_⟩
  · -- The listed pairs give the strict order.
    let r : Fin n → Fin n → Prop := fun u v => (u.val, v.val) ∈ os
    have hstrict : IsStrictOrder (Fin n) r :=
      { irrefl := fun u h => hne _ _ (ho1 _ h) rfl
        trans := fun a b c hab hbc => by
          by_cases hac : a.val = c.val
          · exact absurd (show ((b.val, a.val) : ℕ × ℕ) ∈ os by rw [hac]; exact hbc)
              (ho3 _ hab)
          · exact ho4 _ hab _ hbc rfl hac }
    refine ⟨r, hstrict, fun u v => ?_⟩
    rw [graph_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · rcases ho2 _ h with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
      · rcases ho2 _ h with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
    · rintro (h | h)
      · exact ⟨fun e => hne _ _ (ho1 _ h) (congrArg Fin.val e), ho1 _ h⟩
      · exact ⟨fun e => hne _ _ (ho1 _ h) (congrArg Fin.val e).symm, adj_symm (ho1 _ h)⟩
  · -- The unlisted vertices form the dominating set.
    let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∉ ds
    have hD : (Finset.univ.filter fun v : Fin n => v.val ∈ ds).card = ds.length := by
      rw [← List.toFinset_card_of_nodup (hord.imp ne_of_lt)]
      refine Finset.card_bij (fun v _ => v.val) (fun v hv => List.mem_toFinset.mpr
        (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h) fun a ha => ?_
      exact ⟨⟨a, hlt a (List.mem_toFinset.mp ha)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp ha⟩, rfl⟩
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v => v.val ∈ ds)
    rw [hD, Finset.card_univ, Fintype.card_fin] at hcard
    refine ⟨S, by change (Finset.univ.filter fun v : Fin n => ¬v.val ∈ ds).card ≤ k; omega,
      fun v => ?_⟩
    by_cases hv : v.val ∈ ds
    · right
      obtain ⟨e, he, h | h⟩ := hcov _ hv
      · obtain ⟨-, h2, -, -⟩ := hwf.2 e he
        have hne' : (⟨e.2, h2⟩ : Fin n) ≠ v := by
          intro e'
          have := congrArg Fin.val e'
          simp only at this
          exact h.2 (this ▸ hv)
        refine ⟨⟨e.2, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩,
          (graph_adj _ _).mpr ⟨hne', Or.inr ?_⟩⟩
        rw [← h.1]
        exact he
      · obtain ⟨h1, -, -, -⟩ := hwf.2 e he
        have hne' : (⟨e.1, h1⟩ : Fin n) ≠ v := by
          intro e'
          have := congrArg Fin.val e'
          simp only at this
          exact h.2 (this ▸ hv)
        refine ⟨⟨e.1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩,
          (graph_adj _ _).mpr ⟨hne', Or.inl ?_⟩⟩
        rw [← h.1]
        exact he
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (hf : DominatingSetFeasible (n, es, k)) :
    ∃ cs m ds os, Good n es k cs m ds os ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ ds.length ≤ 2 * es.length ∧
      os.length = es.length ∧ ∀ o ∈ os, o.1 < n ∧ o.2 < n := by
  classical
  obtain ⟨hwf, ⟨r, hr, hadj⟩, hk0, hkn⟩ := hw
  obtain ⟨S, hS, hdom⟩ := hf
  have hgc : GraphColoring.WellFormed (n, es, n) := hwf
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  -- The order on vertex numbers.
  let rN : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩
  have hirr : ∀ a, ¬rN a a := fun a ⟨ha, _, h⟩ => irrefl _ h
  have htrans : ∀ a b c, rN a b → rN b c → rN a c := fun a b c ⟨ha, hb, h₁⟩ ⟨_, hc, h₂⟩ =>
    ⟨ha, hc, _root_.trans h₁ h₂⟩
  have hasymm : ∀ a b, rN a b → ¬rN b a := fun a b h₁ h₂ => hirr a (htrans _ _ _ h₁ h₂)
  have hiff : ∀ a b, adj es a b ↔ rN a b ∨ rN b a := by
    intro a b
    constructor
    · intro h
      have hab : a < n ∧ b < n ∧ a ≠ b := by
        rcases h with h | h
        · exact ⟨(hwf.2 _ h).1, (hwf.2 _ h).2.1, (hwf.2 _ h).2.2.1⟩
        · exact ⟨(hwf.2 _ h).2.1, (hwf.2 _ h).1, fun e => (hwf.2 _ h).2.2.1 e.symm⟩
      rcases (hadj ⟨a, hab.1⟩ ⟨b, hab.2.1⟩).mp
          ((graph_adj _ _).mpr ⟨fun e => hab.2.2 (congrArg Fin.val e), h⟩) with h' | h'
      · exact Or.inl ⟨hab.1, hab.2.1, h'⟩
      · exact Or.inr ⟨hab.2.1, hab.1, h'⟩
    · rintro (⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
      · exact ((graph_adj (K := k) _ _).mp ((hadj ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inl h))).2
      · exact ((graph_adj (K := k) _ _).mp ((hadj ⟨a, ha⟩ ⟨b, hb⟩).mpr (Or.inr h))).2
  let orient : ℕ × ℕ → ℕ × ℕ := fun e => if rN e.1 e.2 then e else (e.2, e.1)
  let os := es.map orient
  have hos : ∀ o ∈ os, rN o.1 o.2 ∧ adj es o.1 o.2 := by
    intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
    simp only [orient]
    split_ifs with h
    · exact ⟨h, Or.inl he⟩
    · exact ⟨((hiff _ _).mp (Or.inl he)).resolve_left h, Or.inr he⟩
  have hmem : ∀ a b, rN a b → adj es a b → (a, b) ∈ os := by
    intro a b hab h
    rcases h with h | h
    · exact List.mem_map.mpr ⟨_, h, by simp [orient, hab]⟩
    · exact List.mem_map.mpr ⟨_, h, by simp [orient, hasymm _ _ hab]⟩
  -- The vertices outside `S`.
  let ds := ((Finset.univ \ S).image Fin.val).sort (· ≤ ·)
  have hds : ∀ v, v ∈ ds ↔ ∃ u : Fin n, u ∉ S ∧ u.val = v := by
    intro v
    simp [ds]
  have hdsl : ds.length = n - S.card := by
    simp only [ds, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hSn : S.card ≤ n := by simpa using S.card_le_univ
  have hcov : Covered es ds := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := (hds v).mp hv
    rcases hdom u with h | ⟨w, hw, h⟩
    · exact absurd h hu
    obtain ⟨-, h | h⟩ := (graph_adj _ _).mp h
    · refine ⟨_, h, Or.inr ⟨rfl, fun hw' => ?_⟩⟩
      obtain ⟨w', hw'', he⟩ := (hds _).mp hw'
      exact hw'' (Fin.ext he ▸ hw)
    · refine ⟨_, h, Or.inl ⟨rfl, fun hw' => ?_⟩⟩
      obtain ⟨w', hw'', he⟩ := (hds _).mp hw'
      exact hw'' (Fin.ext he ▸ hw)
  refine ⟨cs, S.card, ds, os, ⟨hok, hk0, hkn, hS, by omega, ?_, ?_, hcov, ?_, ?_, ?_, ?_⟩,
    hcsl, hcsb, ?_, by simp [os], ?_⟩
  · exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h =>
      lt_of_le_of_ne h.1 h.2
  · intro v hv
    obtain ⟨u, -, rfl⟩ := (hds v).mp hv
    exact u.isLt
  · exact fun o ho => (hos o ho).2
  · intro e he
    by_cases h : rN e.1 e.2
    · exact Or.inl (hmem _ _ h (Or.inl he))
    · exact Or.inr (hmem _ _ (((hiff _ _).mp (Or.inl he)).resolve_left h) (Or.inr he))
  · intro o ho ho'
    exact hasymm _ _ (hos o ho).1 (hos _ ho').1
  · intro o ho o' ho' h₁ h₂
    have h := htrans _ _ _ (hos o ho).1 (h₁ ▸ (hos o' ho').1)
    exact hmem _ _ h ((hiff _ _).mpr (Or.inl h))
  · have hsub : ds ⊆ ends es := by
      intro v hv
      obtain ⟨e, he, h | h⟩ := hcov v hv
      · exact List.mem_flatMap.mpr ⟨e, he, by simp [← h.1]⟩
      · exact List.mem_flatMap.mpr ⟨e, he, by simp [← h.1]⟩
    rw [← length_ends]
    exact List.Nodup.length_le_of_subset (Finset.sort_nodup _ _) hsub
  · intro o ho
    obtain ⟨ha, hb, -⟩ := (hos o ho).1
    exact ⟨ha, hb⟩

/-! ### The check on raw bit strings

Vertex numbers are compared after decoding, so noncanonical payloads are read correctly. In each
loop the first argument is the context and the second the current frame. -/

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def ltN (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

-- The context is `delimit u ++ v`; the frame `o` is the pair `(u, v)`.
private def pairIs (c o : Bits) : Bool :=
  eqN (firstFrame o) (firstFrame c) && eqN (afterFrame o) (afterFrame c)

private def memPair (u v O : Bits) : Bool := anyF pairIs (delimit u ++ v) O

private def adjR (E u v : Bits) : Bool := memPair u v E || memPair v u E

-- `m` and one unit per listed vertex, all selected, sum to `n`.
private def sumR (N M D : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat N) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++ marks (delimit (encodeNat 1)) D))
    (marks [true] (delimit [] ++ D))

-- The listed vertices increase strictly and stay below `n`.
private def orderedR (N D : Bits) : Bool :=
  !frameLt [] D || all2 MaximumLeafSpanningTree.natLtRaw [] D (afterFrame D ++ delimit N)

-- The context is `delimit v ++ D`.
private def crossR (c e : Bits) : Bool :=
  eqN (firstFrame e) (firstFrame c) && !natMemRaw (afterFrame c) (afterFrame e) ||
    eqN (afterFrame e) (firstFrame c) && !natMemRaw (afterFrame c) (firstFrame e)

-- The context is `delimit E ++ D`.
private def coverR (c v : Bits) : Bool := anyF crossR (delimit v ++ afterFrame c) (firstFrame c)

private def o1R (E o : Bits) : Bool := adjR E (firstFrame o) (afterFrame o)

private def o2R (O e : Bits) : Bool :=
  memPair (firstFrame e) (afterFrame e) O || memPair (afterFrame e) (firstFrame e) O

private def o3R (O o : Bits) : Bool := !memPair (afterFrame o) (firstFrame o) O

-- The context is `delimit o ++ O`.
private def o4R₂ (c o' : Bits) : Bool :=
  !eqN (afterFrame (firstFrame c)) (firstFrame o') ||
    eqN (firstFrame (firstFrame c)) (afterFrame o') ||
    memPair (firstFrame (firstFrame c)) (afterFrame o') (afterFrame c)

private def o4R₁ (O o : Bits) : Bool := allF o4R₂ (delimit o ++ O) O

private def check (N E K C M D O : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List ℕ) D).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) O).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    ltN [] K && !ltN N K && !ltN K M && sumR N M D && orderedR N D &&
    allF coverR (delimit E ++ D) D && allF o1R E O && allF o2R O E && allF o3R O O &&
    allF o4R₁ O O

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DominatingSetInstance) q.1).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (firstFrame (afterFrame (afterFrame q.2)))
      (afterFrame (afterFrame (afterFrame q.2)))

/-! ### The raw check reads the decoded data -/

private theorem nat_of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem pair_fields {e : Bits} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    decodeNat (firstFrame e) = p.1 ∧ decodeNat (afterFrame e) = p.2 :=
  ⟨nat_of_decode (decode_pair_fields h).1, nat_of_decode (decode_pair_fields h).2⟩

private theorem memPair_eq {O : Bits} {os : List (ℕ × ℕ)} (hO : bitDecode O = some os)
    (u v : Bits) : memPair u v O = decide ((decodeNat u, decodeNat v) ∈ os) := by
  rw [memPair, anyF_decode (Q := fun p => decide (p = (decodeNat u, decodeNat v))) hO
    fun o p ho => by
      rw [Bool.eq_iff_iff]
      simp [pairIs, eqN, (pair_fields ho).1, (pair_fields ho).2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem adjR_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) (u v : Bits) :
    adjR E u v = decide (adj es (decodeNat u) (decodeNat v)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [adjR, memPair_eq hE, adj]

private theorem pick_all : ∀ as : List ℕ,
    Cslib.Complexity.Karp.SSVerify.pick as (List.replicate as.length true) = as
  | [] => rfl
  | a :: as => by
    simp [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ, pick_all as]

private theorem sumR_eq {D : Bits} {ds : List ℕ} (hD : bitDecode D = some ds) (N M : Bits) :
    sumR N M D = decide (decodeNat M + ds.length = decodeNat N) := by
  rw [decode_list_nat] at hD
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hD
  have hD' := blocks_decode_sound hb
  have hx : delimit (Cslib.Complexity.FramedCNF.normalizeNat N) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++ marks (delimit (encodeNat 1)) D) =
      Cslib.Complexity.Karp.encodeSS (decodeNat M :: List.replicate bs.length 1) (decodeNat N) := by
    rw [hD', marks_frames, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Cslib.Complexity.Karp.encodeSS,
      List.flatMap_cons, List.flatMap_def, List.map_replicate]
  have hw : marks [true] (delimit [] ++ D) =
      List.replicate (decodeNat M :: List.replicate bs.length 1).length true := by
    rw [hD', show delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten
      from rfl, marks_frames, List.flatten_replicate_singleton]
    simp
  rw [sumR, hx, hw, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, pick_all]
  simp [List.sum_replicate]

private theorem orderedR_eq {D : Bits} {ds : List ℕ} (hD : bitDecode D = some ds) (N : Bits) :
    orderedR N D = true ↔ ds.Pairwise (· < ·) ∧ ∀ v ∈ ds, v < decodeNat N := by
  rw [orderedR, frameLt_decode hD, all2_decode hD (MaximumLeafSpanningTree.decode_shift hD
    (decode_nat N)) fun _ _ _ _ ha hb => MaximumLeafSpanningTree.natLtRaw_eq [] ha hb]
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  have hasc : (decide (ds.length = (ds.tail ++ [decodeNat N]).length) &&
      (ds.zip (ds.tail ++ [decodeNat N])).all fun p => decide (p.1 < p.2)) =
      ascending id ds (decodeNat N) := rfl
  rw [hasc]
  simp only [h0, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Nat.le_zero, List.length_eq_zero_iff, ascending_iff]
  constructor
  · rintro (rfl | ⟨-, hp, hb⟩)
    · simp
    · exact ⟨by simpa using hp, by simpa using hb⟩
  · rintro ⟨hp, hb⟩
    by_cases hds : ds = []
    · exact Or.inl hds
    · exact Or.inr ⟨hds, by simpa using hp, by simpa using hb⟩

private theorem coverR_iff {E D : Bits} {es : List (ℕ × ℕ)} {ds : List ℕ}
    (hE : bitDecode E = some es) (hD : bitDecode D = some ds) :
    allF coverR (delimit E ++ D) D = true ↔ Covered es ds := by
  have hc : ∀ v : Bits, ∀ x, bitDecode v = some x →
      coverR (delimit E ++ D) v = es.any fun e =>
        (decide (e.1 = x) && !decide (e.2 ∈ ds)) || (decide (e.2 = x) && !decide (e.1 ∈ ds)) := by
    intro v x hv
    rw [coverR, firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hE fun e p he => ?_
    simp [crossR, eqN, natMemRaw_eq hD, (pair_fields he).1, (pair_fields he).2, nat_of_decode hv]
  rw [allF_decode hD hc]
  simp [Covered]

open Classical in
private theorem oriented_iff {E O : Bits} {es os : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (hO : bitDecode O = some os) :
    (allF o1R E O && allF o2R O E && allF o3R O O && allF o4R₁ O O) = true ↔ Oriented es os := by
  have h1 : allF o1R E O = true ↔ ∀ o ∈ os, adj es o.1 o.2 := by
    rw [allF_decode (Q := fun o => decide (adj es o.1 o.2)) hO fun o p ho => by
      rw [o1R, adjR_eq hE, (pair_fields ho).1, (pair_fields ho).2]]
    simp
  have h2 : allF o2R O E = true ↔ ∀ e ∈ es, e ∈ os ∨ (e.2, e.1) ∈ os := by
    rw [allF_decode (Q := fun e => decide (e ∈ os ∨ (e.2, e.1) ∈ os)) hE fun e p he => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp [o2R, memPair_eq hO, (pair_fields he).1, (pair_fields he).2]]
    simp
  have h3 : allF o3R O O = true ↔ ∀ o ∈ os, (o.2, o.1) ∉ os := by
    rw [allF_decode (Q := fun o => decide ((o.2, o.1) ∉ os)) hO fun o p ho => by
      simp [o3R, memPair_eq hO, (pair_fields ho).1, (pair_fields ho).2]]
    simp
  have h4 : allF o4R₁ O O = true ↔
      ∀ o ∈ os, ∀ o' ∈ os, o.2 = o'.1 → o.1 ≠ o'.2 → (o.1, o'.2) ∈ os := by
    rw [allF_decode (Q := fun o => decide (∀ o' ∈ os, o.2 = o'.1 → o.1 ≠ o'.2 →
        (o.1, o'.2) ∈ os)) hO fun o p ho => by
      rw [o4R₁, allF_decode (Q := fun o' => decide (p.2 = o'.1 → p.1 ≠ o'.2 →
          (p.1, o'.2) ∈ os)) hO fun o' p' ho' => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [o4R₂, firstFrame_delimit, afterFrame_delimit, eqN, memPair_eq hO,
          (pair_fields ho).1, (pair_fields ho).2, (pair_fields ho').1, (pair_fields ho').2,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        tauto]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
      exact forall₂_congr fun _ _ => decide_eq_true_iff]
    simp
  simp only [Bool.and_eq_true, h1, h2, h3, h4, Oriented, and_assoc]

private theorem check_iff {N E K C M D O : Bits} {es cs os : List (ℕ × ℕ)} {ds : List ℕ}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hD : bitDecode D = some ds)
    (hO : bitDecode O = some os) :
    check N E K C M D O = true ↔
      Good (decodeNat N) es (decodeNat K) cs (decodeNat M) ds os := by
  have hg : GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C =
      GraphColoring.Verification.ok (decodeNat N) (decodeNat N) es cs :=
    MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have hor : (allF o1R E O = true ∧ allF o2R O E = true ∧ allF o3R O O = true ∧
      allF o4R₁ O O = true) ↔ Oriented es os := by
    simpa only [Bool.and_eq_true, and_assoc] using oriented_iff hE hO
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  unfold check Good
  rw [hC, hD, hO, hg, sumR_eq hD]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, ltN, h0,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, orderedR_eq hD,
    coverR_iff hE hD, and_assoc, hor]

/-! ### The verifier is polynomial-time -/

section Poly

variable {X Y Z : Bits → Bits}

private theorem polyMemPair (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => memPair (X s) (Y s) (Z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s => pairIs (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a))
  exact polyAnyF hp (polyAppend (hX.comp polyDelimit) hY) hZ

private theorem polyCheck {N E K C M D O : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hK : IsPolyTime K) (hC : IsPolyTime C) (hM : IsPolyTime M) (hD : IsPolyTime D)
    (hO : IsPolyTime O) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (M s) (D s) (O s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod hn hn)
  have hd := combine Bool.and (combine Bool.and (pairs _ hC) (polyDecodable_list hn _ hD))
    (pairs _ hO)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hmarks (b : Bits) : IsPolyTime (marks b) := polyBlocks _ _ _
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hsum : IsPolyTime fun s => sumR (N s) (M s) (D s) :=
    (polyPair (polyAppend ((hN.comp norm).comp polyDelimit) (polyAppend
      ((hM.comp norm).comp polyDelimit) (hD.comp (hmarks (delimit (encodeNat 1))))))
      ((polyAppend (polyConst (delimit [])) hD).comp (hmarks [true]))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hnat : IsPolyTime fun s => MaximumLeafSpanningTree.natLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (a.comp f) (a.comp a)
  have hord : IsPolyTime fun s => orderedR (N s) (D s) :=
    combine Bool.or (polyNotB (polyFrameLt (polyConst []) hD))
      (polyAll2 hnat (polyConst []) hD (polyAppend (hD.comp a) (hN.comp polyDelimit)))
  have hcross : IsPolyTime fun s => crossR (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp f))
        (polyNotB (polyNatMemRaw (f.comp a) (a.comp a))))
      (combine Bool.and (polyNatEq (a.comp a) (f.comp f))
        (polyNotB (polyNatMemRaw (f.comp a) (a.comp f))))
  have hcov : IsPolyTime fun s => coverR (firstFrame s) (afterFrame s) :=
    polyAnyF hcross (polyAppend (a.comp polyDelimit) (f.comp a)) (f.comp f)
  have h1 : IsPolyTime fun s => o1R (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyMemPair (a.comp f) (a.comp a) f) (polyMemPair (a.comp a) (a.comp f) f)
  have h2 : IsPolyTime fun s => o2R (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyMemPair (a.comp f) (a.comp a) f) (polyMemPair (a.comp a) (a.comp f) f)
  have h3 : IsPolyTime fun s => o3R (firstFrame s) (afterFrame s) :=
    polyNotB (polyMemPair (a.comp a) (a.comp f) f)
  have h42 : IsPolyTime fun s => o4R₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq ((f.comp f).comp a) (a.comp f)))
      (polyNatEq ((f.comp f).comp f) (a.comp a)))
      (polyMemPair ((f.comp f).comp f) (a.comp a) (f.comp a))
  have h41 : IsPolyTime fun s => o4R₁ (firstFrame s) (afterFrame s) :=
    polyAllF h42 (polyAppend (a.comp polyDelimit) f) f
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hd hgc) (polyNatLt (polyConst []) hK))
    (polyNotB (polyNatLt hN hK))) (polyNotB (polyNatLt hK hM))) hsum) hord)
    (polyAllF hcov (polyAppend (hE.comp polyDelimit) hD) hD))
    (polyAllF h1 hE hO)) (polyAllF h2 hO hE)) (polyAllF h3 hO hO)) (polyAllF h41 hO hO)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable DominatingSetInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have h := combine Bool.and (hd _ x) (polyCheck (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) ((w.comp a).comp f) (((w.comp a).comp a).comp f)
    (((w.comp a).comp a).comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

end Poly

/-! ### The certificate bound and membership -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 60 * (Polynomial.X + 1) ^ 2

private theorem cert_size {L n m : ℕ} {es cs os : List (ℕ × ℕ)} {ds : List ℕ}
    (hL : es.length ≤ L) (hn : n.size ≤ L + 1) (hm : m ≤ n) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hdl : ds.length ≤ 2 * es.length)
    (hdb : ∀ v ∈ ds, v < n) (hol : os.length = es.length) (hob : ∀ o ∈ os, o.1 < n ∧ o.2 < n) :
    (delimit (bitEncode cs) ++ (delimit (bitEncode m) ++ (delimit (bitEncode ds) ++
      bitEncode os))).length ≤ bound.eval L := by
  have hs : ∀ v, v ≤ n → (bitEncode v).length ≤ L + 1 := fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv).trans hn
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hD := MaximumLeafSpanningTree.length_encode_list_le ds (B := L + 1) fun v hv =>
    hs v (hdb v hv).le
  have hO := MaximumLeafSpanningTree.length_encode_list_le os (B := 3 * L + 4) fun o ho => by
    change (delimit (bitEncode o.1) ++ bitEncode o.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hs _ (hob o ho).1.le
    have := hs _ (hob o ho).2.le
    omega
  have hM := hs m hm
  rw [hcsl] at hC
  rw [hol] at hO
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ L * (12 * L + 3) := by nlinarith
  have h2 : ds.length * (2 * (L + 1) + 1) ≤ 2 * L * (2 * (L + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : es.length * (2 * (3 * L + 4) + 1) ≤ L * (2 * (3 * L + 4) + 1) :=
    Nat.mul_le_mul_right _ hL
  nlinarith

private theorem check_decodes {N E K C M D O : Bits} (h : check N E K C M D O = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List ℕ) D).isSome ∧
      (bitDecode (α := List (ℕ × ℕ)) O).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **DOMINATING SET on comparability graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetComparability_mem_NP :
    dominatingSetComparabilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [dominatingSetComparabilityDec, verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨N, t, rfl, hN, ht⟩ := decoded_pair_parts hx
    obtain ⟨E, K, rfl, hE, hK⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := nat_of_decode hN
    obtain rfl : decodeNat K = k := nat_of_decode hK
    simp only [dominatingSetComparabilityDec, verify, hx, decide_eq_true_eq, Option.isSome_some,
      Bool.true_and, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, m, ds, os, hgood, hcsl, hcsb, hdl, hol, hob⟩ := good_complete hw hf
      refine ⟨delimit (bitEncode cs) ++ (delimit (bitEncode m) ++ (delimit (bitEncode ds) ++
        bitEncode os)), cert_size ?_ ?_ (by have := hgood.2.2.2.2.1; omega) hcsl hcsb hdl
        hgood.2.2.2.2.2.2.1 hol hob, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · have hsz := MinimumEquivalentDigraph.size_decodeNat_le N
        simp only [List.length_append, length_delimit]
        omega
      · have hm : decodeNat (bitEncode m) = m := Computability.decode_encodeNat m
        have hc := (check_iff (N := N) (K := K) (M := bitEncode m) hE (bitDecode_bitEncode cs)
          (bitDecode_bitEncode ds) (bitDecode_bitEncode os)).mpr (by rwa [hm])
        simpa only [firstFrame_delimit, afterFrame_delimit] using hc
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hD, hO⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨ds, hD⟩ := Option.isSome_iff_exists.mp hD
      obtain ⟨os, hO⟩ := Option.isSome_iff_exists.mp hO
      exact good_sound ((check_iff hE hC hD hO).mp hc)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability
