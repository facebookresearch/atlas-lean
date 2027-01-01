/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeMemNP
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# UPGRADING SPANNING TREE belongs to NP

The certificate gives the ordered endpoint pairs of the graph, the endpoint pairs of a tree,
the upgraded vertices and two itemised bills. The first bill charges each listed vertex its
upgrade cost. The second charges each input edge its upgraded weight if selected and zero
otherwise. The verifier compares each claimed total with the sum of all its entries.

Two MAXIMUM LEAF SPANNING TREE instances with leaf bound zero check the graph and tree lists.
The tree list must have exactly `n - 1` entries. Selecting those pairs in input order recovers
a weighted sublist, even if the certificate lists the pairs in another order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open DecodedInputTests
open MinimumCycleBasisSpanningTree (Verifier bounded_verifier)

private abbrev Edge := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev Bill := ℕ × List ℕ
private abbrev Cert := Pairs × Pairs × List ℕ × Bill × Bill
private abbrev Witness := Bits × Bits × Cert

private def ends (e : Edge) : ℕ × ℕ := (e.1, e.2.1)

private def charge (T : Pairs) (W : List ℕ) (e : Edge) : ℕ :=
  if ends e ∈ T then upgradedWeight W.toFinset e else 0

private def bill (xs : List ℕ) : Bill := (xs.sum, xs)

private def goodGraph (n : ℕ) (E : Pairs) : Prop :=
  MaximumLeafSpanningTree.WellFormed (n, E, 0) ∧
    MaximumLeafSpanningTree.MaximumLeafSpanningTreeFeasible (n, E, 0)

private def Local (n : ℕ) (L : List Edge) (C : List ℕ) (D K : ℕ)
    (E T : Pairs) (W : List ℕ) (A B : Bill) : Prop :=
  L.map ends = E ∧ T ⊆ E ∧ T.length + 1 = n ∧
    (∀ e ∈ L, e.2.2.2.2 ≤ e.2.2.2.1 ∧ e.2.2.2.1 ≤ e.2.2.1) ∧
    C.length = n ∧ 0 < K ∧ (∀ v ∈ W, v < n) ∧
    A = bill (W.map fun v => C.getD v 0) ∧ A.1 ≤ K ∧
    B = bill (L.map (charge T W)) ∧ B.1 ≤ D

private def Valid (n : ℕ) (L : List Edge) (C : List ℕ) (D K : ℕ)
    (E T : Pairs) (W : List ℕ) (A B : Bill) : Prop :=
  goodGraph n E ∧ goodGraph n T ∧ Local n L C D K E T W A B

/-! ### Recovering the weighted tree -/

-- An unordered edge determines its unique representative in a well-formed list.
private theorem edgeCount {n : ℕ} {E : Pairs}
    (h : MaximumLeafSpanningTree.WellFormed (n, E, 0)) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  let f : ↥E.toFinset → ↥(edgeGraph n E).edgeSet := fun p => by
    obtain ⟨ha, hb, hne, -⟩ := h.2.2 p.val (List.mem_toFinset.mp p.property)
    refine ⟨s(⟨p.val.1, ha⟩, ⟨p.val.2, hb⟩), ?_⟩
    rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun he => hne (congrArg Fin.val he), Or.inl (List.mem_toFinset.mp p.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ he
    have he' := congrArg Subtype.val he
    simp only [f, Sym2.eq_iff, Fin.mk.injEq] at he'
    rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h.2.2 _ (List.mem_toFinset.mp hab)).2.2.2 (List.mem_toFinset.mp hcd) |>.elim
  have hs : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
      rcases he.2 with hab | hba
      · exact ⟨⟨_, List.mem_toFinset.mpr hab⟩, Subtype.ext rfl⟩
      · exact ⟨⟨_, List.mem_toFinset.mpr hba⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup h.2.1]

private theorem tree_iff {n : ℕ} {T : Pairs}
    (h : MaximumLeafSpanningTree.WellFormed (n, T, 0)) :
    (edgeGraph n T).IsTree ↔ (edgeGraph n T).Connected ∧ T.length + 1 = n := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edgeCount h, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem good_of_tree {n : ℕ} {E T : Pairs}
    (hw : MaximumLeafSpanningTree.WellFormed (n, E, 0)) (hs : T.Sublist E)
    (ht : (edgeGraph n T).IsTree) : goodGraph n E ∧ goodGraph n T ∧ T.length + 1 = n := by
  have hw' : MaximumLeafSpanningTree.WellFormed (n, T, 0) := by
    refine ⟨hw.1, hs.nodup hw.2.1, fun e he => ?_⟩
    obtain ⟨ha, hb, hn, hr⟩ := hw.2.2 e (hs.subset he)
    exact ⟨ha, hb, hn, fun h => hr (hs.subset h)⟩
  obtain ⟨hc, hl⟩ := (tree_iff hw').mp ht
  have aux : ∀ F : Pairs, T.Sublist F → MaximumLeafSpanningTree.WellFormed (n, F, 0) →
      goodGraph n F := fun _ hsub hf =>
    ⟨hf, T, hsub, hw'.2.1, show T.length = n - 1 by omega, hc, ∅, le_rfl, by simp⟩
  exact ⟨aux E hs hw, aux T (List.Sublist.refl T) hw', hl⟩

private theorem connected_of_good {n : ℕ} {E : Pairs} (hg : goodGraph n E) :
    (edgeGraph n E).Connected := by
  obtain ⟨T, hs, -, -, hc, -⟩ := hg.2
  refine hc.mono ?_
  intro u v h
  simp only [edgeGraph, SimpleGraph.fromRel_adj] at h ⊢
  exact ⟨h.1, h.2.imp (fun h => hs.subset h) (fun h => hs.subset h)⟩

private def selected (L : List Edge) (T : Pairs) := L.filter fun e => decide (ends e ∈ T)

private theorem selected_perm {L : List Edge} {T : Pairs} (hd : (L.map ends).Nodup)
    (ht : T.Nodup) (hs : T ⊆ L.map ends) : ((selected L T).map ends).Perm T := by
  refine (List.perm_ext_iff_of_nodup ((List.filter_sublist.map ends).nodup hd) ht).mpr ?_
  intro p
  change p ∈ (L.filter ((fun a => decide (a ∈ T)) ∘ ends)).map ends ↔ _
  rw [← List.filter_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hp => ⟨hs hp, hp⟩⟩

private theorem charge_sum (L : List Edge) (T : Pairs) (W : List ℕ) :
    (L.map (charge T W)).sum = ((selected L T).map (upgradedWeight W.toFinset)).sum := by
  unfold charge selected
  rw [List.sum_map_ite]
  simp

private theorem sound {n D K : ℕ} {L : List Edge} {C W : List ℕ} {E T : Pairs} {A B : Bill}
    (h : Valid n L C D K E T W A B) : WellFormed (n, L, C, D, K) ∧
      UpgradingSpanningTreeFeasible (n, L, C, D, K) := by
  obtain ⟨hg, ht, rfl, hs, hl, ho, hc, hk, hw, rfl, ha, rfl, hb⟩ := h
  have hp := selected_perm hg.1.2.1 ht.1.2.1 hs
  refine ⟨⟨⟨hg.1.2.1, fun e he => hg.1.2.2 _ (List.mem_map_of_mem he)⟩,
    connected_of_good hg, ho, hc, hk⟩, W.toFinset, ?_, ?_, selected L T,
    List.filter_sublist, ?_, ?_⟩
  · exact fun v hv => Finset.mem_range.mpr (hw v (List.mem_toFinset.mp hv))
  · change ∑ v ∈ W.toFinset, C.getD v 0 ≤ K
    rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup W)]
    exact (((List.dedup_sublist W).map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans ha
  · have he : edgesGraph n (selected L T) = edgeGraph n T := by
      ext u v
      change (edgeGraph n ((selected L T).map ends)).Adj u v ↔ _
      simp only [edgeGraph, SimpleGraph.fromRel_adj, hp.mem_iff]
    rw [he]
    exact (tree_iff ht.1).mpr ⟨connected_of_good ht, hl⟩
  · rw [← charge_sum]
    exact hb

private theorem complete {n D K : ℕ} {L : List Edge} {C : List ℕ}
    (h : WellFormed (n, L, C, D, K)) (hf : UpgradingSpanningTreeFeasible (n, L, C, D, K)) :
    ∃ E T W A B, Valid n L C D K E T W A B ∧ W.Nodup := by
  obtain ⟨⟨hd, he⟩, hc, ho, hlen, hk⟩ := h
  obtain ⟨W, hw, ha, U, hs, ht, hb⟩ := hf
  have hg : MaximumLeafSpanningTree.WellFormed (n, L.map ends, 0) := by
    obtain ⟨v⟩ := hc.nonempty
    refine ⟨Nat.zero_lt_of_lt v.isLt, hd, fun p hp => ?_⟩
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hp
    exact he e hm
  obtain ⟨hE, hT, hl⟩ := good_of_tree hg (hs.map ends) ht
  refine ⟨L.map ends, U.map ends, W.toList, _, _, ⟨hE, hT, rfl, (hs.map ends).subset,
    hl, ho, hlen, hk, fun v hv => Finset.mem_range.mp (hw (Finset.mem_toList.mp hv)),
    rfl, ?_, rfl, ?_⟩, W.nodup_toList⟩
  · change (W.toList.map fun v => C.getD v 0).sum ≤ K
    rw [← List.sum_toFinset _ W.nodup_toList, Finset.toList_toFinset]
    exact ha
  · have hp := selected_perm hg.2.1 hT.1.2.1 (hs.map ends).subset
    have hsub : U.Sublist (selected L (U.map ends)) := by
      have hu : selected U (U.map ends) = U :=
        List.filter_eq_self.mpr fun e he => decide_eq_true (List.mem_map_of_mem he)
      simpa only [hu] using (show (selected U (U.map ends)).Sublist (selected L (U.map ends))
        from hs.filter _)
    have hu := hsub.eq_of_length (by simpa using hp.length_eq.symm)
    change (L.map (charge (U.map ends) W.toList)).sum ≤ D
    rw [charge_sum, ← hu, Finset.toList_toFinset]
    exact hb

/-! ### Checking a binary total and its itemisation -/

-- Executable forms of the bill and row checks on encoded examples.
private def total (r : Bits) : Bool :=
  match bitDecode (α := Bill) r with
  | some (t, xs) => decide (xs.sum = t)
  | none => false

private theorem total_encode (t : ℕ) (xs : List ℕ) :
    total (bitEncode (t, xs)) = true ↔ xs.sum = t := by
  simp [total]

private def weightRow (tw e y : Bits) : Bool :=
  match bitDecode (α := Pairs × List ℕ) tw, bitDecode (α := Edge) e, bitDecode (α := ℕ) y with
  | some (T, W), some a, some b => decide (charge T W a = b)
  | _, _, _ => false

private theorem testCharge {α : Type} [BitstringEncoding α] {T : α → Pairs} {W : α → List ℕ}
    {e : α → Edge} {b : α → ℕ} (ht : Reads T) (hw : Reads W) (he : Reads e) (hb : Reads b) :
    Checks fun x => charge (T x) (W x) (e x) = b x := by
  have selected := Checks.edge ht he.fst he.snd.fst
  have u := Checks.mem he.fst hw
  have v := Checks.mem he.snd.fst hw
  have d := he.snd.snd
  simp only [charge, ends, upgradedWeight, List.mem_toFinset, ite_eq_iff]
  have one := ((u.or v).and (Checks.eq d.snd.fst hb)).or
    ((u.or v).not.and (Checks.eq d.fst hb))
  have both := ((u.and v).and (Checks.eq d.snd.snd hb)).or ((u.and v).not.and one)
  exact (selected.and both).or (selected.not.and (Checks.eq (Reads.const 0) hb))

private theorem testLocal {α : Type} [BitstringEncoding α] {i : α → UpgradingSpanningTreeInstance}
    {z : α → Cert} (hi : Reads i) (hz : Reads z) : Checks fun x =>
      Local (i x).1 (i x).2.1 (i x).2.2.1 (i x).2.2.2.1 (i x).2.2.2.2
        (z x).1 (z x).2.1 (z x).2.2.1 (z x).2.2.2.1 (z x).2.2.2.2 := by
  have itemised (A : Bill) (xs : List ℕ) : A = bill xs ↔ A.2.sum = A.1 ∧ xs = A.2 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨ha, rfl⟩; exact Prod.ext ha.symm rfl
  have l := hi.snd.fst
  have c := hi.snd.snd.fst
  have k := hi.snd.snd.snd.snd
  have t := hz.snd.fst
  have w := hz.snd.snd.fst
  have a := hz.snd.snd.snd.fst
  have b := hz.snd.snd.snd.snd
  simp only [Local, itemised, ← List.forall₂_eq_eq_eq (α := ℕ × ℕ),
    ← List.forall₂_eq_eq_eq (α := ℕ), List.forall₂_map_left_iff, List.subset_def]
  apply Checks.and
  · apply BusRouting.Reads.zip l hz.fst
    simp only [ends, Prod.ext_iff]
    exact (Checks.eq Reads.self.snd.fst.fst Reads.self.snd.snd.fst).and
      (Checks.eq Reads.self.snd.fst.snd.fst Reads.self.snd.snd.snd)
  apply Checks.and
  · apply Checks.all t
    exact Checks.edge hz.fst.lift Reads.self.snd.fst Reads.self.snd.snd
  have count := Decoded.Readable.len t
  apply Checks.and (Checks.eq (count.add (Reads.const 1)) hi.fst)
  apply Checks.and
  · apply Checks.all l
    have d := (Reads.self (α := α × Edge)).snd.snd.snd
    exact (Decoded.Test.le d.snd.snd d.snd.fst).and (Decoded.Test.le d.snd.fst d.fst)
  apply Checks.and (Checks.lengthEq c hi.fst)
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Checks.all w (Checks.lt Reads.self.snd hi.fst.lift))
  apply Checks.and
  · apply Checks.and (Checks.eq (Decoded.Readable.sum a.snd) a.fst)
    apply BusRouting.Reads.zip w a.snd
    exact Checks.eq (Decoded.Readable.get c.lift Reads.self.snd.fst 0) Reads.self.snd.snd
  apply Checks.and (Decoded.Test.le a.fst k)
  refine Checks.and ?_ (Decoded.Test.le b.fst hi.snd.snd.snd.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.sum b.snd) b.fst)
  apply BusRouting.Reads.zip l b.snd
  exact testCharge t.lift w.lift Reads.self.snd.fst Reads.self.snd.snd

/-! ### Verifying the two graphs -/

private def check (R : Verifier) (i : UpgradingSpanningTreeInstance) (w : Witness) : Prop :=
  let z := w.2.2
  R (bitEncode (i.1, z.1, (0 : ℕ)), w.1) = true ∧
    R (bitEncode (i.1, z.2.1, (0 : ℕ)), w.2.1) = true ∧
    Local i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

private theorem checkPoly {R : Verifier} (hr : IsPolyTime R) :
    Checks fun z : UpgradingSpanningTreeInstance × Witness => check R z.1 z.2 := by
  have graph {α : Type} [BitstringEncoding α] {n : α → ℕ} {e : α → Pairs} {u : α → Bits}
      (hn : Reads n) (he : Reads e) (hu : Reads u) :
      Checks fun x => R (bitEncode (n x, e x, (0 : ℕ)), u x) = true := by
    obtain ⟨f, hf, ef⟩ := (hn.pair (he.pair (Reads.const (0 : ℕ)))).pair hu
    have h : IsPolyTime fun z : (ℕ × Pairs × ℕ) × Bits => R (bitEncode z.1, z.2) :=
      (polyProd ((polyFst Cslib.Complexity.isPolyTime_id).comp polyEncode)
        (polySnd Cslib.Complexity.isPolyTime_id)).comp hr
    exact ⟨_, hf.comp (polyDecodeThen h false), fun hx => by simp [ef hx]⟩
  have x := Reads.self (α := UpgradingSpanningTreeInstance × Witness)
  have z := x.snd.snd.snd
  exact (graph x.fst.fst z.fst x.snd.fst).and
    ((graph x.fst.fst z.snd.fst x.snd.snd.fst).and (testLocal x.fst z))

/-! ### Witness length -/

-- Numbers on a successful bill are bounded by the binary input bound, not by its bit length.
private theorem bill_length {A : Bill} {m : ℕ} (h : A.2.sum = A.1) (hl : A.2.length ≤ m)
    (hs : A.1.size ≤ m + 1) : (bitEncode A).length ≤ 5 * (m + 1) ^ 2 := by
  have hb := list_nat_encode_length_le A.2 (m + 1) fun a ha =>
    (Nat.size_le_size ((List.le_sum_of_mem ha).trans_eq h)).trans hs
  rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := hb.trans (Nat.mul_le_mul_right _ hl)
  nlinarith

private theorem pairs_length {E : Pairs} {N m : ℕ} (h : goodGraph N E) (hn : N ≤ m)
    (hl : E.length ≤ m) : (bitEncode E).length ≤ 9 * (m + 1) ^ 2 := by
  have he := GraphColoring.Verification.witness_length_le E N fun a ha =>
    ⟨(h.1.2.2 a ha).1, (h.1.2.2 a ha).2.1⟩
  apply he.trans
  have := Nat.mul_le_mul hl (show 6 * N + 3 ≤ 6 * m + 3 by omega)
  nlinarith

private theorem witness_bounds {m N D K : ℕ} {L : List Edge} {C W : List ℕ}
    {E T : Pairs} {A B : Bill} (hlen : (bitEncode (N, L, C, D, K)).length ≤ m)
    (h : Valid N L C D K E T W A B) (hw : W.Nodup) :
    (bitEncode (N, E, (0 : ℕ))).length ≤ 100 * (m + 1) ^ 2 ∧
    (bitEncode (N, T, (0 : ℕ))).length ≤ 100 * (m + 1) ^ 2 ∧
    (bitEncode (E, T, W, A, B)).length ≤ 100 * (m + 1) ^ 2 := by
  obtain ⟨hE, hT, hends, -, ht, -, hc, -, hv, ha, hk, hb, hd⟩ := h
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hlen
  have hl : L.length ≤ m := (length_le_length_bitEncode L).trans (by omega)
  have hn : N ≤ m := hc ▸ (length_le_length_bitEncode C).trans (by omega : _ ≤ m)
  have hwl : W.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hw, ← Finset.card_range N]
    exact Finset.card_le_card fun v h => Finset.mem_range.mpr (hv v (List.mem_toFinset.mp h))
  have hW := (bounded_nat_list_encode_length_le W m (hwl.trans hn)
    (fun v h => (hv v h).trans_le hn))
  have hE' := pairs_length hE hn (by rw [← hends, List.length_map]; exact hl)
  have hT' := pairs_length hT hn (by omega)
  have hA := bill_length (A := A) (m := m) (by rw [ha]; rfl)
    (by rw [ha]; simpa [bill] using hwl.trans hn) ((Nat.size_le_size hk).trans (by omega))
  have hB := bill_length (A := B) (m := m) (by rw [hb]; rfl)
    (by rw [hb]; simpa [bill] using hl) ((Nat.size_le_size hd).trans (by omega))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, Nat.size_zero] at hA hB ⊢
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- **UPGRADING SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem upgradingSpanningTree_mem_NP :
    upgradingSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  -- Bound each auxiliary witness individually, even though NP bounds the combined witness.
  obtain ⟨p, R, hR, hs, hc⟩ :=
    bounded_verifier MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  have hg (n : ℕ) (e : Pairs) :
      MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (bitEncode (n, e, (0 : ℕ))) = true ↔
        goodGraph n e := by simp [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, goodGraph]
  obtain ⟨f, hf, ef⟩ := Decodable.canon (α := UpgradingSpanningTreeInstance)
  obtain ⟨r, hr⟩ := hf.length_bound
  let q := Polynomial.C 100 * (r + 1) ^ 2
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ UpgradingSpanningTreeFeasible i)
    (check := check R) (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 12 * p.comp q + Polynomial.C 2 + q) (fun x => ?_) (checkPoly hR)
    (fun i w h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := UpgradingSpanningTreeInstance) x <;>
      simp [upgradingSpanningTreeDec, hx]
  · exact sound ⟨(hg _ _).mp (hs _ _ h.1), (hg _ _).mp (hs _ _ h.2.1), h.2.2⟩
  · obtain ⟨N, L, C, D, K⟩ := i
    obtain ⟨E, T, W, A, B, hv, hw⟩ := complete h.1 h.2
    obtain ⟨u, hu, hU⟩ := hc _ ((hg _ _).mpr hv.1)
    obtain ⟨v, hv', hV⟩ := hc _ ((hg _ _).mpr hv.2.1)
    refine ⟨(u, v, E, T, W, A, B), ⟨hU, hV, hv.2.2⟩, ?_⟩
    have hlen := hr x
    rw [ef _ _ hx] at hlen
    obtain ⟨h₁, h₂, h₃⟩ := witness_bounds hlen hv hw
    have := hu.trans (TM2Composition.eval_mono p h₁)
    have := hv'.trans (TM2Composition.eval_mono p h₂)
    rw [length_bitEncode_prod, length_bitEncode_prod]
    simp only [length_bitEncode_bits, q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_one]
    omega

end MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree
