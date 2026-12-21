/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpgradingSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.SatTimeM
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# UPGRADING SPANNING TREE belongs to NP

The certificate gives the ordered endpoint pairs of the graph, the endpoint pairs of a tree,
the upgraded vertices and two itemised bills. The first bill charges each listed vertex its
upgrade cost. The second charges each input edge its upgraded weight if selected and zero
otherwise. A SUBSET-SUM check with every entry selected verifies each binary sum.

Two MAXIMUM LEAF SPANNING TREE instances with leaf bound zero check the graph and tree lists.
The tree list must have exactly `n - 1` entries. Selecting those pairs in input order recovers
a weighted sublist, even if the certificate lists the pairs in another order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edge := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool
private abbrev Bill := ℕ × List ℕ
private abbrev Cert := Pairs × Pairs × List ℕ × Bill × Bill

private def ends (e : Edge) : ℕ × ℕ := (e.1, e.2.1)

private def charge (T : Pairs) (W : List ℕ) (e : Edge) : ℕ :=
  if ends e ∈ T then upgradedWeight W.toFinset e else 0

private def bill (xs : List ℕ) : Bill := (xs.sum, xs)

private def goodGraph (n : ℕ) (E : Pairs) : Prop :=
  MaximumLeafSpanningTree.WellFormed (n, E, 0) ∧
    MaximumLeafSpanningTree.MaximumLeafSpanningTreeFeasible (n, E, 0)

private def Valid (n : ℕ) (L : List Edge) (C : List ℕ) (D K : ℕ)
    (E T : Pairs) (W : List ℕ) (A B : Bill) : Prop :=
  goodGraph n E ∧ goodGraph n T ∧ L.map ends = E ∧ T ⊆ E ∧ T.length + 1 = n ∧
    (∀ e ∈ L, e.2.2.2.2 ≤ e.2.2.2.1 ∧ e.2.2.2.1 ≤ e.2.2.1) ∧
    C.length = n ∧ 0 < K ∧ (∀ v ∈ W, v < n) ∧
    A = bill (W.map fun v => C.getD v 0) ∧ A.1 ≤ K ∧
    B = bill (L.map (charge T W)) ∧ B.1 ≤ D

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

private def total (r : Bits) : Bool := SSVerify.ssCheck r (frameMarks (afterFrame r))

private theorem encode_bill (t : ℕ) (xs : List ℕ) : bitEncode (t, xs) = encodeSS xs t := by
  change delimit (encodeNat t) ++ ((xs.map bitEncode).map delimit).flatten = _
  simp [encodeSS, List.flatMap_def, Function.comp_def, BinaryNatEncoding.bitEncode_nat]

private theorem total_encode (t : ℕ) (xs : List ℕ) :
    total (bitEncode (t, xs)) = true ↔ xs.sum = t := by
  have hm : frameMarks (afterFrame (bitEncode (t, xs))) = List.replicate xs.length true := by
    change frameMarks (afterFrame (delimit (bitEncode t) ++ bitEncode xs)) = _
    rw [afterFrame_delimit]
    change frameMarks ((xs.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  have hp : SSVerify.pick xs (List.replicate xs.length true) = xs := by
    clear hm
    induction xs with
    | nil => rfl
    | cons a l ih => simp [List.replicate_succ, SSVerify.pick, ih]
  rw [total, hm, encode_bill, SSVerify.ssCheck_encode, hp]

-- The SUBSET-SUM decoder only accepts canonical encodings, even though the input
-- instance decoder also accepts noncanonical naturals.
private theorem total_sound {r : Bits} {A : Bill} (hr : bitDecode r = some A)
    (h : total r = true) : A.2.sum = A.1 := by
  have hc : ∃ xs t, encodeSS xs t = r := by
    unfold total SSVerify.ssCheck at h
    split at h
    · exact ⟨_, _, SSVerify.decodeSS_eq_some.mp (by assumption)⟩
    · contradiction
  obtain ⟨xs, t, he⟩ := hc
  have he' := (encode_bill t xs).trans he
  rw [← he', bitDecode_bitEncode] at hr
  rw [← he', total_encode] at h
  cases hr
  exact h

private theorem polyTotal {r : Bits → Bits} (hr : IsPolyTime r) :
    IsPolyTime fun s => total (r s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  exact (polyPair hr ((hr.comp polyAfterFrame).comp hm)).comp isPolyTime_ssCheck

private theorem map_test {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [DecidableEq β] {P : Bits → Bits → Bits → Bool} {c x y : Bits} {l : List α} {m : List β}
    (hx : bitDecode x = some l) (hy : bitDecode y = some m) (f : α → β)
    (hp : ∀ a b u v, bitDecode a = some u → bitDecode b = some v →
      P c a b = decide (f u = v)) : all2 P c x y = true ↔ l.map f = m := by
  rw [all2_decode (Q := fun u v => decide (f u = v)) hx hy hp,
    ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private def hasVertex (W v : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) v W

private def hasEdge (E a b : Bits) : Bool :=
  anyF (fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) (delimit a ++ b) E

private theorem hasVertex_eq {w : Bits} {W : List ℕ} (hw : bitDecode w = some W) (v : Bits) :
    hasVertex w v = decide (decodeNat v ∈ W) := by
  rw [hasVertex, anyF_decode (Q := fun u => decide (decodeNat v = u)) hw
    (fun _ _ h => by rw [Option.some.inj h]), Bool.eq_iff_iff]
  simp

private theorem hasEdge_eq {e : Bits} {E : Pairs} (he : bitDecode e = some E) (a b : Bits) :
    hasEdge e a b = decide ((decodeNat a, decodeNat b) ∈ E) := by
  have h := anyF_decode (Q := fun p => decide ((decodeNat a, decodeNat b) = p))
    (P := fun p q => decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) (c := delimit a ++ b) he
  rw [hasEdge, h, Bool.eq_iff_iff]
  · simp
  · intro q p hq
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂,
      Prod.ext_iff, Bool.decide_and]

private def costRow (c v y : Bits) : Bool :=
  decide (decodeNat (frameAt v c) = decodeNat y)

private def endRow (_ e p : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (afterFrame p))

private def ordered (_ e : Bits) : Bool :=
  let d := afterFrame (afterFrame e)
  !decide (decodeNat (firstFrame (afterFrame d)) < decodeNat (afterFrame (afterFrame d))) &&
    !decide (decodeNat (firstFrame d) < decodeNat (firstFrame (afterFrame d)))

private def weightRow (tw e y : Bits) : Bool :=
  let a := firstFrame e
  let b := firstFrame (afterFrame e)
  let d := afterFrame (afterFrame e)
  let u := hasVertex (afterFrame tw) a
  let v := hasVertex (afterFrame tw) b
  let r := if hasEdge (firstFrame tw) a b then
      if u && v then afterFrame (afterFrame d)
      else if u || v then firstFrame (afterFrame d) else firstFrame d
    else []
  decide (decodeNat r = decodeNat y)

private theorem endRow_eq {e p : Bits} {a : Edge} {b : ℕ × ℕ}
    (he : bitDecode e = some a) (hp : bitDecode p = some b) :
    endRow [] e p = decide (ends a = b) := by
  obtain ⟨h₀, hr⟩ := decode_pair_fields he
  obtain ⟨h₁, -⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  simp only [endRow, ends, Option.some.inj h₀, Option.some.inj h₁, Option.some.inj ha,
    Option.some.inj hb, Prod.ext_iff, Bool.decide_and]

private theorem ordered_eq {e : Bits} {a : Edge} (he : bitDecode e = some a) :
    ordered [] e = decide (a.2.2.2.2 ≤ a.2.2.2.1 ∧ a.2.2.2.1 ≤ a.2.2.1) := by
  obtain ⟨hd, hr⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields he).2).2
  obtain ⟨hb, hc⟩ := decode_pair_fields hr
  simp only [ordered, Option.some.inj hd, Option.some.inj hb, Option.some.inj hc,
    ← decide_not, not_lt, Bool.decide_and]

private theorem weightRow_eq {t w e y : Bits} {T : Pairs} {W : List ℕ} {a : Edge} {b : ℕ}
    (ht : bitDecode t = some T) (hw : bitDecode w = some W)
    (he : bitDecode e = some a) (hy : bitDecode y = some b) :
    weightRow (delimit t ++ w) e y = decide (charge T W a = b) := by
  obtain ⟨h₀, hr⟩ := decode_pair_fields he
  obtain ⟨h₁, hs⟩ := decode_pair_fields hr
  obtain ⟨hd, hu⟩ := decode_pair_fields hs
  obtain ⟨hb, hc⟩ := decode_pair_fields hu
  simp only [weightRow, charge, upgradedWeight, ends, firstFrame_delimit, afterFrame_delimit,
    hasEdge_eq ht, hasVertex_eq hw, Option.some.inj h₀, Option.some.inj h₁, Option.some.inj hy,
    List.mem_toFinset, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, apply_ite decodeNat,
    Option.some.inj hd, Option.some.inj hb, Option.some.inj hc, show decodeNat [] = 0 by rfl]

private theorem costRow_eq {c v y : Bits} {C : List ℕ} {a b : ℕ} (hc : bitDecode c = some C)
    (hv : bitDecode v = some a) (hy : bitDecode y = some b) :
    costRow c v y = decide (C.getD a 0 = b) := by
  have hv' : decodeNat v = a := Option.some.inj hv
  subst a
  rw [costRow, Option.some.inj hy]
  by_cases h : decodeNat v < C.length
  · rw [Option.some.inj (frameAt_decode hc h), List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    rw [decode_list_nat] at hc
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [List.length_map] at h
    simp only [frameAt, hbs, List.getD_eq_default _ _ (not_lt.mp h)]
    rfl

/-! ### Tests on the input and certificate fields -/

private def subsetRow (e p : Bits) : Bool := hasEdge e (firstFrame p) (afterFrame p)

private def localCheck (n l c d k e t w a b : Bits) : Bool :=
  all2 endRow [] l e && allF subsetRow e t && frameCountEq n (delimit [] ++ t) &&
    allF ordered [] l && frameCountEq n c && decide (decodeNat [] < decodeNat k) &&
    allF (fun m v => decide (decodeNat v < decodeNat m)) n w &&
    all2 costRow c w (afterFrame a) && !decide (decodeNat k < decodeNat (firstFrame a)) &&
    all2 weightRow (delimit t ++ w) l (afterFrame b) &&
    !decide (decodeNat d < decodeNat (firstFrame b))

private theorem itemised {A : Bill} (ha : A.2.sum = A.1) (xs : List ℕ) :
    xs = A.2 ↔ A = bill xs := by
  obtain ⟨t, ys⟩ := A
  change ys.sum = t at ha
  subst t
  exact ⟨fun h => congrArg bill h.symm, fun h => (congrArg Prod.snd h).symm⟩

private theorem local_spec {n l c d k e t w a b : Bits} {N D K : ℕ} {L : List Edge}
    {C W : List ℕ} {E T : Pairs} {A B : Bill}
    (hn : bitDecode n = some N) (hl : bitDecode l = some L) (hc : bitDecode c = some C)
    (hd : bitDecode d = some D) (hk : bitDecode k = some K) (he : bitDecode e = some E)
    (ht : bitDecode t = some T) (hw : bitDecode w = some W) (ha : bitDecode a = some A)
    (hb : bitDecode b = some B) (hA : total a = true) (hB : total b = true) :
    (goodGraph N E ∧ goodGraph N T ∧ localCheck n l c d k e t w a b = true) ↔
      Valid N L C D K E T W A B := by
  have hsub : allF subsetRow e t = true ↔ T ⊆ E := by
    rw [allF_decode (Q := fun p => decide (p ∈ E)) ht, List.all_eq_true]
    · simp only [decide_eq_true_eq]; exact ⟨fun h _ => h _, fun h _ hp => h hp⟩
    · intro q p hq
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
      rw [subsetRow, hasEdge_eq he, Option.some.inj h₁, Option.some.inj h₂]
  have hlen : frameCountEq n (delimit [] ++ t) = decide (T.length + 1 = N) := by
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp ht
    have heq := length_eq_of_mapM_eq_some _ hm
    simp [frameCountEq, blocks_delimit, hbs, heq, Option.some.inj hn]
  have ho := allF_decode (P := ordered) (c := [])
    (Q := fun u => decide (u.2.2.2.2 ≤ u.2.2.2.1 ∧ u.2.2.2.1 ≤ u.2.2.1)) hl
    (fun _ _ h => ordered_eq h)
  have hv := allF_decode (P := fun m v => decide (decodeNat v < decodeNat m)) (c := n)
    (Q := fun u => decide (u < N)) hw (fun _ _ h => by rw [Option.some.inj h, Option.some.inj hn])
  obtain ⟨hat, has⟩ := decode_pair_fields ha
  obtain ⟨hbt, hbs⟩ := decode_pair_fields hb
  have h₀ := map_test (P := endRow) (c := []) hl he ends (fun _ _ _ _ => endRow_eq)
  have h₁ := map_test (P := costRow) (c := c) hw has (fun v => C.getD v 0)
    (fun _ _ _ _ => costRow_eq hc)
  have h₂ := map_test (P := weightRow) (c := delimit t ++ w) hl hbs (charge T W)
    (fun _ _ _ _ => weightRow_eq ht hw)
  simp only [localCheck, Bool.and_eq_true, h₀, hsub, hlen, ho, frameCountEq_decode hc,
    hv, h₁, h₂, itemised (total_sound ha hA), itemised (total_sound hb hB), List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, Option.some.inj hn,
    Option.some.inj hk, Option.some.inj hd, Option.some.inj hat, Option.some.inj hbt,
    show decodeNat [] = 0 by rfl, Valid, and_assoc]

private theorem polyHasEdge {e a b : Bits → Bits} (he : IsPolyTime e) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => hasEdge (e s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  exact polyAnyF (combine Bool.and (polyNatEq (f.comp f) (g.comp f))
    (polyNatEq (f.comp g) (g.comp g))) (polyPack ha hb) he

private theorem polyHasVertex {w a : Bits → Bits} (hw : IsPolyTime w) (ha : IsPolyTime a) :
    IsPolyTime fun s => hasVertex (w s) (a s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) ha hw

private theorem polyWeightRow : IsPolyTime fun s => weightRow (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := g.comp f
  have a := e.comp f
  have b := (e.comp g).comp f
  have d := (e.comp g).comp g
  have u := polyHasVertex (f.comp g) a
  have v := polyHasVertex (f.comp g) b
  exact polyNatEq (polyIte (polyHasEdge (f.comp f) a b)
    (polyIte (combine Bool.and u v) ((d.comp g).comp g)
      (polyIte (combine Bool.or u v) ((d.comp g).comp f) (d.comp f))) (polyConst [])) (g.comp g)

private theorem polyLocal {n l c d k e t w a b : Bits → Bits}
    (hn : IsPolyTime n) (hl : IsPolyTime l) (hc : IsPolyTime c) (hd : IsPolyTime d)
    (hk : IsPolyTime k) (he : IsPolyTime e) (ht : IsPolyTime t) (hw : IsPolyTime w)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s =>
      localCheck (n s) (l s) (c s) (d s) (k s) (e s) (t s) (w s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have r := g.comp f
  have p := g.comp g
  have ds := p.comp g
  have d₀ := ds.comp f
  have d₁ := (ds.comp g).comp f
  have d₂ := (ds.comp g).comp g
  have hEnds : IsPolyTime fun s => endRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.and (polyNatEq (r.comp f) (p.comp f))
        (polyNatEq ((r.comp g).comp f) (p.comp g))
  have hSub : IsPolyTime fun s => subsetRow (firstFrame s) (afterFrame s) := polyHasEdge f r p
  have hOrd : IsPolyTime fun s => ordered (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatLt d₁ d₂)) (polyNotB (polyNatLt d₀ d₁))
  have hCost : IsPolyTime fun s => costRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq (polyFrameAt r f) p
  have h₀ := combine Bool.and (polyAll2 hEnds (polyConst []) hl he) (polyAllF hSub he ht)
  have h₁ := combine Bool.and h₀ (polyFrameCountEq hn (polyAppend (polyConst (delimit [])) ht))
  have h₂ := combine Bool.and h₁ (polyAllF hOrd (polyConst []) hl)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameCountEq hn hc))
    (polyNatLt (polyConst []) hk)
  have h₄ := combine Bool.and h₃ (polyAllF (P := fun m v => decide (decodeNat v < decodeNat m))
    (polyNatLt g f) hn hw)
  have h₅ := combine Bool.and (combine Bool.and h₄ (polyAll2 hCost hc hw (ha.comp g)))
    (polyNotB (polyNatLt hk (ha.comp f)))
  exact combine Bool.and (combine Bool.and h₅ (polyAll2 polyWeightRow (polyPack ht hw) hl
    (hb.comp g))) (polyNotB (polyNatLt hd (hb.comp f)))

/-! ### Verifying the two graphs -/

private abbrev Verifier := Bits × Bits → Bool

private def graphInput (n e : Bits) := delimit n ++ delimit e

-- The two auxiliary witnesses share one overall length allowance. Use Cook–Levin to get a
-- verifier sound even when one witness exceeds its individual polynomial bound.
private def GraphVerifier (p : Polynomial ℕ) (R : Verifier) : Prop :=
  ∀ {n e : Bits} {N : ℕ} {E : Pairs}, bitDecode n = some N → bitDecode e = some E →
    (goodGraph N E → ∃ u, u.length ≤ p.eval (graphInput n e).length ∧
      R (graphInput n e, u) = true) ∧ (∀ u, R (graphInput n e, u) = true → goodGraph N E)

open Cslib.CookLevin Cslib.Complexity.SatVerifier.Machine Cslib.Logic.LegacyPL in
private theorem graphVerifier_exists : ∃ p R, IsPolyTime R ∧ GraphVerifier p R := by
  classical
  obtain ⟨g, hg, hred⟩ := cook_levin_SAT_np_complete.2 _
    MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  obtain ⟨p, hp⟩ := hg.length_bound
  refine ⟨p, fun q => (satVerifier (g q.1, q.2)).ret, hg.map_fst.comp isPolyTime_satVerifier, ?_⟩
  intro n e N E hn he
  have hx : bitDecode (α := MaximumLeafSpanningTree.MaximumLeafSpanningTreeInstance)
      (graphInput n e) = some (N, E, 0) := by
    unfold graphInput
    rw [← List.append_nil (delimit e), ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hn, ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, he]
    rfl
  have iffSat : goodGraph N E ↔ satDec (g (graphInput n e)) = true := by
    simp only [← hred, MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hx,
      decide_eq_true_eq, goodGraph]
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := (satVerifier_verifies _).mp (iffSat.mp h)
    rw [Polynomial.eval_X] at hu
    exact ⟨u, hu.trans (hp _), hv⟩
  · intro u h
    apply iffSat.mpr
    change (satVerifier (g (graphInput n e), u)).ret = true at h
    cases hd : decodeCNF (g (graphInput n e)) with
    | none => simp [satVerifier_none hd] at h
    | some φ =>
      rw [satVerifier_some hd, checkCNF_ret] at h
      have hm : g (graphInput n e) ∈ SATLang :=
        ⟨φ, ((decodeCNF_eq_some_iff _ _).mp hd).symm, cnfSat_iff_exists_satisfies.mpr ⟨_, h⟩⟩
      exact ite_eq_left hm

private def fieldCheck (R : Verifier) (x z u v : Bits) : Bool :=
  let n := firstFrame x
  let l := firstFrame (afterFrame x)
  let c := firstFrame (afterFrame (afterFrame x))
  let dk := afterFrame (afterFrame (afterFrame x))
  let e := firstFrame z
  let t := firstFrame (afterFrame z)
  let w := firstFrame (afterFrame (afterFrame z))
  let ab := afterFrame (afterFrame (afterFrame z))
  let a := firstFrame ab
  let b := afterFrame ab
  R (graphInput n e, u) && R (graphInput n t, v) && total a && total b &&
    localCheck n l c (firstFrame dk) (afterFrame dk) e t w a b

private def verify (R : Verifier) (q : Bits × Bits) : Bool :=
  let z := afterFrame (afterFrame q.2)
  (bitDecode (α := UpgradingSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Cert) z).isSome && fieldCheck R q.1 z (firstFrame q.2)
      (firstFrame (afterFrame q.2))

private theorem polyFieldCheck {R : Verifier} (hr : IsPolyTime R) {x z u v : Bits → Bits}
    (hx : IsPolyTime x) (hz : IsPolyTime z) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => fieldCheck R (x s) (z s) (u s) (v s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have n := hx.comp f
  have l := (hx.comp g).comp f
  have c := ((hx.comp g).comp g).comp f
  have dk := ((hx.comp g).comp g).comp g
  have e := hz.comp f
  have t := (hz.comp g).comp f
  have w := ((hz.comp g).comp g).comp f
  have ab := ((hz.comp g).comp g).comp g
  have a := ab.comp f
  have b := ab.comp g
  have h₁ := (polyPair (polyPack n (e.comp polyDelimit)) hu).comp hr
  have h₂ := (polyPair (polyPack n (t.comp polyDelimit)) hv).comp hr
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂)
    (polyTotal a)) (polyTotal b)) (polyLocal n l c (dk.comp f) (dk.comp g) e t w a b)

private theorem polyVerify {R : Verifier} (hr : IsPolyTime R) : IsPolyTime (verify R) := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp un
  have hw := polyAfterFrame.comp un
  have hz := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hn
  have he := polyDecodable_list hp
  have hb := polyDecodable_prod hn hl
  have hi : PolyDecodable UpgradingSpanningTreeInstance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hn hp)))) (polyDecodable_prod hl hp))
  have hc : PolyDecodable Cert := polyDecodable_prod he (polyDecodable_prod he
    (polyDecodable_prod hl (polyDecodable_prod hb hb)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hz)) (polyFieldCheck hr hx hz
    (hw.comp polyFirstFrame) ((hw.comp polyAfterFrame).comp polyFirstFrame))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_sound {R : Verifier} {p : Polynomial ℕ} (hr : GraphVerifier p R)
    {x y : Bits} (h : verify R (x, y) = true) : upgradingSpanningTreeDec x = true := by
  classical
  let z := afterFrame (afterFrame y)
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨N, L, C, D, K⟩, hx⟩, ⟨⟨E, T, W, A, B⟩, hz⟩⟩, h⟩ := h
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hl, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hd, hk⟩ := decode_pair_fields hx₃
  obtain ⟨he, hz₁⟩ := decode_pair_fields hz
  obtain ⟨ht, hz₂⟩ := decode_pair_fields hz₁
  obtain ⟨hw, hz₃⟩ := decode_pair_fields hz₂
  obtain ⟨ha, hb⟩ := decode_pair_fields hz₃
  simp only [fieldCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hE, hT⟩, hA⟩, hB⟩, hcheck⟩ := h
  have hv := (local_spec hn hl hc hd hk he ht hw ha hb hA hB).mp
    ⟨(hr hn he).2 _ hE, (hr hn ht).2 _ hT, hcheck⟩
  simp only [upgradingSpanningTreeDec, hx, decide_eq_true_eq]
  exact sound hv

/-! ### Witness length -/

-- Numbers on a successful bill are bounded by the binary input bound, not by its bit length.
private theorem bill_length {A : Bill} {m : ℕ} (h : A.2.sum = A.1) (hl : A.2.length ≤ m)
    (hs : A.1.size ≤ m + 1) : (bitEncode A).length ≤ 5 * (m + 1) ^ 2 := by
  have hb := list_nat_encode_length_le A.2 (m + 1) fun a ha =>
    (Nat.size_le_size ((List.le_sum_of_mem ha).trans_eq h)).trans hs
  change (delimit (bitEncode A.1) ++ bitEncode A.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hb.trans (Nat.mul_le_mul_right _ hl)
  nlinarith

private theorem pairs_length {E : Pairs} {N m : ℕ} (h : goodGraph N E) (hn : N ≤ m)
    (hl : E.length ≤ m) : (bitEncode E).length ≤ 9 * (m + 1) ^ 2 := by
  have he := GraphColoring.Verification.witness_length_le E N fun a ha =>
    ⟨(h.1.2.2 a ha).1, (h.1.2.2 a ha).2.1⟩
  apply he.trans
  have := Nat.mul_le_mul hl (show 6 * N + 3 ≤ 6 * m + 3 by omega)
  nlinarith

private theorem input_bounds {x : Bits} {N D K : ℕ} {L : List Edge} {C : List ℕ}
    (hx : bitDecode x = some (N, L, C, D, K)) :
    L.length ≤ x.length ∧ C.length ≤ x.length ∧ D.size ≤ x.length + 1 ∧ K.size ≤ x.length + 1 := by
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hl, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hd, hk⟩ := decode_pair_fields hx₃
  have bound : ∀ (s : Bits) (a : ℕ), bitDecode s = some a → a.size ≤ s.length + 1 := by
    intro s a ha
    rw [← Option.some.inj ha, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  have := length_frames x
  have := length_frames (afterFrame x)
  have := length_frames (afterFrame (afterFrame x))
  have := length_frames (afterFrame (afterFrame (afterFrame x)))
  have := decoded_list_length_le hl
  have := decoded_list_length_le hc
  have := bound _ _ hd
  have := bound _ _ hk
  omega

private theorem witness_bounds {x : Bits} {N D K : ℕ} {L : List Edge} {C W : List ℕ}
    {E T : Pairs} {A B : Bill} (hx : bitDecode x = some (N, L, C, D, K))
    (h : Valid N L C D K E T W A B) (hw : W.Nodup) :
    (graphInput (firstFrame x) (bitEncode E)).length ≤ 100 * (x.length + 1) ^ 2 ∧
    (graphInput (firstFrame x) (bitEncode T)).length ≤ 100 * (x.length + 1) ^ 2 ∧
    (bitEncode (E, T, W, A, B)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨hE, hT, hends, -, ht, -, hc, -, hv, ha, hk, hb, hd⟩ := h
  obtain ⟨hl, hn, hD, hK⟩ := input_bounds hx
  rw [hc] at hn
  have hwl : W.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hw, ← Finset.card_range N]
    exact Finset.card_le_card fun v h => Finset.mem_range.mpr (hv v (List.mem_toFinset.mp h))
  have hW := (bounded_nat_list_encode_length_le W x.length (hwl.trans hn)
    (fun v h => (hv v h).trans_le hn))
  have hE' := pairs_length hE hn (by rw [← hends, List.length_map]; exact hl)
  have hT' := pairs_length hT hn (by omega)
  have hA := bill_length (A := A) (m := x.length) (by rw [ha]; rfl)
    (by rw [ha]; simpa [bill] using hwl.trans hn) ((Nat.size_le_size hk).trans hK)
  have hB := bill_length (A := B) (m := x.length) (by rw [hb]; rfl)
    (by rw [hb]; simpa [bill] using hl) ((Nat.size_le_size hd).trans hD)
  have := length_frames x
  refine ⟨?_, ?_, ?_⟩
  · simp only [graphInput, List.length_append, length_delimit]; nlinarith
  · simp only [graphInput, List.length_append, length_delimit]; nlinarith
  · change (delimit (bitEncode E) ++ (delimit (bitEncode T) ++ (delimit (bitEncode W) ++
      (delimit (bitEncode A) ++ bitEncode B)))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

private noncomputable def allowance (p : Polynomial ℕ) : Polynomial ℕ :=
  let q : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 1) ^ 2
  Polynomial.C 4 * p.comp q + Polynomial.C 2 + q

private theorem verify_complete {R : Verifier} {p : Polynomial ℕ} (hr : GraphVerifier p R)
    {x : Bits} {N D K : ℕ} {L : List Edge} {C W : List ℕ} {E T : Pairs} {A B : Bill}
    (hx : bitDecode x = some (N, L, C, D, K)) (h : Valid N L C D K E T W A B) (hw : W.Nodup) :
    ∃ y : Bits, y.length ≤ (allowance p).eval x.length ∧ verify R (x, y) = true := by
  obtain ⟨h₁, h₂, h₃⟩ := witness_bounds hx h hw
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hl, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hc, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hd, hk⟩ := decode_pair_fields hx₃
  obtain ⟨u, hu, hU⟩ := (hr hn (bitDecode_bitEncode E)).1 h.1
  obtain ⟨v, hv, hV⟩ := (hr hn (bitDecode_bitEncode T)).1 h.2.1
  let z := bitEncode (E, T, W, A, B)
  refine ⟨delimit u ++ (delimit v ++ z), ?_, ?_⟩
  · have := hu.trans (TM2Composition.eval_mono p h₁)
    have := hv.trans (TM2Composition.eval_mono p h₂)
    simp only [List.length_append, length_delimit, allowance, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, z]
    omega
  · have hA : total (bitEncode A) = true := by
      obtain ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩ := h
      exact (total_encode _ _).mpr rfl
    have hB : total (bitEncode B) = true := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ := h
      exact (total_encode _ _).mpr rfl
    have hcheck := ((local_spec hn hl hc hd hk (bitDecode_bitEncode E) (bitDecode_bitEncode T)
      (bitDecode_bitEncode W) (bitDecode_bitEncode A) (bitDecode_bitEncode B) hA hB).mpr h).2.2
    have hz : bitDecode (α := Cert) z = some (E, T, W, A, B) := bitDecode_bitEncode _
    have henc : z = delimit (bitEncode E) ++ (delimit (bitEncode T) ++ (delimit (bitEncode W) ++
        (delimit (bitEncode A) ++ bitEncode B))) := rfl
    simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hz, Option.isSome_some,
      Bool.true_and]
    simp only [fieldCheck, henc, firstFrame_delimit, afterFrame_delimit, hU, hV, hA, hB,
      hcheck, Bool.true_and]

/-- **UPGRADING SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem upgradingSpanningTree_mem_NP :
    upgradingSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, R, hR, hr⟩ := graphVerifier_exists
  refine ⟨allowance p, verify R, polyVerify hR, fun x => ⟨?_, ?_⟩⟩
  · intro h
    cases hx : bitDecode (α := UpgradingSpanningTreeInstance) x with
    | none => simp [upgradingSpanningTreeDec, hx] at h
    | some i =>
      obtain ⟨N, L, C, D, K⟩ := i
      simp only [upgradingSpanningTreeDec, hx, decide_eq_true_eq] at h
      obtain ⟨_, _, _, _, _, hv, hw⟩ := complete h.1 h.2
      exact verify_complete hr hx hv hw
  · rintro ⟨y, -, hy⟩
    exact verify_sound hr hy

end MetaMathlibExt.Complexity.NPComplete.UpgradingSpanningTree
