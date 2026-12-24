/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# TREEWIDTH OF BIPARTITE GRAPHS belongs to NP

This module proves `treewidthBipartite_mem_NP`. The verifier and its proofs are derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open Treewidth MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff keyLtRaw decode_shift length_encode_list_le)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw fstEqRaw polyFstEqRaw)

/-! ### The check on decoded certificates -/

-- Certificate: a pair `(C, R)` of a GRAPH COLORING certificate `C` for the instance `(n, E, 2)`
-- of `GraphColoring.Verification.ok`, and a list `R` of rows `(v, d, L)` in strictly increasing
-- order of `v`, one for each vertex `v` that is an endpoint of an edge: a rank `d` and a list `L`
-- of at most `K` vertices, read as the ranked bags of `Treewidth.treewidthAtMost_of_rankedBags`.
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ)

-- The row `r` belongs to `a` and its list contains `b`.
private def owns (a b : ℕ) (r : ℕ × ℕ × List ℕ) : Bool :=
  decide (r.1 = a) && r.2.2.contains b

-- The row `p` has smaller rank than `r`, and every vertex of `r`'s list is `p`'s vertex or on
-- `p`'s list.
private def below (r p : ℕ × ℕ × List ℕ) : Bool :=
  decide (p.2.1 < r.2.1) && r.2.2.all fun a => decide (p.1 = a) || p.2.2.contains a

private def check (i : TreewidthInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 2 i.2.1 c.1 &&
    (c.2.isEmpty || ascending (·.1) c.2 (i.1, 0, [])) &&
    i.2.1.all (fun e => c.2.any (owns e.1 e.2) || c.2.any (owns e.2 e.1)) &&
    c.2.all (fun r => decide (r.2.2.length ≤ i.2.2)) &&
    c.2.all fun r => r.2.2.isEmpty || c.2.any (below r)

/-! ### Soundness -/

private theorem sound {i : TreewidthInstance} {c : Cert} (h : check i c = true) :
    BipartiteWellFormed i ∧ TreewidthFeasible i := by
  classical
  obtain ⟨n, E, k⟩ := i
  obtain ⟨C, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hC, hasc⟩, hcov⟩, hlen⟩, hpar⟩ := h
  obtain ⟨hw, hc⟩ := GraphColoring.Verification.sound hC
  -- Vertices are strictly increasing and below `n`.
  have hkeys : (R.map (·.1)).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < n := by
    rcases hasc with h0 | ha
    · rw [List.isEmpty_iff] at h0
      simp [h0]
    · exact ⟨(ascending_iff.mp ha).2.1, (ascending_iff.mp ha).2.2⟩
  let rowOf (u : Fin n) := R.find? fun s => decide (s.1 = u.val)
  have rowOf_eq {r : ℕ × ℕ × List ℕ} (hr : r ∈ R) (hu : r.1 < n) : rowOf ⟨r.1, hu⟩ = some r := by
    have hsome : (rowOf ⟨r.1, hu⟩).isSome := List.find?_isSome.mpr ⟨r, hr, by simp⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    rw [hs, List.inj_on_of_nodup_map (hkeys.1.imp ne_of_lt) (List.mem_of_find?_eq_some hs) hr
      (by simpa using List.find?_some hs)]
  have rowOf_mem {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) :
      r ∈ R ∧ r.1 = u.val :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  let d (u : Fin n) : ℕ := ((rowOf u).map (·.2.1)).getD 0
  let B (u : Fin n) : Finset (Fin n) :=
    match rowOf u with
    | some r => Finset.univ.filter fun v => v.val ∈ r.2.2
    | none => ∅
  have hB {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) (v : Fin n) :
      v ∈ B u ↔ v.val ∈ r.2.2 := by
    simp [B, h]
  have hd {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) : d u = r.2.1 := by simp [d, h]
  refine ⟨⟨hw, hc⟩, treewidthAtMost_of_rankedBags d B ?_ ?_ ?_⟩
  · intro u
    cases hu : rowOf u with
    | none => simp [B, hu]
    | some r =>
      simp only [B, hu]
      refine le_trans ?_ (hlen r (rowOf_mem hu).1)
      exact (Finset.card_le_card_of_injOn Fin.val (fun v hv => by
        simpa using (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h)).trans
        (List.toFinset_card_le _)
  · intro u v huv
    -- An edge `(a, b)` with `b` on the list of `a`'s row.
    have edge : ∀ a b : Fin n, (∃ r ∈ R, owns a.val b.val r = true) → b ∈ B a := by
      rintro a b ⟨r, hr, hor⟩
      simp only [owns, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hor
      have hu : rowOf a = some r := by
        have := rowOf_eq hr (hkeys.2 r hr)
        rwa [show (⟨r.1, hkeys.2 r hr⟩ : Fin n) = a from Fin.ext hor.1] at this
      exact (hB hu b).mpr hor.2
    rcases huv.2 with he | he
    · rcases hcov _ he with h | h
      · exact .inl (edge u v h)
      · exact .inr (edge v u h)
    · rcases hcov _ he with h | h
      · exact .inr (edge v u h)
      · exact .inl (edge u v h)
  · intro u
    cases hu : rowOf u with
    | none => exact .inl (by simp [B, hu])
    | some r =>
      obtain ⟨hr, -⟩ := rowOf_mem hu
      rcases hpar r hr with h0 | ⟨p, hp, hbelow⟩
      · left
        rw [List.isEmpty_iff] at h0
        ext v
        simp [hB hu, h0]
      · right
        simp only [below, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, List.contains_iff_mem] at hbelow
        let q : Fin n := ⟨p.1, hkeys.2 p hp⟩
        have hq : rowOf q = some p := rowOf_eq hp (hkeys.2 p hp)
        refine ⟨q, by rw [hd hq, hd hu]; exact hbelow.1, fun v hv => ?_⟩
        rcases hbelow.2 v.val ((hB hu v).mp hv) with h | h
        · exact Finset.mem_insert.mpr (.inl (Fin.ext h.symm))
        · exact Finset.mem_insert.mpr (.inr ((hB hq v).mpr h))

/-! ### Completeness -/

-- Restricting ranked bags to a set `S` keeps a lower-ranked parent inside `S`: a parent outside
-- `S` drops out of the restricted bag, and its own parent is used instead.
private theorem restricted_parent {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (S : Finset (Fin n)) :
    ∀ u, (B u ∩ S).Nonempty → ∃ q ∈ S, d q < d u ∧ B u ∩ S ⊆ insert q (B q ∩ S) := by
  classical
  intro u
  induction hm : d u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    intro hne
    rcases hp u with h0 | ⟨p, hpu, hsub⟩
    · simp [h0] at hne
    by_cases hpS : p ∈ S
    · refine ⟨p, hpS, hm ▸ hpu, fun v hv => ?_⟩
      obtain ⟨hvB, hvS⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_insert.mp (hsub hvB) with h | h
      · exact Finset.mem_insert.mpr (.inl h)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_inter.mpr ⟨h, hvS⟩))
    · have hup : B u ∩ S ⊆ B p ∩ S := fun v hv => by
        obtain ⟨hvB, hvS⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_insert.mp (hsub hvB) with h | h
        · exact absurd (h ▸ hvS) hpS
        · exact Finset.mem_inter.mpr ⟨h, hvS⟩
      obtain ⟨q, hqS, hqp, hq⟩ := ih (d p) (hm ▸ hpu) p rfl (hne.mono hup)
      exact ⟨q, hqS, by omega, hup.trans hq⟩

private theorem complete {i : TreewidthInstance} (hw : BipartiteWellFormed i)
    (hf : TreewidthFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.length = i.2.1.length ∧
      (∀ y ∈ c.1, y.1 < 2 * i.2.1.length ∧ y.2 < 2 * i.2.1.length) ∧
      c.2.length ≤ 2 * i.2.1.length ∧
      ∀ r ∈ c.2, r.1 < i.1 ∧ r.2.1 ≤ i.1 ∧ r.2.2.length ≤ 2 * i.2.1.length ∧
        ∀ v ∈ r.2.2, v < i.1 := by
  classical
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hbw, hbip⟩ := hw
  obtain ⟨d, B, hdn, hBk, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete (K := 2) hbw hbip
  -- The endpoints of the edges.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  have hS : S.card ≤ 2 * E.length := by
    calc S.card ≤ ((E.flatMap fun e => [e.1, e.2]).toFinset).card :=
          Finset.card_le_card_of_injOn Fin.val (fun v hv => by
            obtain ⟨e, he, h⟩ := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            exact ⟨e, he, h.imp Eq.symm Eq.symm⟩) (fun _ _ _ _ h => Fin.ext h)
      _ ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
      _ = 2 * E.length := by
        clear hbw hbip hC hClen hCb
        induction E with
        | nil => rfl
        | cons e E ih => simp only [List.flatMap_cons, List.length_append]; simp; omega
  let mk (u : Fin n) : ℕ × ℕ × List ℕ := (u.val, d u, ((B u ∩ S).sort (· ≤ ·)).map Fin.val)
  let R := (S.sort (· ≤ ·)).map mk
  have hmemR {u : Fin n} (hu : u ∈ S) : mk u ∈ R :=
    List.mem_map_of_mem ((Finset.mem_sort _).mpr hu)
  have hlist (u : Fin n) (v : ℕ) : v ∈ (mk u).2.2 ↔ ∃ w ∈ B u ∩ S, w.val = v := by
    simp [mk]
  have hkeys : R.map (·.1) = (S.sort (· ≤ ·)).map Fin.val := by simp [R, mk]
  refine ⟨(C, R), ?_, hClen, hCb, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true]
    refine ⟨⟨⟨⟨hC, ?_⟩, fun e he => ?_⟩, fun r hr => ?_⟩, fun r hr => ?_⟩
    · by_cases hR : R = []
      · exact .inl (by simp [hR])
      refine .inr (ascending_iff.mpr ⟨hR, ?_, ?_⟩)
      · rw [hkeys]
        exact (Finset.sortedLT_sort S).pairwise.map _ fun _ _ h => h
      · intro r hr
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
        exact u.isLt
    · obtain ⟨ha, hb, hne, -⟩ := hbw.2 e he
      let a : Fin n := ⟨e.1, ha⟩
      let b : Fin n := ⟨e.2, hb⟩
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, .inl rfl⟩
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, .inr rfl⟩
      have hab : (Graph (n, E, k)).Adj a b := ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
      rcases hedge a b hab with h | h
      · refine .inl ⟨mk a, hmemR haS, ?_⟩
        simp only [owns, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
        exact ⟨rfl, (hlist a _).mpr ⟨b, Finset.mem_inter.mpr ⟨h, hbS⟩, rfl⟩⟩
      · refine .inr ⟨mk b, hmemR hbS, ?_⟩
        simp only [owns, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
        exact ⟨rfl, (hlist b _).mpr ⟨a, Finset.mem_inter.mpr ⟨h, haS⟩, rfl⟩⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      simp only [mk, List.length_map, Finset.length_sort]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hBk u)
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      by_cases hne : (B u ∩ S).Nonempty
      · obtain ⟨q, hqS, hqd, hsub⟩ := restricted_parent d B hpar S u hne
        refine .inr ⟨mk q, hmemR hqS, ?_⟩
        simp only [below, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, List.contains_iff_mem]
        refine ⟨hqd, fun a ha => ?_⟩
        obtain ⟨w, hw', rfl⟩ := (hlist u a).mp ha
        rcases Finset.mem_insert.mp (hsub hw') with h | h
        · exact .inl (congrArg Fin.val h.symm)
        · exact .inr ((hlist q _).mpr ⟨w, h, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [mk, hne]
  · simpa [R] using hS
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨u.isLt, hdn u, ?_, fun v hv => ?_⟩
    · simp only [mk, List.length_map, Finset.length_sort]
      exact (Finset.card_le_card Finset.inter_subset_right).trans hS
    · obtain ⟨w, -, rfl⟩ := (hlist u v).mp hv
      exact w.isLt

/-! ### The check on raw bit strings -/

-- `owns e.1 e.2`, read on a raw edge `e` and a raw row `r`.
private def ownsFst (e r : List Bool) : Bool :=
  fstEqRaw (firstFrame e) r && natMemRaw (afterFrame (afterFrame r)) (afterFrame e)

-- `owns e.2 e.1`, read on a raw edge `e` and a raw row `r`.
private def ownsSnd (e r : List Bool) : Bool :=
  fstEqRaw (afterFrame e) r && natMemRaw (afterFrame (afterFrame r)) (firstFrame e)

private def coverRaw (R e : List Bool) : Bool := anyF ownsFst e R || anyF ownsSnd e R

private def fitsRaw (K r : List Bool) : Bool := !frameLt K (afterFrame (afterFrame r))

private def memRaw (p a : List Bool) : Bool :=
  fstEqRaw a p || natMemRaw (afterFrame (afterFrame p)) a

private def belowRaw (r p : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame p)) < decodeNat (firstFrame (afterFrame r))) &&
    allF memRaw p (afterFrame (afterFrame r))

private def parentRaw (R r : List Bool) : Bool :=
  (afterFrame (afterFrame r)).isEmpty || anyF belowRaw r R

private def checkFields (N E K C R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) C &&
    (R.isEmpty ||
      all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit N ++ (delimit [] ++ [])))) &&
    allF coverRaw R E && allF fitsRaw K R && allF parentRaw R R

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TreewidthInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

/-! ### The raw check reads the decoded check -/

private theorem checkFields_eq {N Ew Kw Cw Rw : List Bool} {n k : ℕ} {E C : List (ℕ × ℕ)}
    {R : List (ℕ × ℕ × List ℕ)} (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode Ew = some E)
    (hK : bitDecode (α := ℕ) Kw = some k) (hC : bitDecode Cw = some C)
    (hR : bitDecode Rw = some R) :
    checkFields N Ew Kw Cw Rw = check (n, E, k) (C, R) := by
  have hEmp : ∀ {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α},
      bitDecode x = some as → x.isEmpty = as.isEmpty := by
    intro α _ x as h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := length_eq_of_mapM_eq_some _ hm
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, blocks_decode_sound hb,
      ← List.length_eq_zero_iff, ← List.length_eq_zero_iff (l := as), hl]
    cases bs <;> simp
  have hRow : ∀ {rw : List Bool} {r : ℕ × ℕ × List ℕ}, bitDecode rw = some r →
      decodeNat (firstFrame rw) = r.1 ∧ decodeNat (firstFrame (afterFrame rw)) = r.2.1 ∧
        bitDecode (afterFrame (afterFrame rw)) = some r.2.2 := by
    intro rw r h
    obtain ⟨h₁, h⟩ := decode_pair_fields h
    obtain ⟨h₂, h₃⟩ := decode_pair_fields h
    exact ⟨Option.some.inj h₁, Option.some.inj h₂, h₃⟩
  have hSent : bitDecode (α := ℕ × ℕ × List ℕ) (delimit N ++ (delimit [] ++ [])) =
      some (decodeNat N, 0, []) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some]
    rfl
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit Ew ++ bitEncode (2 : ℕ))) = some (n, E, 2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, bitDecode_bitEncode, Option.map_some]
  simp only [checkFields, check, GraphColoring.Verification.gcCheck, hg, hC, hEmp hR]
  congr 1
  · congr 1
    · congr 1
      · congr 2
        rw [all2_decode (Q := fun a b : ℕ × ℕ × List ℕ => decide (a.1 < b.1)) hR
          (decode_shift hR hSent) fun ρw σw a b ha hb => by
            simp only [keyLtRaw]
            exact congrArg₂ (fun a b => decide (a < b)) (hRow ha).1 (hRow hb).1,
          Option.some.inj hN]
        rfl
      · refine allF_decode hE fun ew e he => ?_
        obtain ⟨h₁, h₂⟩ := decode_pair_fields he
        simp only [coverRaw]
        rw [anyF_decode (Q := owns e.1 e.2) hR fun rw r hr => by
            simp only [ownsFst, fstEqRaw, owns, (hRow hr).1, natMemRaw_eq (hRow hr).2.2,
              Option.some.inj h₁, Option.some.inj h₂],
          anyF_decode (Q := owns e.2 e.1) hR fun rw r hr => by
            simp only [ownsSnd, fstEqRaw, owns, (hRow hr).1, natMemRaw_eq (hRow hr).2.2,
              Option.some.inj h₁, Option.some.inj h₂]]
    · refine allF_decode hR fun rw r hr => ?_
      simp only [fitsRaw, frameLt_decode (hRow hr).2.2, Option.some.inj hK]
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
  · refine allF_decode hR fun rw r hr => ?_
    obtain ⟨h₁, h₂, h₃⟩ := hRow hr
    simp only [parentRaw, hEmp h₃]
    congr 1
    refine anyF_decode hR fun pw p hp => ?_
    obtain ⟨g₁, g₂, g₃⟩ := hRow hp
    simp only [belowRaw, below, h₂, g₂]
    congr 1
    refine allF_decode h₃ fun aw a ha => ?_
    simp only [memRaw, fstEqRaw, Option.some.inj ha, g₁, natMemRaw_eq g₃]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckFields {N E K C R : List Bool → List Bool} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hR : IsPolyTime R) :
    IsPolyTime fun s => checkFields (N s) (E s) (K s) (C s) (R s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have dl := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have cst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hF : IsPolyTime fun s => ownsFst (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFstEqRaw (ff.comp ff) af)
      (polyNatMemRaw ((af.comp af).comp af) (ff.comp af))
  have hS : IsPolyTime fun s => ownsSnd (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFstEqRaw (ff.comp af) af)
      (polyNatMemRaw ((af.comp af).comp af) (ff.comp ff))
  have hcov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hF af ff) (polyAnyF hS af ff)
  have hfit : IsPolyTime fun s => fitsRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyFrameLt ff ((af.comp af).comp af))
  have hmem : IsPolyTime fun s => memRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyFstEqRaw af ff) (polyNatMemRaw ((ff.comp af).comp af) af)
  have hbelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((af.comp af).comp ff) ((ff.comp af).comp ff))
      (polyAllF hmem af ((ff.comp af).comp af))
  have hpar : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (((af.comp af).comp af).comp polyIsEmpty) (polyAnyF hbelow af ff)
  have hkey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((af.comp ff).comp ff) ((af.comp af).comp ff)
  have g := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (hN.comp dl) (app (hE.comp dl) (cst (bitEncode (2 : ℕ))))) hC).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have asc := combine Bool.or (hR.comp polyIsEmpty) (polyAll2 hkey (cst []) hR
    (app (hR.comp af) ((app (hN.comp dl) (cst (delimit [] ++ []))).comp dl)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and g asc)
    (polyAllF hcov hR hE)) (polyAllF hfit hK hR)) (polyAllF hpar hR hR)

private theorem polyVerify : IsPolyTime verify := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have unf : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have inX := ff.comp unf
  have inW := af.comp unf
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dinst : PolyDecodable TreewidthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dpair)
      polyDecodable_nat)
  have dcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat))))
  have raw := polyCheckFields (inX.comp ff) ((inX.comp af).comp ff) ((inX.comp af).comp af)
    (inW.comp ff) (inW.comp af)
  have h := combine Bool.and (combine Bool.and (dinst _ inX) (dcert _ inW)) raw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  rcases q with ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Certificate length and the theorem -/

private theorem cert_short {x : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) {c : Cert} (hc₁ : c.1.length = E.length)
    (hcb : ∀ y ∈ c.1, y.1 < 2 * E.length ∧ y.2 < 2 * E.length) (hR : c.2.length ≤ 2 * E.length)
    (hr : ∀ r ∈ c.2, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ 2 * E.length ∧ ∀ v ∈ r.2.2, v < n) :
    (bitEncode c).length ≤ (Polynomial.C 400 * (Polynomial.X + 1) ^ 3).eval x.length := by
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨p, q, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : n.size ≤ p.length + 1 := by
    rw [← Option.some.inj hp]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le p
  set L := (delimit p ++ q).length
  have hpL : p.length + 1 ≤ L := by simp only [L, List.length_append, length_delimit]; omega
  have hEL : E.length ≤ L := hE
  have sz : ∀ a : ℕ, a ≤ n → a.size ≤ L := fun a ha => (Nat.size_le_size ha).trans (by omega)
  have hrow : ∀ r ∈ c.2, (bitEncode r).length ≤ 4 * L + 3 + 2 * L * (2 * L + 1) := by
    intro r hr'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hr r hr'
    have hl := list_nat_encode_length_le r.2.2 L fun v hv => sz v (h₄ v hv).le
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := sz _ h₁.le
    have := sz _ h₂
    have : r.2.2.length * (2 * L + 1) ≤ 2 * L * (2 * L + 1) :=
      Nat.mul_le_mul_right _ (h₃.trans (by omega))
    omega
  have h₁ := GraphColoring.Verification.witness_length_le c.1 (2 * E.length) hcb
  have h₂ := length_encode_list_le c.2 hrow
  rw [hc₁] at h₁
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h₃ : c.2.length * (2 * (4 * L + 3 + 2 * L * (2 * L + 1)) + 1) ≤
      2 * L * (2 * (4 * L + 3 + 2 * L * (2 * L + 1)) + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **TREEWIDTH OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
theorem treewidthBipartite_mem_NP :
    treewidthBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  dsimp only [treewidthBipartiteDec]
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [hx, verify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    obtain ⟨hN, hx'⟩ := decode_pair_fields hx
    obtain ⟨hE, hK⟩ := decode_pair_fields hx'
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hc₁, hcb, hR, hr⟩ := complete hw hf
      obtain ⟨C, R⟩ := c
      obtain ⟨hC, hRw⟩ := decode_pair_fields (bitDecode_bitEncode (C, R))
      refine ⟨bitEncode (C, R), cert_short hx hc₁ hcb hR hr, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        checkFields_eq hN hE hK hC hRw, hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, R⟩ := c
        obtain ⟨hC, hRw⟩ := decode_pair_fields hw
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and,
          checkFields_eq hN hE hK hC hRw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
