/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# PARTITION INTO CLIQUES on dually chordal graphs belongs to NP

This module proves `partitionIntoCliquesDuallyChordal_mem_NP`. The verifier and its proofs are
derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open IndependentSetDuallyChordal (DuallyChordal)
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (ok)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The partition into cliques -/

-- The block part of the certificate: a list `R` of links `(v, r)`, each an edge sending a vertex
-- `v` to the representative `r` of its block, and its length `D`. A vertex with no link is the
-- representative of its block; isolated vertices never appear. There are `n - D = K` blocks.
private abbrev Pairs := List (ℕ × ℕ)

-- `u` and `v` are joined by an edge of `E`, in either orientation.
private def joined (E : Pairs) (u v : ℕ) : Bool := decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

-- A representative is never linked away, a vertex has one link, and two vertices linked to the
-- same representative are joined.
private def linkOk (E : Pairs) (e f : ℕ × ℕ) : Bool :=
  !decide (e.1 = f.2) && (!decide (e.1 = f.1) || decide (e.2 = f.2)) &&
    (!decide (e.2 = f.2) || decide (e.1 = f.1) || joined E e.1 f.1)

private def linksOk (n K D : ℕ) (E R : Pairs) : Bool :=
  decide R.Nodup && decide (R.length = D) && decide (K + D = n) &&
    R.all (fun e => joined E e.1 e.2) && R.all fun e => R.all (linkOk E e)

private theorem joined_iff {E : Pairs} {u v : ℕ} :
    joined E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [joined]

private theorem adj_iff {n : ℕ} {E : Pairs} {u v : Fin n} :
    (edgeGraph n E).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj]

private theorem linkOk_iff {E : Pairs} {e f : ℕ × ℕ} :
    linkOk E e f = true ↔ e.1 ≠ f.2 ∧ (e.1 = f.1 → e.2 = f.2) ∧
      (e.2 = f.2 → e.1 = f.1 ∨ (e.1, f.1) ∈ E ∨ (f.1, e.1) ∈ E) := by
  simp only [linkOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, decide_eq_true_eq, joined_iff]
  tauto

private theorem links_sound {n K D : ℕ} {E R : Pairs}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (h : linksOk n K D E R = true) :
    PartitionIntoCliquesFeasible (n, E, K) := by
  classical
  simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, hlen⟩, hsum⟩, hedge⟩, hlink⟩ := h
  have lk := fun e he f hf => linkOk_iff.mp (hlink e he f hf)
  have eb : ∀ e ∈ R, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he => by
    rcases joined_iff.mp (hedge e he) with h | h
    · exact hE _ h
    · exact ⟨(hE _ h).2.1, (hE _ h).1, (hE _ h).2.2.symm⟩
  -- The linked vertices are distinct, so `n - D = K` vertices are representatives.
  have hL : (R.map Prod.fst).Nodup :=
    hnd.map_on fun e he f hf h => Prod.ext h ((lk e he f hf).2.1 h)
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∉ R.map Prod.fst
  have hS : S.card = K := by
    have hsub : (R.map Prod.fst).toFinset ⊆ Finset.range n := fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_range.mpr (eb e he).1
    have hc : (Finset.univ.filter fun v : Fin n => v.val ∈ R.map Prod.fst).card =
        (R.map Prod.fst).toFinset.card := by
      refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Fin.ext h)
        (fun v hv => ?_)
      · exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      · exact ⟨⟨v, Finset.mem_range.mp (hsub hv)⟩, by simpa using List.mem_toFinset.mp hv, rfl⟩
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) fun v : Fin n => v.val ∈ R.map Prod.fst
    rw [hc, List.toFinset_card_of_nodup hL, List.length_map, hlen, Finset.card_univ,
      Fintype.card_fin] at this
    simp only [S]
    omega
  -- The representative of a vertex.
  let rep (v : Fin n) : Fin n :=
    if h : ∃ e ∈ R, e.1 = v.val then
      ⟨(Classical.choose h).2, (eb _ (Classical.choose_spec h).1).2.1⟩
    else v
  have rep_link {v : Fin n} {e : ℕ × ℕ} (he : e ∈ R) (hv : e.1 = v.val) : (rep v).val = e.2 := by
    have h : ∃ e ∈ R, e.1 = v.val := ⟨e, he, hv⟩
    simp only [rep, h, dite_true]
    have hs := Classical.choose_spec h
    exact (lk _ hs.1 _ he).2.1 (hs.2.trans hv.symm)
  have rep_self {v : Fin n} (hv : v.val ∉ R.map Prod.fst) : rep v = v := by
    have h : ¬∃ e ∈ R, e.1 = v.val := fun ⟨e, he, h⟩ => hv (List.mem_map.mpr ⟨e, he, h⟩)
    simp only [rep, h, dite_false]
  have rep_mem (v : Fin n) : rep v ∈ S := by
    by_cases hv : v.val ∈ R.map Prod.fst
    · obtain ⟨e, he, hev⟩ := List.mem_map.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
      obtain ⟨f, hf, hfe⟩ := List.mem_map.mp h
      exact (lk f hf e he).1 (hfe.trans (rep_link he hev))
    · rw [rep_self hv]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  let iso := S.orderIsoOfFin hS
  let c (v : Fin n) : Fin K := iso.symm ⟨rep v, rep_mem v⟩
  refine ⟨K, le_rfl, c, fun j u hu v hv huv => ?_⟩
  have hrep : rep u = rep v := by
    have h : c u = c v := hu.trans hv.symm
    simpa [c] using congrArg Subtype.val (iso.symm.injective h)
  refine adj_iff.mpr ⟨huv, ?_⟩
  by_cases hu' : u.val ∈ R.map Prod.fst <;> by_cases hv' : v.val ∈ R.map Prod.fst
  · obtain ⟨e, he, heu⟩ := List.mem_map.mp hu'
    obtain ⟨f, hf, hfv⟩ := List.mem_map.mp hv'
    have h2 : e.2 = f.2 := (rep_link he heu).symm.trans ((congrArg Fin.val hrep).trans
      (rep_link hf hfv))
    rcases (lk e he f hf).2.2 h2 with h | h
    · exact absurd (Fin.ext (heu.symm.trans (h.trans hfv))) huv
    · rw [← heu, ← hfv]
      exact h
  · obtain ⟨e, he, heu⟩ := List.mem_map.mp hu'
    have : e.2 = v.val := (rep_link he heu).symm.trans (by rw [hrep, rep_self hv'])
    rw [← heu, ← this]
    exact joined_iff.mp (hedge e he)
  · obtain ⟨f, hf, hfv⟩ := List.mem_map.mp hv'
    have : f.2 = u.val := (rep_link hf hfv).symm.trans (by rw [← hrep, rep_self hu'])
    rw [← hfv, ← this]
    exact (joined_iff.mp (hedge f hf)).symm
  · exact absurd (by rw [← rep_self hu', ← rep_self hv', hrep]) huv

private theorem links_complete {n K : ℕ} {E : Pairs} (hK : 0 < K ∧ K ≤ n)
    (hf : PartitionIntoCliquesFeasible (n, E, K)) :
    ∃ R : Pairs, linksOk n K (n - K) E R = true := by
  classical
  obtain ⟨k, hk, c, hc⟩ := hf
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r : Fin k → Fin n := Function.invFun c
  have hrc (u : Fin n) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  -- The non-representatives: vertices that are not the chosen vertex of their block.
  have hk' : k ≤ K := hk
  let NR : Finset (Fin n) := Finset.univ.filter fun u => ¬r (c u) = u
  have hNR : n - K ≤ NR.card := by
    have hreps : (Finset.univ.filter fun u : Fin n => r (c u) = u).card ≤ K := by
      refine (Finset.card_le_card_of_injOn c (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        fun u hu v hv h => ?_).trans (by simpa using hk')
      rw [← (Finset.mem_filter.mp hu).2, ← (Finset.mem_filter.mp hv).2, h]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) fun u : Fin n => r (c u) = u
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [NR]
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.le_card_iff_exists_subset_card.mp hNR
  let link (u : Fin n) : ℕ × ℕ := (u.val, (r (c u)).val)
  have hTnr {u : Fin n} (hu : u ∈ T) : r (c u) ≠ u := (Finset.mem_filter.mp (hT hu)).2
  have adj (u v : Fin n) (h : c u = c v) (hne : u ≠ v) : (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E :=
    (adj_iff.mp (hc (c v) h rfl hne)).2
  refine ⟨T.toList.map link, ?_⟩
  simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, by omega⟩, fun e he => ?_⟩, fun e he f hf => ?_⟩
  · exact T.nodup_toList.map fun u v h => Fin.ext (congrArg Prod.fst h)
  · rw [List.length_map, Finset.length_toList, hTc]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    exact joined_iff.mpr (adj u _ (hrc u).symm (hTnr (Finset.mem_toList.mp hu)).symm)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    have hu' := hTnr (Finset.mem_toList.mp hu)
    refine linkOk_iff.mpr ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have huv : u = r (c v) := Fin.ext h
      apply hu'
      rw [show c u = c v by rw [huv, hrc], ← huv]
    · rw [show u = v from Fin.ext h]
    · have hcv : c u = c v := by
        rw [← hrc u, ← hrc v, show r (c u) = r (c v) from Fin.ext h]
      by_cases huv : u = v
      · exact .inl (congrArg Fin.val huv)
      · exact .inr (adj u v hcv huv)

-- Two links sharing a vertex are distinct edges of `E`, so there are at most `|E|` links.
private theorem links_length_le {n K D : ℕ} {E R : Pairs} (h : linksOk n K D E R = true) :
    R.length ≤ E.length := by
  classical
  simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, -⟩, -⟩, hedge⟩, hlink⟩ := h
  have lk := fun e he f hf => linkOk_iff.mp (hlink e he f hf)
  let f (e : ℕ × ℕ) : ℕ × ℕ := if (e.1, e.2) ∈ E then e else (e.2, e.1)
  have hf (e) (he : e ∈ R) : f e ∈ E := by
    simp only [f]
    split_ifs with h
    · exact h
    · exact (joined_iff.mp (hedge e he)).resolve_left h
  have hinj : Set.InjOn f {e | e ∈ R} := by
    intro e he g hg hfg
    have le := lk e he g hg
    have lg := lk g hg e he
    simp only [f] at hfg
    split_ifs at hfg
    · exact hfg
    · exact absurd (congrArg Prod.fst hfg) le.1
    · exact absurd (congrArg Prod.snd hfg) le.1
    · exact Prod.ext (congrArg Prod.snd hfg) (congrArg Prod.fst hfg)
  calc R.length = R.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ E.toFinset.card := Finset.card_le_card_of_injOn f
        (fun e he => List.mem_toFinset.mpr (hf e (List.mem_toFinset.mp he)))
        (fun e he g hg h => hinj (List.mem_toFinset.mp he) (List.mem_toFinset.mp hg) h)
    _ ≤ E.length := List.toFinset_card_le _

/-! ### The check on decoded certificates -/

-- Certificate: `(C, D, R, O)`: a GRAPH COLORING certificate `C` for `(n, E, n)` (the edge list
-- is simple), the links `R` with their number `D`, and the rows `O` of a maximum neighbourhood
-- ordering of the vertices on an edge (`DuallyChordalRaw.OrderingOK`).
private abbrev Cert := Pairs × ℕ × Pairs × List DuallyChordalRaw.Row

private def Check (i : PartitionIntoCliquesInstance) (c : Cert) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧ 0 < i.2.2 ∧ linksOk i.1 i.2.2 c.2.1 i.2.1 c.2.2.1 = true ∧
    DuallyChordalRaw.OrderingOK i.1 i.2.1 c.2.2.2

private theorem sound {i : PartitionIntoCliquesInstance} {c : Cert} (h : Check i c) :
    WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, D, R, O⟩ := c
  obtain ⟨hC, hK, hL, hO⟩ := h
  have hE := (GraphColoring.Verification.sound hC).1
  have hsum : K + D = n := by
    simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact hL.1.1.2
  have hKn : K ≤ n := by omega
  exact ⟨⟨⟨⟨hE.1, hE.2⟩, hK, hKn⟩, DuallyChordalRaw.duallyChordal_of_orderingOK
    ⟨hE.1, hE.2⟩ hO⟩, links_sound (fun e he => ⟨(hE.2 e he).1, (hE.2 e he).2.1,
    (hE.2 e he).2.2.1⟩) hL⟩

private theorem complete {i : PartitionIntoCliquesInstance} (hw : WellFormed i)
    (hf : PartitionIntoCliquesFeasible i) :
    ∃ c : Cert, Check i c ∧
      c.1.length = i.2.1.length ∧ (∀ y ∈ c.1, y.1 < 2 * i.2.1.length ∧ y.2 < 2 * i.2.1.length) ∧
      c.2.1 ≤ i.2.1.length ∧ c.2.2.1.length ≤ i.2.1.length ∧
      (∀ e ∈ c.2.2.1, e.1 < i.1 ∧ e.2 < i.1) ∧ c.2.2.2.length ≤ 2 * i.2.1.length ∧
      ∀ r ∈ c.2.2.2, r.1 < i.1 ∧ r.2.1 < i.1 ∧ r.2.2.1 < i.1 ∧ r.2.2.2 < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hE, hK0, hKn⟩, hdc⟩ := hw
  have hgw : GraphColoring.WellFormed (n, E, n) := hE
  have hgc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨C, hC, hCl, hCb⟩ := GraphColoring.Verification.complete hgw hgc
  obtain ⟨R, hR⟩ := links_complete ⟨hK0, hKn⟩ hf
  obtain ⟨O, hO, hOl, hOb⟩ := DuallyChordalRaw.exists_orderingOK hE hdc
  have hRl := links_length_le hR
  have hRd : R.length = n - K := by
    simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq] at hR
    exact hR.1.1.1.2
  have hRb : ∀ e ∈ R, e.1 < n ∧ e.2 < n := by
    simp only [linksOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hR
    intro e he
    rcases joined_iff.mp (hR.1.2 e he) with h | h
    · exact ⟨(hE.2 _ h).1, (hE.2 _ h).2.1⟩
    · exact ⟨(hE.2 _ h).2.1, (hE.2 _ h).1⟩
  exact ⟨(C, n - K, R, O), ⟨hC, hK0, hR, hO⟩, hCl, hCb, hRd ▸ hRl, hRl, hRb, hOl, hOb⟩

/-! ### The check on raw bit strings -/

private abbrev Bits := List Bool

-- `u` and `v` are joined by an edge of the raw list `E`, in either orientation.
private def joinedR (E u v : Bits) : Bool :=
  MaximumLeafSpanningTree.inListRaw E (delimit u ++ v) ||
    MaximumLeafSpanningTree.inListRaw E (delimit v ++ u)

private def edgeR (E e : Bits) : Bool := joinedR E (firstFrame e) (afterFrame e)

-- `linkOk`, read on the context `delimit E ++ e` and the link `f`.
private def linkOkR (c f : Bits) : Bool :=
  let E := firstFrame c
  let e := afterFrame c
  !decide (decodeNat (firstFrame e) = decodeNat (afterFrame f)) &&
    (!decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) ||
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))) &&
    (!decide (decodeNat (afterFrame e) = decodeNat (afterFrame f)) ||
      decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) ||
      joinedR E (firstFrame e) (firstFrame f))

-- All links against the link `e`, read on the context `delimit E ++ R`.
private def rowR (c e : Bits) : Bool := allF linkOkR (delimit (firstFrame c) ++ e) (afterFrame c)

private def linksRaw (N K D E R : Bits) : Bool :=
  BanksWinner.nodupRaw false R && frameCountEq D R &&
    decide (decodeNat K + decodeNat D = decodeNat N) && allF edgeR E R &&
    allF rowR (delimit E ++ R) R

private def checkFields (N E K C D R O : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    decide (0 < decodeNat K) && linksRaw N K D E R && DuallyChordalRaw.orderingRaw N E O

private def checkRaw (x w : Bits) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded check -/

private theorem nat_of {p : Bits} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a := Option.some.inj h

private theorem pair_fields {w : Bits} {p : ℕ × ℕ} (h : bitDecode w = some p) :
    decodeNat (firstFrame w) = p.1 ∧ decodeNat (afterFrame w) = p.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of h₁, nat_of h₂⟩

-- Any two bit strings decode as the pair of their natural numbers.
private theorem decode_ctx (u v : Bits) :
    bitDecode (α := ℕ × ℕ) (delimit u ++ v) = some (decodeNat u, decodeNat v) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some]
  rfl

private theorem joinedR_eq {Ew u v : Bits} {E : Pairs} (hE : bitDecode Ew = some E) :
    joinedR Ew u v = joined E (decodeNat u) (decodeNat v) := by
  unfold joinedR joined MaximumLeafSpanningTree.inListRaw
  rw [anyF_decode (Q := fun e => decide ((decodeNat u, decodeNat v) = e)) hE fun ew e he =>
      MaximumLeafSpanningTree.pairEqRaw_eq (decode_ctx u v) he,
    anyF_decode (Q := fun e => decide ((decodeNat v, decodeNat u) = e)) hE fun ew e he =>
      MaximumLeafSpanningTree.pairEqRaw_eq (decode_ctx v u) he]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact or_congr ⟨fun ⟨e, he, h⟩ => h ▸ he, fun h => ⟨_, h, rfl⟩⟩
    ⟨fun ⟨e, he, h⟩ => h ▸ he, fun h => ⟨_, h, rfl⟩⟩

private theorem linksRaw_eq {N Kw Dw Ew Rw : Bits} {n K D : ℕ} {E R : Pairs}
    (hN : bitDecode (α := ℕ) N = some n) (hK : bitDecode (α := ℕ) Kw = some K)
    (hD : bitDecode (α := ℕ) Dw = some D) (hE : bitDecode Ew = some E)
    (hR : bitDecode Rw = some R) : linksRaw N Kw Dw Ew Rw = linksOk n K D E R := by
  have h1 : allF edgeR Ew Rw = R.all fun e => joined E e.1 e.2 := by
    refine allF_decode hR fun ew e he => ?_
    simp only [edgeR, joinedR_eq hE, (pair_fields he).1, (pair_fields he).2]
  have h2 : allF rowR (delimit Ew ++ Rw) Rw = R.all fun e => R.all (linkOk E e) := by
    refine allF_decode hR fun ew e he => ?_
    simp only [rowR, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hR fun fw f hf => ?_
    simp only [linkOkR, firstFrame_delimit, afterFrame_delimit, joinedR_eq hE,
      (pair_fields he).1, (pair_fields he).2, (pair_fields hf).1, (pair_fields hf).2, linkOk]
  simp only [linksRaw, linksOk, BanksWinner.nodupRaw_pair hR, frameCountEq_decode hR, nat_of hN,
    nat_of hK, nat_of hD, h1, h2]

private theorem checkRaw_iff {x w : Bits} {i : PartitionIntoCliquesInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = true ↔ Check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, D, R, O⟩ := c
  obtain ⟨hN, hx'⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx'
  obtain ⟨hC, hw'⟩ := decode_pair_fields hw
  obtain ⟨hD, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hR, hO⟩ := decode_pair_fields hw''
  simp only [checkRaw, checkFields, MaximumLeafSpanningTree.gcCheck_eq hN hE hC,
    linksRaw_eq hN hK hD hE hR, Bool.and_eq_true, decide_eq_true_eq, nat_of hK,
    DuallyChordalRaw.orderingRaw_iff hE hO, nat_of hN, Check, and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyJoined {E u v : Bits → Bits} (hE : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => joinedR (E s) (u s) (v s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have hpe : IsPolyTime fun s => MaximumLeafSpanningTree.pairEqRaw (firstFrame s)
      (afterFrame s) :=
    combine Bool.and (polyNatEq (ff.comp ff) (af.comp ff)) (polyNatEq (ff.comp af) (af.comp af))
  exact combine Bool.or (polyAnyF hpe (polyPack hu hv) hE) (polyAnyF hpe (polyPack hv hu) hE)

private theorem polyCheckFields {N E K C D R O : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hD : IsPolyTime D)
    (hR : IsPolyTime R) (hO : IsPolyTime O) :
    IsPolyTime fun s => checkFields (N s) (E s) (K s) (C s) (D s) (R s) (O s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have dl := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have cst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hedge : IsPolyTime fun s => edgeR (firstFrame s) (afterFrame s) :=
    polyJoined ff (af.comp ff) (af.comp af)
  -- In `linkOkR c f` the context is `c = delimit E ++ e`.
  have cE := ff.comp ff
  have ce := ff.comp af
  have hlink : IsPolyTime fun s => linkOkR (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyNotB (polyNatEq (ce.comp ff) (af.comp af)))
      (combine Bool.or (polyNotB (polyNatEq (ce.comp ff) (af.comp ff)))
        (polyNatEq (ce.comp af) (af.comp af))))
      (combine Bool.or (combine Bool.or (polyNotB (polyNatEq (ce.comp af) (af.comp af)))
        (polyNatEq (ce.comp ff) (af.comp ff))) (polyJoined cE (ce.comp ff) (af.comp ff)))
  have hrow : IsPolyTime fun s => rowR (firstFrame s) (afterFrame s) :=
    polyAllF hlink (polyPack (ff.comp ff) af) (ff.comp af)
  have hlinks := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (BanksWinner.polyNodupRaw false hR) (polyFrameCountEq hD hR))
    (MaximumWeightConnectedSubgraph.polyNatAdd hK hD hN)) (polyAllF hedge hE hR))
    (polyAllF hrow (polyPack hE hR) hR)
  have g := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (app (hN.comp dl) (hE.comp dl)) hN) hC).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and g (polyNatLt (cst []) hK)) hlinks)
    (DuallyChordalRaw.polyOrderingRaw hN hE hO)

private theorem polyVerify : IsPolyTime verify := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have unf : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have inX := ff.comp unf
  have inW := af.comp unf
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dinst : PolyDecodable PartitionIntoCliquesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dpair)
      polyDecodable_nat)
  have drow : PolyDecodable DuallyChordalRaw.Row := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have dcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_list drow)))
  have raw := polyCheckFields (inX.comp ff) ((inX.comp af).comp ff) ((inX.comp af).comp af)
    (inW.comp ff) ((inW.comp af).comp ff) (((inW.comp af).comp af).comp ff)
    (((inW.comp af).comp af).comp af)
  have h := combine Bool.and (combine Bool.and (dinst _ inX) (dcert _ inW)) raw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  rcases q with ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, checkRaw]

/-! ### Certificate length and the theorem -/

private theorem cert_short {x : Bits} {n K : ℕ} {E : Pairs} (hx : bitDecode x = some (n, E, K))
    {c : Cert} (hCl : c.1.length = E.length)
    (hCb : ∀ y ∈ c.1, y.1 < 2 * E.length ∧ y.2 < 2 * E.length)
    (hD : c.2.1 ≤ E.length) (hRl : c.2.2.1.length ≤ E.length)
    (hRb : ∀ e ∈ c.2.2.1, e.1 < n ∧ e.2 < n) (hOl : c.2.2.2.length ≤ 2 * E.length)
    (hOb : ∀ r ∈ c.2.2.2, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode c).length ≤ (Polynomial.C 100 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨C, D, R, O⟩ := c
  simp only at hCl hCb hD hRl hRb hOl hOb
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨p, q, rfl, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : n.size ≤ p.length + 1 := by
    rw [← nat_of hp]
    exact MaximumWeightConnectedSubgraph.size_decodeNat_le p
  set L := (delimit p ++ q).length
  have hpL : p.length + 1 ≤ L := by simp only [L, List.length_append, length_delimit]; omega
  have hEL : E.length ≤ L := hE
  have sz : ∀ a : ℕ, a < n → (bitEncode a).length ≤ L := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha.le).trans (by omega)
  have h₁ := GraphColoring.Verification.witness_length_le C (2 * E.length) hCb
  have h₂ : (bitEncode D).length ≤ L := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hD.trans hEL)
  have h₃ := MaximumLeafSpanningTree.length_encode_list_le R (B := 3 * L + 1) fun e he => by
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    have := sz _ (hRb e he).1
    have := sz _ (hRb e he).2
    simp only [List.length_append, length_delimit]
    omega
  have h₄ := DuallyChordalRaw.length_bitEncode_rows_le hOb
  rw [hCl] at h₁
  change (delimit (bitEncode C) ++ (delimit (bitEncode D) ++
    (delimit (bitEncode R) ++ bitEncode O))).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ L * (12 * L + 3) :=
    Nat.mul_le_mul hEL (by omega)
  have b₃ : R.length * (2 * (3 * L + 1) + 1) ≤ L * (6 * L + 3) :=
    Nat.mul_le_mul (hRl.trans hEL) (by omega)
  have b₄ : O.length * (14 * n.size + 7) ≤ (2 * L) * (14 * L + 7) :=
    Nat.mul_le_mul (hOl.trans (by omega)) (by omega)
  nlinarith

/-- **PARTITION INTO CLIQUES on dually chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesDuallyChordal_mem_NP :
    partitionIntoCliquesDuallyChordalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesDuallyChordalDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [partitionIntoCliquesDuallyChordalDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := complete hw hf
      refine ⟨bitEncode c, cert_short hx h₁ h₂ h₃ h₄ h₅ h₆ h₇, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode c)).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checkRaw_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal
