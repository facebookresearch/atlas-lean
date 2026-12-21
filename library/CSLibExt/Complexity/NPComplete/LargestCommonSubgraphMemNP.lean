/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LargestCommonSubgraphDefs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype

/-!
# LARGEST COMMON SUBGRAPH belongs to NP

The vertex counts are binary: even writing a permutation of the vertices can be too expensive.
Instead the certificate selects edges of the first graph and lists the images of their endpoints.
Pairwise agreement in both directions lets us extend this partial correspondence to a permutation
when the two vertex counts agree. Isolated vertices therefore cost no certificate space.

The verifier compares decoded values, not raw bit strings. In particular the edge-list checks
from BANKS WINNER detect duplicates even if one endpoint has two different encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (arcRaw arcRaw_eq polyArcRaw nodupRaw nodupRaw_pair polyNodupRaw)
open ConjunctiveBooleanQuery (length_encode_pairs_le)
open MinimumEquivalentDigraph (size_decodeNat_le arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := Pairs × Pairs

private def Valid (n : ℕ) (E : Pairs) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

-- The list has exactly one representative of each unordered edge.
private theorem edgeCount {n : ℕ} {E : Pairs} (h : Valid n E) :
    (edgeGraph n E).edgeSet.ncard = E.length := by
  let f : ∀ e ∈ (↑E.toFinset : Set (ℕ × ℕ)), Sym2 (Fin n) := fun e he =>
    s(⟨e.1, (h.2 e (List.mem_toFinset.mp he)).1⟩, ⟨e.2, (h.2 e (List.mem_toFinset.mp he)).2.1⟩)
  have hc : (↑E.toFinset : Set (ℕ × ℕ)).ncard = E.length := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1]
  refine (Set.ncard_congr (t := (edgeGraph n E).edgeSet) f ?_ ?_ ?_).symm.trans hc
  · intro e he
    have hm := List.mem_toFinset.mp he
    exact ⟨fun eq => (h.2 e hm).2.2.1 (congrArg Fin.val eq), Or.inl hm⟩
  · intro a b ha hb hab
    rcases Sym2.eq_iff.mp hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Prod.ext (congrArg Fin.val hx) (congrArg Fin.val hy)
    · have eq : (a.2, a.1) = b := Prod.ext (congrArg Fin.val hy) (congrArg Fin.val hx)
      exact ((h.2 a (List.mem_toFinset.mp ha)).2.2.2 (eq.symm ▸ List.mem_toFinset.mp hb)).elim
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      change (edgeGraph n E).Adj x y at he
      rcases he with ⟨-, hm | hm⟩
      · exact ⟨(x.val, y.val), List.mem_toFinset.mpr hm, rfl⟩
      · exact ⟨(y.val, x.val), List.mem_toFinset.mpr hm, Sym2.eq_swap⟩

private def Consistent (R : Pairs) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, (a.1 = b.1 ↔ a.2 = b.2)

-- Only pairs of actual vertices are needed, even for a certificate with irrelevant entries.
private theorem extendPairs {R : Pairs} (n : ℕ) (hr : Consistent R) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v : Fin n, (u.val, v.val) ∈ R → σ u = v := by
  let D := {p : Fin n × Fin n // (p.1.val, p.2.val) ∈ R}
  have h (a b : D) : a.val.1 = b.val.1 ↔ a.val.2 = b.val.2 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    exact hr _ a.property _ b.property
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : D => a.val.1)
    (fun a => a.val.2) (fun a b he => Subtype.ext (Prod.ext he ((h a b).mp he)))
    (fun a b he => Subtype.ext (Prod.ext ((h a b).mpr he) he))
  exact ⟨σ, fun u v huv => hσ ⟨(u, v), huv⟩⟩

private def Matches (R : Pairs) (e d : ℕ × ℕ) : Prop :=
  ((e.1, d.1) ∈ R ∧ (e.2, d.2) ∈ R) ∨ ((e.1, d.2) ∈ R ∧ (e.2, d.1) ∈ R)

private def Accept (i : LargestCommonSubgraphInstance) (T : Certificate) : Prop :=
  WellFormed i ∧ i.1 = i.2.2.1 ∧ Valid i.1 T.1 ∧ i.2.2.2.2 ≤ T.1.length ∧
    Consistent T.2 ∧ ∀ e ∈ T.1, e ∈ i.2.1 ∧ ∃ d ∈ i.2.2.2.1, Matches T.2 e d

private theorem sound {i : LargestCommonSubgraphInstance} {T : Certificate} (h : Accept i T) :
    WellFormed i ∧ LargestCommonSubgraphFeasible i := by
  obtain ⟨n, E, m, F, k⟩ := i
  obtain ⟨S, R⟩ := T
  dsimp only [Accept] at h
  obtain ⟨hw, rfl, hs, hk, hr, hedges⟩ := h
  obtain ⟨σ, hσ⟩ := extendPairs n hr
  have he {x y : Fin n} (a : (x.val, y.val) ∈ S) :
      (x.val, y.val) ∈ E ∧ (edgeGraph n F).Adj (σ x) (σ y) := by
    obtain ⟨hE, ⟨u, v⟩, hd, hun⟩ := hedges _ a
    obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 _ hd
    let p : Fin n := ⟨u, hu⟩
    let q : Fin n := ⟨v, hv⟩
    have hpq : (edgeGraph n F).Adj p q := ⟨fun e => hne (congrArg Fin.val e), Or.inl hd⟩
    refine ⟨hE, ?_⟩
    rcases hun with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rwa [hσ x p hx, hσ y q hy]
    · rw [hσ x q hx, hσ y p hy]
      exact hpq.symm
  let G := edgeGraph n S
  refine ⟨hw, G, G.map σ.toEmbedding, ?_, ?_, ?_, hk.trans (edgeCount hs).ge,
    ⟨SimpleGraph.Iso.map σ G⟩⟩
  · intro x y hxy
    rcases hxy with ⟨hne, a | a⟩
    · exact ⟨hne, Or.inl (he a).1⟩
    · exact ⟨hne, Or.inr (he a).1⟩
  · intro x y hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
    rcases huv with ⟨-, a | a⟩
    · exact (he a).2
    · exact (he a).2.symm
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ σ.toEmbedding.sym2Map.injective]

-- Select the representatives in the original orientation; the graph itself is undirected.
private theorem selectEdges {n : ℕ} {E : Pairs} (h : Valid n E) {G : SimpleGraph (Fin n)}
    (hg : G ≤ edgeGraph n E) : ∃ S : Pairs, Valid n S ∧ S ⊆ E ∧ edgeGraph n S = G := by
  classical
  let P (e : ℕ × ℕ) := ∃ x y : Fin n, e = (x.val, y.val) ∧ G.Adj x y
  let S := E.filter (fun e => decide (P e))
  have mem (e) : e ∈ S ↔ e ∈ E ∧ P e := by simp [S]
  have hsub : S ⊆ E := fun e he => ((mem e).mp he).1
  refine ⟨S, ⟨h.1.filter _, ?_⟩, hsub, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hc, hd⟩ := h.2 _ (hsub he)
    exact ⟨ha, hb, hc, fun hm => hd (hsub hm)⟩
  · have hdir (x y : Fin n) (he : (x.val, y.val) ∈ S) : G.Adj x y := by
      obtain ⟨u, v, huv, ha⟩ := ((mem _).mp he).2
      rwa [Fin.ext (Prod.mk.inj huv).1, Fin.ext (Prod.mk.inj huv).2]
    ext x y
    constructor
    · rintro ⟨-, he | he⟩
      · exact hdir x y he
      · exact (hdir y x he).symm
    · intro hxy
      rcases hg hxy with ⟨hne, he | he⟩
      · exact ⟨hne, Or.inl ((mem _).mpr ⟨he, x, y, rfl, hxy⟩)⟩
      · exact ⟨hne, Or.inr ((mem _).mpr ⟨he, y, x, rfl, hxy.symm⟩)⟩

private theorem short {n k : ℕ} {E F S R : Pairs} {x : List Bool}
    (hx : bitDecode x = some (n, E, n, F, k)) (hs : Valid n S) (hlen : S.length ≤ E.length)
    (hr : ∀ a ∈ R, a.1 < n ∧ a.2 < n) (hl : R.length ≤ 2 * E.length) :
    (bitEncode (S, R)).length ≤ 37 * (x.length + 1) ^ 2 := by
  have hE := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    rw [← he, List.length_append, length_delimit]
    have := size_decodeNat_le p
    omega
  have bound (L : Pairs) (h : ∀ a ∈ L, a.1 < n ∧ a.2 < n) :
      (bitEncode L).length ≤ L.length * (9 * (x.length + 1)) := by
    refine (length_encode_pairs_le L n.size n.size fun a ha =>
      ⟨Nat.size_le_size (h a ha).1.le, Nat.size_le_size (h a ha).2.le⟩).trans ?_
    exact Nat.mul_le_mul_left _ (by omega)
  have hS := (bound S fun a ha => ⟨(hs.2 a ha).1, (hs.2 a ha).2.1⟩).trans
    (Nat.mul_le_mul_right _ (hlen.trans hE))
  have hR := (bound R hr).trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE)))
  change (delimit (bitEncode S) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

private theorem complete {i : LargestCommonSubgraphInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : LargestCommonSubgraphFeasible i) :
    ∃ T : Certificate, (bitEncode T).length ≤ 37 * (x.length + 1) ^ 2 ∧ Accept i T := by
  obtain ⟨n, E, m, F, k⟩ := i
  dsimp only [LargestCommonSubgraphFeasible, GraphG, GraphH] at hf
  obtain ⟨G, H, hg, hh, -, hk, ⟨σ⟩⟩ := hf
  have hnm : n = m := by simpa using Fintype.card_congr σ.toEquiv
  subst m
  obtain ⟨S, hs, hsub, heq⟩ := selectEdges hw.1 hg
  have hlen : S.length ≤ E.length := (List.subperm_of_subset hs.1 hsub).length_le
  let V := S.map Prod.fst ++ S.map Prod.snd
  have hv : ∀ a ∈ V, a < n := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hs.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hs.2 e he).2.1
  let R := V.attach.map fun a => (a.val, (σ ⟨a.val, hv _ a.property⟩).val)
  have rep : ∀ a ∈ R, ∃ u : Fin n, a = (u.val, (σ u).val) := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨b.val, hv _ b.property⟩, rfl⟩
  have entry (u : Fin n) (hu : u.val ∈ V) : (u.val, (σ u).val) ∈ R :=
    List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_attach _ _, rfl⟩
  refine ⟨(S, R), short hx hs hlen ?_ ?_, hw, rfl, hs, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, rfl⟩ := rep a ha
    exact ⟨u.isLt, (σ u).isLt⟩
  · simp only [R, List.length_map, List.length_attach, V, List.length_append]
    omega
  · rw [← heq, edgeCount hs] at hk
    exact hk
  · intro a ha b hb
    obtain ⟨u, rfl⟩ := rep a ha
    obtain ⟨v, rfl⟩ := rep b hb
    exact (Fin.ext_iff.symm.trans σ.injective.eq_iff.symm).trans Fin.ext_iff
  · intro e he
    let u : Fin n := ⟨e.1, (hs.2 e he).1⟩
    let v : Fin n := ⟨e.2, (hs.2 e he).2.1⟩
    have hu := entry u (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have hv' := entry v (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have ha : G.Adj u v := by
      rw [← heq]
      exact ⟨fun eq => (hs.2 _ he).2.2.1 (congrArg Fin.val eq), Or.inl he⟩
    refine ⟨hsub he, ?_⟩
    rcases hh (σ.map_adj_iff.mpr ha) with ⟨-, hd | hd⟩
    · exact ⟨_, hd, Or.inl ⟨hu, hv'⟩⟩
    · exact ⟨_, hd, Or.inr ⟨hu, hv'⟩⟩

/-! ### Verification on the original encodings -/

private def agree (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ==
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def consistentRaw (R : List Bool) : Bool := allF (fun r a => allF agree a r) R R

-- The context packs the relation and the selected edge; `d` is a candidate image edge.
private def matchRaw (c d : List Bool) : Bool :=
  let R := firstFrame c
  let a := firstFrame (afterFrame c)
  let b := afterFrame (afterFrame c)
  let u := firstFrame d
  let v := afterFrame d
  (arcRaw R a u && arcRaw R b v) || (arcRaw R a v && arcRaw R b u)

private def selectedRaw (c e : List Bool) : Bool :=
  arcRaw (firstFrame c) (firstFrame e) (afterFrame e) &&
    anyF matchRaw (delimit (afterFrame (afterFrame c)) ++ e) (firstFrame (afterFrame c))

-- In addition to distinct, loop-free arcs, an undirected edge list forbids reversed copies.
private def noReverse (E e : List Bool) : Bool := !arcRaw E (afterFrame e) (firstFrame e)

private def simpleEdgesRaw (N E : List Bool) : Bool :=
  nodupRaw false E && allF arcOkRaw N E && allF noReverse E E

private theorem simpleEdgesRaw_iff {N r : List Bool} {E : Pairs} (h : bitDecode r = some E) :
    simpleEdgesRaw N r = true ↔ Valid (decodeNat N) E := by
  have ha : allF arcOkRaw N r = E.all (arcOk (decodeNat N)) :=
    allF_decode h fun _ _ he => arcOkRaw_eq N he
  have hb : allF noReverse r r = E.all fun e => !E.contains (e.2, e.1) := by
    refine allF_decode h fun _ _ he => ?_
    obtain ⟨hx, hy⟩ := decode_pair_fields he
    rw [noReverse, arcRaw_eq h, Option.some.inj hx, Option.some.inj hy]
  simp [simpleEdgesRaw, nodupRaw_pair h, ha, hb, Valid, arcOk, forall_and, and_assoc]

private theorem polySimpleEdgesRaw {n e : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) : IsPolyTime fun s => simpleEdgesRaw (n s) (e s) := by
  have hr : IsPolyTime fun s => noReverse (firstFrame s) (afterFrame s) :=
    polyNotB (polyArcRaw polyFirstFrame (polyAfterFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyFirstFrame))
  exact combine Bool.and (combine Bool.and (polyNodupRaw false he) (polyAllF polyArcOkRaw hn he))
    (polyAllF hr he he)

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let M := firstFrame (afterFrame (afterFrame x))
  let F := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let K := afterFrame (afterFrame (afterFrame (afterFrame x)))
  let S := firstFrame w
  let R := afterFrame w
  simpleEdgesRaw N E && simpleEdgesRaw M F && decide (decodeNat [] < decodeNat K) &&
    decide (decodeNat N = decodeNat M) && simpleEdgesRaw N S &&
    (frameLt K S || frameCountEq K S) && consistentRaw R &&
    allF selectedRaw (delimit E ++ (delimit F ++ R)) S

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LargestCommonSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem allPairs {P : List Bool → List Bool → Bool} {c x : List Bool} {L : Pairs}
    {Q : ℕ × ℕ → Prop} (h : bitDecode x = some L)
    (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ L, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro b a hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp b a hb]

private theorem consistentRaw_iff {r : List Bool} {R : Pairs} (hr : bitDecode r = some R) :
    consistentRaw r = true ↔ Consistent R := by
  unfold consistentRaw Consistent
  refine allPairs hr fun a p ha => allPairs hr fun b q hb => ?_
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  rw [agree, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
    Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hb₁, Option.some.inj hb₂]

private theorem selectedRaw_iff {g f r s : List Bool} {E F R S : Pairs}
    (hg : bitDecode g = some E) (hf : bitDecode f = some F) (hr : bitDecode r = some R)
    (hs : bitDecode s = some S) : allF selectedRaw (delimit g ++ (delimit f ++ r)) s = true ↔
      ∀ e ∈ S, e ∈ E ∧ ∃ d ∈ F, Matches R e d := by
  classical
  refine allPairs hs fun a e ha => ?_
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  simp only [selectedRaw, firstFrame_delimit, afterFrame_delimit, arcRaw_eq hg,
    Option.some.inj ha₁, Option.some.inj ha₂, Bool.and_eq_true, List.contains_iff_mem, Prod.mk.eta]
  rw [anyF_decode (Q := fun d => decide (Matches R e d)) hf]
  · simp only [List.any_eq_true, decide_eq_true_eq]
  · intro b d hb
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [matchRaw, firstFrame_delimit, afterFrame_delimit, arcRaw_eq hr,
      Option.some.inj ha₁, Option.some.inj ha₂, Option.some.inj hb₁, Option.some.inj hb₂,
      Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Matches]

private theorem verify_iff {x w : List Bool} {i : LargestCommonSubgraphInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = true ↔ Accept i T := by
  obtain ⟨n, E, m, F, k⟩ := i
  obtain ⟨S, R⟩ := T
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hm, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hf, hk⟩ := decode_pair_fields h₃
  obtain ⟨hs, hr⟩ := decode_pair_fields hw
  have hzero : decodeNat [] = 0 := rfl
  have hle : k < S.length ∨ S.length = k ↔ k ≤ S.length := by omega
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true,
    Bool.or_eq_true, simpleEdgesRaw_iff he, simpleEdgesRaw_iff hf, simpleEdgesRaw_iff hs,
    frameLt_decode hs, frameCountEq_decode hs, consistentRaw_iff hr, selectedRaw_iff he hf hr hs,
    hzero, Option.some.inj hn, Option.some.inj hm, Option.some.inj hk, decide_eq_true_eq, hle,
    Accept, WellFormed, Valid, and_assoc]

/-! ### Polynomial time and membership -/

private theorem polySelected :
    IsPolyTime fun s => selectedRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm : IsPolyTime fun s => matchRaw (firstFrame s) (afterFrame s) := by
    have hR := hF.comp hF
    have ha := (hF.comp hA).comp hF
    have hb := (hF.comp hA).comp hA
    have hu := hA.comp hF
    have hv := hA.comp hA
    exact combine Bool.or
      (combine Bool.and (polyArcRaw hR ha hu) (polyArcRaw hR hb hv))
      (combine Bool.and (polyArcRaw hR ha hv) (polyArcRaw hR hb hu))
  exact combine Bool.and (polyArcRaw (hF.comp hF) (hA.comp hF) (hA.comp hA))
    (polyAnyF hm (polyPack ((hF.comp hA).comp hA) hA) ((hF.comp hA).comp hF))

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable LargestCommonSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)))
  have hdecode := combine Bool.and (hi _ hx) (polyDecodable_prod hp hp _ hw)
  have hn := hx.comp hF
  have he := (hx.comp hA).comp hF
  have htail := ((hx.comp hA).comp hA).comp hA
  have hm := ((hx.comp hA).comp hA).comp hF
  have hf := htail.comp hF
  have hk := htail.comp hA
  have hs := hw.comp hF
  have hr := hw.comp hA
  have hvalid := combine Bool.and (polySimpleEdgesRaw hn he) (polySimpleEdgesRaw hm hf)
  have hpos := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hk
  have hgraph := combine Bool.and (combine Bool.and hvalid hpos) (polyNatEq hn hm)
  have hsize := combine Bool.or (polyFrameLt hk hs) (polyFrameCountEq hk hs)
  have hsel := combine Bool.and (combine Bool.and hgraph (polySimpleEdgesRaw hn hs)) hsize
  have ha : IsPolyTime fun s => agree (firstFrame s) (afterFrame s) :=
    combine (fun a b : Bool => a == b) (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  have hc : IsPolyTime fun s => consistentRaw (afterFrame (unframeBits (afterFrame s))) :=
    polyAllF (P := fun r a => allF agree a r) (polyAllF ha hA hF) hr hr
  have hedge := polyAllF polySelected (polyPack he (polyPack hf hr)) hs
  have hraw := combine Bool.and hdecode (combine Bool.and (combine Bool.and hsel hc) hedge)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hraw ?_
  rintro ⟨x, w⟩
  have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkRaw]

/-- **LARGEST COMMON SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem largestCommonSubgraph_mem_NP :
    largestCommonSubgraphDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 37 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LargestCommonSubgraphInstance) x with
  | none => simp [largestCommonSubgraphDec, hx, verify]
  | some i =>
    simp only [largestCommonSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨T, hlen, ha⟩ := complete hx hw hf
      exact ⟨bitEncode T, by simpa using hlen, (verify_iff hx (bitDecode_bitEncode _)).mpr ha⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph
