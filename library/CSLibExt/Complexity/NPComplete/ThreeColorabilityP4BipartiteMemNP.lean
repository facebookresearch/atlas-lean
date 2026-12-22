/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# 3-colorability of P₄-bipartite graphs belongs to NP

In addition to the GRAPH COLORING certificate for three colors we give a list of vertices on
one side of the partition. Only endpoints need to be listed, even if the binary vertex count
is large. To find a monochromatic induced path, try two edges as its first and last edges,
in both orientations. Three missing chords and the middle edge then determine the path.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (Graph)
open GraphColoring.Verification

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### The obstruction on a pair of edges -/

private def linked (E : Edges) (a b : ℕ) : Bool := E.contains (a, b) || E.contains (b, a)

private def obstruction {α : Type} (adj : α → α → Bool) (side : α → Bool) (a b c d : α) : Bool :=
  adj b c && !adj a c && !adj b d && !adj a d &&
    (side a == side b) && (side b == side c) && (side c == side d)

private def orientations {α : Type} (p : α → α → α → α → Bool) (a b c d : α) : Bool :=
  p a b c d || p b a c d || p a b d c || p b a d c

private def conflict (E : Edges) (X : List ℕ) : Bool :=
  E.any fun e => E.any fun f =>
    orientations (obstruction (linked E) X.contains) e.1 e.2 f.1 f.2

private theorem conflict_iff (E : Edges) (X : List ℕ) : conflict E X = true ↔
    ∃ a b c d, linked E a b = true ∧ linked E c d = true ∧
      obstruction (linked E) X.contains a b c d = true := by
  simp only [conflict, List.any_eq_true, orientations, Bool.or_eq_true]
  have link {a b : ℕ} : linked E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by simp [linked]
  simp only [link]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨c, d⟩, hf, ((h | h) | h) | h⟩
    · exact ⟨a, b, c, d, .inl he, .inl hf, h⟩
    · exact ⟨b, a, c, d, .inr he, .inl hf, h⟩
    · exact ⟨a, b, d, c, .inl he, .inr hf, h⟩
    · exact ⟨b, a, d, c, .inr he, .inr hf, h⟩
  · rintro ⟨a, b, c, d, he | he, hf | hf, h⟩
    · exact ⟨(a, b), he, (c, d), hf, .inl (.inl (.inl h))⟩
    · exact ⟨(a, b), he, (d, c), hf, .inl (.inr h)⟩
    · exact ⟨(b, a), he, (c, d), hf, .inl (.inl (.inr h))⟩
    · exact ⟨(b, a), he, (d, c), hf, .inr h⟩

private theorem ends {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {a b : ℕ} (h : linked E a b = true) : a < n ∧ b < n ∧ a ≠ b := by
  simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · obtain ⟨ha, hb, hn, -⟩ := hw.2 (a, b) h
    exact ⟨ha, hb, hn⟩
  · obtain ⟨hb, ha, hn, -⟩ := hw.2 (b, a) h
    exact ⟨ha, hb, Ne.symm hn⟩

private theorem linked_iff {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    (a b : Fin n) : linked E a.val b.val = true ↔ (Graph (n, E, 3)).Adj a b := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · intro h
    exact ⟨fun he => (ends hw h).2.2 (congrArg Fin.val he), by simpa [linked] using h⟩
  · exact fun h => by simpa [linked] using h.2

-- Any embedding into a part whose vertices all have the same list membership gives a conflict.
private theorem conflict_of_path {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {X : List ℕ} {S : Set (Fin n)} (t : Bool) (hs : ∀ v ∈ S, X.contains v.val = t)
    (hp : (SimpleGraph.pathGraph 4).IsIndContained ((Graph (n, E, 3)).induce S)) :
    conflict E X = true := by
  obtain ⟨f⟩ := hp
  let v (i : Fin 4) : ℕ := (f i).val.val
  have h (i j : Fin 4) : linked E (v i) (v j) = true ↔ (SimpleGraph.pathGraph 4).Adj i j :=
    (linked_iff hw (f i).val (f j).val).trans f.map_rel_iff
  have side (i : Fin 4) : X.contains (v i) = t := hs _ (f i).property
  refine (conflict_iff E X).mpr ⟨v 0, v 1, v 2, v 3, (h 0 1).mpr (by decide),
    (h 2 3).mpr (by decide), ?_⟩
  have neg (i j : Fin 4) (hn : ¬ (SimpleGraph.pathGraph 4).Adj i j) :
      linked E (v i) (v j) = false := Bool.eq_false_iff.mpr fun e => hn ((h i j).mp e)
  simp only [obstruction, side, (h 1 2).mpr (by decide), neg 0 2 (by decide),
    neg 1 3 (by decide), neg 0 3 (by decide), beq_self_eq_true]
  rfl

private theorem partition_of_check {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {X : List ℕ} (hc : conflict E X = false) : IsP4Bipartite (Graph (n, E, 3)) := by
  refine ⟨{v | X.contains v.val = true}, ?_, ?_⟩
  · intro hp
    exact Bool.false_ne_true (hc.symm.trans (conflict_of_path hw true (fun _ hv => hv) hp))
  · intro hp
    exact Bool.false_ne_true (hc.symm.trans (conflict_of_path hw false
      (fun _ hv => Bool.eq_false_iff.mpr hv) hp))

-- The path has distinct adjacency rows. Thus reflecting adjacency already gives injectivity,
-- even though the scan did not explicitly test distinctness of its four entries.
private theorem path_in_part {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {S : Set (Fin n)} (a b c d : S) (hab : linked E a.val.val b.val.val = true)
    (hbc : linked E b.val.val c.val.val = true) (hcd : linked E c.val.val d.val.val = true)
    (hac : linked E a.val.val c.val.val = false) (hbd : linked E b.val.val d.val.val = false)
    (had : linked E a.val.val d.val.val = false) :
    (SimpleGraph.pathGraph 4).IsIndContained ((Graph (n, E, 3)).induce S) := by
  let f : Fin 4 → S := ![a, b, c, d]
  have symm (x y : ℕ) : linked E x y = linked E y x := Bool.or_comm _ _
  have diag (x : ℕ) : linked E x x = false := Bool.eq_false_iff.mpr fun h => (ends hw h).2.2 rfl
  have rel (i j : Fin 4) : ((Graph (n, E, 3)).induce S).Adj (f i) (f j) ↔
      (SimpleGraph.pathGraph 4).Adj i j := by
    rw [← show linked E (f i).val.val (f j).val.val = true ↔
      ((Graph (n, E, 3)).induce S).Adj (f i) (f j) from linked_iff hw _ _]
    fin_cases i <;> fin_cases j <;>
      simp [f, SimpleGraph.pathGraph_adj, diag, hab, hbc, hcd, hac, hbd, had,
        symm b.val.val a.val.val, symm c.val.val b.val.val, symm d.val.val c.val.val,
        symm c.val.val a.val.val, symm d.val.val b.val.val, symm d.val.val a.val.val]
  refine ⟨⟨⟨f, ?_⟩, rel _ _⟩⟩
  have rows : ∀ i j : Fin 4, (∀ k, (SimpleGraph.pathGraph 4).Adj i k ↔
      (SimpleGraph.pathGraph 4).Adj j k) → i = j := by decide
  intro i j hij
  apply rows i j
  intro k
  rw [← rel, ← rel, hij]

private theorem short_partition {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    (hp : IsP4Bipartite (Graph (n, E, 3))) :
    ∃ X : List ℕ, (bitEncode X).length ≤ 2 * E.length * (2 * n.size + 1) ∧
      conflict E X = false := by
  classical
  obtain ⟨S, hS, hT⟩ := hp
  let L := E.map Prod.fst ++ E.map Prod.snd
  let X := L.filter fun a => decide (∃ v : Fin n, v ∈ S ∧ v.val = a)
  have member (v : Fin n) (hv : v.val ∈ L) : X.contains v.val = true ↔ v ∈ S := by
    simp only [X, List.contains_iff_mem, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨w, hw, he⟩ => Fin.ext he ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  have listed {a b : ℕ} (h : linked E a b = true) : a ∈ L ∧ b ∈ L := by
    simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at h
    simp only [L, List.mem_append]
    rcases h with h | h
    · exact ⟨.inl (List.mem_map.mpr ⟨(a, b), h, rfl⟩), .inr (List.mem_map.mpr ⟨(a, b), h, rfl⟩)⟩
    · exact ⟨.inr (List.mem_map.mpr ⟨(b, a), h, rfl⟩), .inl (List.mem_map.mpr ⟨(b, a), h, rfl⟩)⟩
  refine ⟨X, ?_, Bool.eq_false_iff.mpr ?_⟩
  · have hlen : X.length ≤ 2 * E.length := by
      simpa [X, L, two_mul] using (List.length_filter_le (fun a =>
        decide (∃ v : Fin n, v ∈ S ∧ v.val = a)) L)
    refine (list_nat_encode_length_le X n.size ?_).trans (Nat.mul_le_mul_right _ hlen)
    intro a ha
    obtain ⟨v, -, rfl⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
    exact Nat.size_le_size v.isLt.le
  · intro hc
    obtain ⟨a, b, c, d, hab, hcd, h⟩ := (conflict_iff E X).mp hc
    simp only [obstruction, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hbc, hac⟩, hbd⟩, had⟩, e₁⟩, e₂⟩, e₃⟩ := h
    obtain ⟨ha, hb, -⟩ := ends hw hab
    obtain ⟨hc, hd, -⟩ := ends hw hcd
    have ma := member ⟨a, ha⟩ (listed hab).1
    have mb := member ⟨b, hb⟩ (listed hab).2
    have mc := member ⟨c, hc⟩ (listed hcd).1
    have md := member ⟨d, hd⟩ (listed hcd).2
    by_cases h : X.contains a = true
    · exact hS (path_in_part hw ⟨_, ma.mp h⟩ ⟨_, mb.mp (e₁ ▸ h)⟩
        ⟨_, mc.mp ((e₁.trans e₂) ▸ h)⟩ ⟨_, md.mp ((e₁.trans (e₂.trans e₃)) ▸ h)⟩
        hab hbc hcd hac hbd had)
    · exact hT (path_in_part hw ⟨_, mt ma.mpr h⟩ ⟨_, mt mb.mpr (e₁ ▸ h)⟩
        ⟨_, mt mc.mpr ((e₁.trans e₂) ▸ h)⟩ ⟨_, mt md.mpr ((e₁.trans (e₂.trans e₃)) ▸ h)⟩
        hab hbc hcd hac hbd had)

/-! ### Reading the two edge loops on raw frames -/

private def sideRaw (X a : Bits) : Bool := anyF (fun x y => decide (decodeNat x = decodeNat y)) a X

-- Match either orientation in one scan, comparing the values rather than the codes.
private def matchesEdge (p q : Bits) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let c := decodeNat (firstFrame q)
  let d := decodeNat (afterFrame q)
  (decide (a = c) && decide (b = d)) || (decide (a = d) && decide (b = c))

private def linkRaw (E a b : Bits) : Bool := anyF matchesEdge (delimit a ++ b) E

private def inner (ctx f : Bits) : Bool :=
  let e := afterFrame ctx
  let E := firstFrame (firstFrame ctx)
  let X := afterFrame (firstFrame ctx)
  orientations (obstruction (linkRaw E) (sideRaw X)) (firstFrame e) (afterFrame e)
    (firstFrame f) (afterFrame f)

private def outer (ctx e : Bits) : Bool := anyF inner (delimit ctx ++ e) (firstFrame ctx)

private def conflictRaw (E X : Bits) : Bool := anyF outer (delimit E ++ X) E

private theorem sideRaw_eq {w : Bits} {X : List ℕ} (hx : bitDecode w = some X) (a : Bits) :
    sideRaw w a = X.contains (decodeNat a) := by
  rw [sideRaw, anyF_decode (Q := fun v => decide (decodeNat a = v)) hx]
  · rw [Bool.eq_iff_iff]
    simp
  · intro p v h
    rw [Option.some.inj h]

private theorem linkRaw_eq {r : Bits} {E : Edges} (he : bitDecode r = some E) (a b : Bits) :
    linkRaw r a b = linked E (decodeNat a) (decodeNat b) := by
  let P := fun e : ℕ × ℕ => decide ((decodeNat a, decodeNat b) = e ∨ (decodeNat b, decodeNat a) = e)
  rw [linkRaw, anyF_decode (Q := P) he]
  · rw [Bool.eq_iff_iff]
    simp [linked, P, and_or_left, exists_or]
  · rintro q ⟨c, d⟩ h
    obtain ⟨hc, hd⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff]
    simp only [P, matchesEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hc,
      Option.some.inj hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    tauto

private theorem conflictRaw_eq {r w : Bits} {E : Edges} {X : List ℕ}
    (he : bitDecode r = some E) (hx : bitDecode w = some X) : conflictRaw r w = conflict E X := by
  rw [conflictRaw, conflict, anyF_decode he]
  rintro e ⟨a, b⟩ h
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  rw [outer, firstFrame_delimit, anyF_decode he]
  rintro f ⟨c, d⟩ k
  obtain ⟨hc, hd⟩ := decode_pair_fields k
  simp only [inner, firstFrame_delimit, afterFrame_delimit, orientations, obstruction,
    linkRaw_eq he, sideRaw_eq hx, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd]

/-! ### Polynomial time for the scans and the combined verifier -/

private theorem polyObstruction {E X a b c d : Bits → Bits} (he : IsPolyTime E)
    (hx : IsPolyTime X) (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) : IsPolyTime fun s =>
      obstruction (linkRaw (E s)) (sideRaw (X s)) (a s) (b s) (c s) (d s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have matchPoly : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq (F.comp F) (A.comp F))
      (polyNatEq (F.comp A) (A.comp A))) (combine Bool.and (polyNatEq (F.comp F) (A.comp A))
      (polyNatEq (F.comp A) (A.comp F)))
  have edge {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => linkRaw (E s) (u s) (v s) :=
    polyAnyF matchPoly (polyPack hu hv) he
  have side {v : Bits → Bits} (hv : IsPolyTime v) : IsPolyTime fun s => sideRaw (X s) (v s) :=
    polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq F A) hv hx
  have path := combine Bool.and (combine Bool.and (combine Bool.and (edge hb hc)
    (polyNotB (edge ha hc))) (polyNotB (edge hb hd))) (polyNotB (edge ha hd))
  exact combine Bool.and (combine Bool.and (combine Bool.and path
    (combine (· == ·) (side ha) (side hb))) (combine (· == ·) (side hb) (side hc)))
    (combine (· == ·) (side hc) (side hd))

private theorem polyConflict {E X : Bits → Bits} (he : IsPolyTime E) (hx : IsPolyTime X) :
    IsPolyTime fun s => conflictRaw (E s) (X s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hE := (F.comp F).comp F
  have hX := (F.comp F).comp A
  have ha := (F.comp A).comp F
  have hb := (F.comp A).comp A
  have hc := A.comp F
  have hd := A.comp A
  have hi : IsPolyTime fun s => inner (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyObstruction hE hX ha hb hc hd)
      (polyObstruction hE hX hb ha hc hd)) (polyObstruction hE hX ha hb hd hc))
      (polyObstruction hE hX hb ha hd hc)
  have ho : IsPolyTime fun s => outer (firstFrame s) (afterFrame s) :=
    polyAnyF hi (polyPack F A) (F.comp F)
  exact polyAnyF ho (polyPack he hx) he

private def colorInput (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (3 : ℕ))

-- Split the witness into a list for the partition and a GRAPH COLORING witness. It is enough
-- to check the two projections: soundness does not depend on the outer framing being canonical.
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ThreeColorabilityP4BipartiteInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) (firstFrame q.2)).isSome &&
    gcCheck (colorInput q.1) (afterFrame q.2) && !conflictRaw (afterFrame q.1) (firstFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have ix := polyFirstFrame.comp hu
  have iw := polyAfterFrame.comp hu
  have part := iw.comp polyFirstFrame
  have inst : PolyDecodable ThreeColorabilityP4BipartiteInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have col : IsPolyTime colorInput := polyPack polyFirstFrame (polyPack polyAfterFrame
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode (3 : ℕ))))
  have gc := (polyPair (ix.comp col) (iw.comp polyAfterFrame)).comp isPolyTime_gcCheck
  have dec := combine Bool.and (inst _ ix) (polyDecodable_list polyDecodable_nat _ part)
  have h := combine Bool.and (combine Bool.and dec gc)
    (polyNotB (polyConflict (ix.comp polyAfterFrame) part))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem colorInput_decode {x : Bits} {n : ℕ} {E : Edges} (hi : bitDecode x = some (n, E)) :
    bitDecode (colorInput x) = some (n, E, (3 : ℕ)) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hi
  rw [colorInput, Top.decode_delimit_append, Top.decode_delimit_append, hn, he, bitDecode_bitEncode]
  rfl

private theorem verify_iff {x w : Bits} {n : ℕ} {E : Edges} {X : List ℕ}
    (hi : bitDecode x = some (n, E)) (hx : bitDecode (firstFrame w) = some X) :
    verify (x, w) = true ↔ (∃ cs : Edges, bitDecode (afterFrame w) = some cs ∧
      ok n 3 E cs = true) ∧ conflict E X = false := by
  simp only [verify, hi, hx, gcCheck, colorInput_decode hi,
    conflictRaw_eq (decode_pair_fields hi).2 hx]
  cases h : bitDecode (α := Edges) (afterFrame w) <;> simp

/-! ### Combining the two witnesses -/

private theorem length_bound {x : Bits} {n : ℕ} {E : Edges} (hi : bitDecode x = some (n, E))
    {X : List ℕ} (hx : (bitEncode X).length ≤ 2 * E.length * (2 * n.size + 1))
    {cs : Edges} (hl : cs.length = E.length)
    (hb : ∀ c ∈ cs, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) :
    (delimit (bitEncode X) ++ bitEncode cs).length ≤ 20 * (x.length + 1) ^ 2 := by
  have he := decoded_snd_list_length_le hi
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hi
    have eq : decodeNat p = n := Option.some.inj hp
    rw [← eq, List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    omega
  have hX := hx.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he)
    (show 2 * n.size + 1 ≤ 2 * x.length + 1 by omega))
  have hcs := witness_length_le cs _ hb
  rw [hl] at hcs
  have hc := hcs.trans (Nat.mul_le_mul he
    (show 6 * (2 * E.length) + 3 ≤ 12 * x.length + 3 by omega))
  rw [List.length_append, length_delimit]
  nlinarith

/-- **3-COLORABILITY OF P_4-BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityP4Bipartite_mem_NP :
    threeColorabilityP4BipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := ThreeColorabilityP4BipartiteInstance) x with
  | none => simp [threeColorabilityP4BipartiteDec, verify, hi]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [threeColorabilityP4BipartiteDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hp⟩, hf⟩
      obtain ⟨X, hx, hc⟩ := short_partition hw hp
      obtain ⟨cs, hok, hl, hb⟩ := complete hw hf
      refine ⟨delimit (bitEncode X) ++ bitEncode cs, ?_, ?_⟩
      · simpa using length_bound hi hx hl hb
      · apply (verify_iff (X := X) hi (by rw [firstFrame_delimit, bitDecode_bitEncode])).mpr
        exact ⟨⟨cs, by rw [afterFrame_delimit, bitDecode_bitEncode], hok⟩, hc⟩
    · rintro ⟨w, -, hv⟩
      cases hx : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [verify, hx] at hv
      | some X =>
        obtain ⟨⟨cs, -, hok⟩, hc⟩ := (verify_iff hi hx).mp hv
        obtain ⟨hw, hf⟩ := sound hok
        exact ⟨⟨hw, partition_of_check hw hc⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite
