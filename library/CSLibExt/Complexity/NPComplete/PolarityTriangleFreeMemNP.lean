/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityTriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinBisectionMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP
import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP

List the edge endpoints on the multipartite side. Put all isolated vertices on the cluster
side without enumerating them: a binary vertex count can describe exponentially many.
For each oriented edge `ab` and each endpoint `c` not adjacent to `a`, reject two obstructions:

* On the multipartite side, `c` is nonadjacent to `b` too.
* On the cluster side, `c` is a neighbour of `b` distinct from `a`.

The first test is transitivity of nonadjacency. The second allows every walk between
distinct vertices on the cluster side to be shortened to an edge. The graph and triangle
checks are on the entire input, independently of the partition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinBisection (listed listed_eq polyListed)
open PartitionIntoTriangles (graphCheck graphCheck_iff polyGraphCheck)
open TriangleFreeKColorability (someArc someArc_iff polySomeArc hasTriangle noTriangle_iff
  polyHasTriangle)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def Arc (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def Conflict (E : Edges) (W : List ℕ) : Prop :=
  ∃ a b, Arc E a b ∧ ∃ c d, Arc E c d ∧ ¬ Arc E a c ∧
    ((a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ ¬ Arc E b c) ∨
      (a ∉ W ∧ b ∉ W ∧ c ∉ W ∧ b = d ∧ a ≠ c))

private theorem liftArc {n : ℕ} {E : Edges} (hw : PartitionIntoTriangles.WellFormed (n, E))
    {a b : ℕ} (h : Arc E a b) :
    ∃ x y : Fin n, x.val = a ∧ y.val = b ∧ (Graph (n, E)).Adj x y := by
  have hb : a < n ∧ b < n ∧ a ≠ b := by
    rcases h with e | e
    · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ e
      exact ⟨ha, hb, hn⟩
    · obtain ⟨hb, ha, hn, -⟩ := hw.2 _ e
      exact ⟨ha, hb, hn.symm⟩
  exact ⟨⟨a, hb.1⟩, ⟨b, hb.2.1⟩, rfl, rfl, fun e => hb.2.2 (congrArg Fin.val e), h⟩

private theorem sound {n : ℕ} {E : Edges} {W : List ℕ}
    (hw : PartitionIntoTriangles.WellFormed (n, E)) (h : ¬ Conflict E W) :
    IsPolar (Graph (n, E)) := by
  let G := Graph (n, E)
  let A : Set (Fin n) := {x | x.val ∈ W ∧ ∃ y, G.Adj x y}
  have adj {x y : Fin n} (he : Arc E x.val y.val) : G.Adj x y := by
    obtain ⟨u, v, hu, hv, huv⟩ := liftArc hw he
    rwa [← Fin.ext hu, ← Fin.ext hv]
  refine ⟨A, ⟨?_⟩, ?_⟩
  · intro x y z hxy hyz hxz
    obtain ⟨t, hyt⟩ := y.property.2
    exact h ⟨x.val.val, z.val.val, hxz.2, y.val.val, t.val, hyt.2, fun e => hxy (adj e),
      Or.inl ⟨x.property.1, z.property.1, y.property.1, fun e => hyz (adj e).symm⟩⟩
  · intro x z hne hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact (hne rfl).elim
    | @cons x y z hxy _ ih =>
      by_cases hyz : y = z
      · exact hyz ▸ hxy
      have eyz := ih hyz
      by_contra hxz
      exact h ⟨x.val.val, y.val.val, hxy.2, z.val.val, y.val.val, eyz.symm.2,
        fun e => hxz (adj e), Or.inr ⟨fun m => x.property ⟨m, y.val, hxy⟩,
          fun m => y.property ⟨m, z.val, eyz⟩, fun m => z.property ⟨m, y.val, eyz.symm⟩,
          rfl, fun e => hne (Subtype.ext (Fin.ext e))⟩⟩

private theorem complete {x : Bits} {n : ℕ} {E : Edges} (hx : bitDecode x = some (n, E))
    (hw : PartitionIntoTriangles.WellFormed (n, E)) (hp : IsPolar (Graph (n, E))) :
    ∃ W : List ℕ, ¬ Conflict E W ∧ (bitEncode W).length ≤ 6 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨A, hA, hB⟩ := hp
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let W := ends.filter fun a => decide (∃ u : Fin n, u.val = a ∧ u ∈ A)
  have mem {u v : Fin n} (huv : (Graph (n, E)).Adj u v) : u.val ∈ W ↔ u ∈ A := by
    simp only [W, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨_, t, ht, h⟩ => Fin.ext ht ▸ h, fun hu => ⟨?_, u, rfl, hu⟩⟩
    rcases huv.2 with e | e
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, e, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, e, rfl⟩)
  refine ⟨W, ?_, ?_⟩
  · rintro ⟨a, b, hab, c, d, hcd, hac, bad⟩
    obtain ⟨u, v, rfl, rfl, huv⟩ := liftArc hw hab
    obtain ⟨w, t, rfl, rfl, hwt⟩ := liftArc hw hcd
    rw [mem huv, mem huv.symm, mem hwt] at bad
    rcases bad with ⟨hu, hv, hw', hvw⟩ | ⟨hu, hv, hw', hvt, huw⟩
    · exact hA.trans ⟨u, hu⟩ ⟨w, hw'⟩ ⟨v, hv⟩ (fun e => hac e.2)
        (fun e => hvw e.symm.2) huv
    · obtain rfl : v = t := Fin.ext hvt
      have e₁ : ((Graph (n, E)).induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have e₂ : ((Graph (n, E)).induce Aᶜ).Adj ⟨w, hw'⟩ ⟨v, hv⟩ := hwt
      exact hac (hB _ _ (fun e => huw (congrArg (fun p => p.val.val) e))
        (e₁.reachable.trans e₂.symm.reachable)).2
  · have hn : n.size ≤ x.length + 1 := by
      have h := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
      rw [show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1] at h
      have := length_frames x
      omega
    have hl : W.length ≤ 2 * x.length := by
      refine List.filter_sublist.length_le.trans ?_
      simp only [ends, List.length_append, List.length_map, two_mul]
      exact Nat.add_le_add (decoded_snd_list_length_le hx) (decoded_snd_list_length_le hx)
    refine (list_nat_encode_length_le W (x.length + 1) ?_).trans ?_
    · intro a ha
      obtain ⟨u, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
      exact (Nat.size_le_size u.isLt.le).trans hn
    · nlinarith

/-! ### Checking the input and certificate on raw bitstrings -/

private def joined (E a b : Bits) : Bool :=
  someArc E fun u v => decide (decodeNat u = decodeNat a) && decide (decodeNat v = decodeNat b)

private theorem joined_iff {E : Bits} {es : Edges} (he : bitDecode E = some es) (a b : Bits) :
    joined E a b = true ↔ Arc es (decodeNat a) (decodeNat b) := by
  unfold joined
  rw [someArc_iff (Q := fun u v => u = decodeNat a ∧ v = decodeNat b) he
    (fun _ _ => by simp)]
  simp [Arc]

private def conflictB (E W : Bits) : Bool :=
  someArc E fun a b => someArc E fun c d =>
    !joined E a c && ((listed W a && listed W b && listed W c && !joined E b c) ||
      (!listed W a && !listed W b && !listed W c && decide (decodeNat b = decodeNat d) &&
        !decide (decodeNat a = decodeNat c)))

private theorem conflictB_iff {E W : Bits} {es : Edges} {ws : List ℕ}
    (he : bitDecode E = some es) (hw : bitDecode W = some ws) :
    conflictB E W = true ↔ Conflict es ws := by
  refine someArc_iff he fun a b => someArc_iff he fun c d => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    joined_iff he, listed_eq hw, decide_eq_true_eq, and_assoc]

private def verify (p : Bits × Bits) : Bool :=
  let E := afterFrame p.1
  (bitDecode (α := PolarityTriangleFreeInstance) p.1).isSome &&
    (bitDecode (α := List ℕ) p.2).isSome && graphCheck (firstFrame p.1) E &&
    !hasTriangle E && !conflictB E p.2

private theorem verify_iff {x w : Bits} {n : ℕ} {E : Edges} {W : List ℕ}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some W) :
    verify (x, w) = true ↔ WellFormed (n, E) ∧ ¬ Conflict E W := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    graphCheck_iff he, (Option.some.inj hn : decodeNat (firstFrame x) = n)]
  refine and_congr (and_congr_right fun hs => noTriangle_iff (i := (n, E, n)) he hs) ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, conflictB_iff he hw]

private theorem polyJoined {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joined (E s) (a s) (b s) := by
  unfold joined
  exact polySomeArc he fun _ _ _ hs hu hv =>
    combine Bool.and (polyNatEq hu (hs.comp ha)) (polyNatEq hv (hs.comp hb))

private theorem polyConflictB {E W : Bits → Bits} (he : IsPolyTime E) (hw : IsPolyTime W) :
    IsPolyTime fun s => conflictB (E s) (W s) := by
  unfold conflictB
  refine polySomeArc he fun _ _ _ hs ha hb => polySomeArc (hs.comp he) ?_
  intro t c d ht hc hd
  have e := ht.comp (hs.comp he)
  have w := ht.comp (hs.comp hw)
  have a := ht.comp ha
  have b := ht.comp hb
  have ma := polyListed w a
  have mb := polyListed w b
  have mc := polyListed w hc
  exact combine Bool.and (polyNotB (polyJoined e a hc)) (combine Bool.or
    (combine Bool.and (combine Bool.and (combine Bool.and ma mb) mc) (polyNotB (polyJoined e b hc)))
    (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNotB ma) (polyNotB mb)) (polyNotB mc)) (polyNatEq b hd))
      (polyNotB (polyNatEq a hc))))

private theorem polyVerify : IsPolyTime verify := by
  open StreamScan in
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have he := hx.comp polyAfterFrame
    have hi : PolyDecodable PolarityTriangleFreeInstance := polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    have hd := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw)
    have hg := combine Bool.and hd (polyGraphCheck (hx.comp polyFirstFrame) he)
    have ht := combine Bool.and hg (polyNotB (he.comp polyHasTriangle))
    apply KeyTheorems.PHCollapse.polyFromRaw (combine Bool.and ht (polyNotB (polyConflictB he hw)))
    rintro ⟨x, w⟩
    change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem polarityTriangleFree_mem_NP :
    polarityTriangleFreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PolarityTriangleFreeInstance) x with
  | none => simp [polarityTriangleFreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [polarityTriangleFreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hp⟩
      obtain ⟨W, hW, hl⟩ := complete hx hw.1 hp
      exact ⟨bitEncode W, by simpa using hl, (verify_iff hx (bitDecode_bitEncode W)).mpr ⟨hw, hW⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some W =>
        obtain ⟨hs, hW⟩ := (verify_iff hx hw).mp hv
        exact ⟨hs, sound hs.1 hW⟩

end MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
