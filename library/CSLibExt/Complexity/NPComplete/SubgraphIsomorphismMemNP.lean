/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype

/-!
# SUBGRAPH ISOMORPHISM belongs to NP

The certificate records the images of the endpoints of the pattern edges, without listing
isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool

private def Matches (t : Pairs) (e d : ℕ × ℕ) : Prop :=
  (e.1, d.1) ∈ t ∧ (e.2, d.2) ∈ t

private def Covers (g h t : Pairs) : Prop :=
  (∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 ↔ p.2 = q.2) ∧
  ∀ e ∈ h, ∃ d ∈ g, Matches t e d ∨ Matches t e d.swap

-- Only rows between actual vertices are needed. Both projections of these rows are
-- injective, so a permutation of the host can realise the partial assignment.
private theorem extend {n m : ℕ} {g h t : Pairs} (hw : WellFormed (n, g, m, h))
    (hmn : m ≤ n) (ht : Covers g h t) : SubgraphIsomorphismFeasible (n, g, m, h) := by
  let R := {p : Fin n × Fin n // (p.1.val, p.2.val) ∈ t}
  let a : R → Fin n := fun p => p.val.1
  let b : R → Fin n := fun p => p.val.2
  have eq (p q : R) : a p = a q ↔ b p = b q := by
    rw [← Fin.val_inj, ← Fin.val_inj (a := b p)]
    exact ht.1 _ p.property _ q.property
  have ha : Function.Injective a := fun p q he =>
    Subtype.ext (Prod.ext he ((eq p q).mp he))
  have hb : Function.Injective b := fun p q he =>
    Subtype.ext (Prod.ext ((eq p q).mpr he) he)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let f := σ ∘ Fin.castLE hmn
  have row (u : Fin m) {v : ℕ} (hv : v < n) (hu : (u.val, v) ∈ t) : (f u).val = v :=
    congrArg Fin.val (hσ ⟨(Fin.castLE hmn u, ⟨v, hv⟩), hu⟩)
  have inj : Function.Injective f := σ.injective.comp (Fin.castLE_injective hmn)
  refine ⟨f, inj, fun e he hu hv => ?_⟩
  obtain ⟨d, hd, hor⟩ := ht.2 e he
  obtain ⟨hx, hy, -, -⟩ := hw.2.1 d hd
  rw [GraphHost, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => (hw.2.2.2 e he).2.2.1 (congrArg Fin.val (inj heq)), ?_⟩
  rcases hor with hdir | hrev
  · left
    rw [row ⟨e.1, hu⟩ hx hdir.1, row ⟨e.2, hv⟩ hy hdir.2]
    exact hd
  · right
    rw [row ⟨e.1, hu⟩ hy hrev.1, row ⟨e.2, hv⟩ hx hrev.2]
    exact hd

private theorem restrict {n m : ℕ} {g h : Pairs} (hw : WellFormed (n, g, m, h))
    (hf : SubgraphIsomorphismFeasible (n, g, m, h)) :
    m ≤ n ∧ ∃ t : Pairs, Covers g h t ∧ t.length = 2 * h.length ∧
      ∀ p ∈ t, p.1 < n ∧ p.2 < n := by
  obtain ⟨f, hinj, hadj⟩ := hf
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f hinj
  let ends := h.map Prod.fst ++ h.map Prod.snd
  have lt (v : ℕ) (hv : v ∈ ends) : v < m := by
    rcases List.mem_append.mp hv with hl | hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
      exact (hw.2.2.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact (hw.2.2.2 e he).2.1
  let verts := ends.attach.map fun v => (⟨v.val, lt _ v.property⟩ : Fin m)
  let t := verts.map fun u => (u.val, (f u).val)
  have row (u : Fin m) (hu : u.val ∈ ends) : (u.val, (f u).val) ∈ t :=
    List.mem_map.mpr ⟨u, List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_attach .., rfl⟩, rfl⟩
  refine ⟨hmn, t, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
    simp only [Fin.val_inj, hinj.eq_iff]
  · intro e he
    obtain ⟨hu, hv, -, -⟩ := hw.2.2.2 e he
    have l := row ⟨e.1, hu⟩ (List.mem_append_left _ (List.mem_map_of_mem he))
    have r := row ⟨e.2, hv⟩ (List.mem_append_right _ (List.mem_map_of_mem he))
    have edge := hadj e he hu hv
    rw [GraphHost, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at edge
    rcases edge.2 with hd | hd
    · exact ⟨_, hd, Or.inl ⟨l, r⟩⟩
    · exact ⟨_, hd, Or.inr ⟨l, r⟩⟩
  · simp [t, verts, ends, two_mul]
  · intro p hp
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨lt_of_lt_of_le u.isLt hmn, (f u).isLt⟩

private theorem short {x : Bits} {n m : ℕ} {g h t : Pairs}
    (hx : bitDecode x = some (n, g, m, h)) (hl : t.length = 2 * h.length)
    (ht : ∀ p ∈ t, p.1 < n ∧ p.2 < n) : (bitEncode t).length ≤ 18 * (x.length + 1) ^ 2 := by
  obtain ⟨N, y, rfl, hN, hy⟩ := decoded_pair_parts hx
  obtain ⟨G, z, rfl, -, hz⟩ := decoded_pair_parts hy
  have hn : n.size ≤ N.length + 1 := by
    rw [← (Option.some.inj hN : decodeNat N = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le N
  have hh := decoded_snd_list_length_le hz
  rw [encoded_pairs_length]
  have bound (v : ℕ) (hv : v ∈ t.map fun p => 4 * p.1.size + 2 * p.2.size + 3) :
      v ≤ 6 * n.size + 3 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have := Nat.size_le_size (ht p hp).1.le
    have := Nat.size_le_size (ht p hp).2.le
    omega
  apply (List.sum_le_length_nsmul _ _ bound).trans
  rw [List.length_map, smul_eq_mul, hl]
  simp only [List.length_append, length_delimit]
  set L := 2 * N.length + 1 + (2 * G.length + 1 + z.length)
  calc
    _ ≤ (2 * (L + 1)) * (9 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

-- The identity colouring tests exactly the edge-list conditions. This use of `ok`
-- follows `GraphIsomorphismWithRestrictionsMemNP`.
private def graphCheck (N E : Bits) := gcCheck (delimit N ++ (delimit E ++ N)) E

private theorem graphCheck_spec {N E : Bits} {n : ℕ} {es : Pairs}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) :
    graphCheck N E = true ↔ GraphColoring.WellFormed (n, es, n) := by
  simp only [graphCheck, gcCheck, Top.decode_delimit_append, hn, he, Option.bind_some,
    Option.map_some]
  refine ⟨fun h => (sound h).1, fun ⟨nd, good⟩ => ?_⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, nd.imp_of_mem fun {p q} hp hq hne => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hu, hv, hne, -⟩ := good p hp
    exact (single_iff ..).2 ⟨hu, hv, hu, hv, hne, hne⟩
  · refine (pairOk_iff ..).2 ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    have hrev : (p.2, p.1) = q := Prod.ext h.2 h.1
    exact (good p hp).2.2.2 (hrev.symm ▸ hq)

-- Compare the decoded numbers, not the possibly noncanonical binary representations.
private def sameFirst (p q : Bits) := decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))
private def sameLast (p q : Bits) := decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

private def hasRow (w a b : Bits) :=
  anyF (fun p q => sameFirst p q && sameLast p q) (delimit a ++ b) w

private def edgeTest (k d : Bits) :=
  let w := firstFrame k
  let e := afterFrame k
  (hasRow w (firstFrame e) (firstFrame d) && hasRow w (afterFrame e) (afterFrame d)) ||
    (hasRow w (firstFrame e) (afterFrame d) && hasRow w (afterFrame e) (firstFrame d))

private def check (N G M H w : Bits) :=
  graphCheck N G && graphCheck M H && !(decide (decodeNat N < decodeNat M)) &&
    allF (fun t p => allF (fun r q => sameFirst r q == sameLast r q) p t) w w &&
    allF (fun k e => anyF edgeTest (delimit (firstFrame k) ++ e) (afterFrame k)) (delimit w ++ G) H

private def verify (z : Bits × Bits) : Bool :=
  let x := z.1
  let y := afterFrame x
  let r := afterFrame y
  (bitDecode (α := SubgraphIsomorphismInstance) x).isSome &&
    (bitDecode (α := Pairs) z.2).isSome &&
    check (firstFrame x) (firstFrame y) (firstFrame r) (afterFrame r) z.2

private theorem fields {p : Bits} {a : ℕ × ℕ} (hp : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 :=
  ⟨Option.some.inj (decode_pair_fields hp).1, Option.some.inj (decode_pair_fields hp).2⟩

private theorem hasRow_spec {w : Bits} {t : Pairs} (ht : bitDecode w = some t) (a b : Bits) :
    hasRow w a b = true ↔ (decodeNat a, decodeNat b) ∈ t := by
  unfold hasRow
  rw [anyF_decode ht (Q := fun p => decide ((decodeNat a, decodeNat b) = p))]
  · simp [List.any_eq_true]
  · intro q p hq
    rw [Bool.eq_iff_iff]
    simp only [sameFirst, sameLast, firstFrame_delimit, afterFrame_delimit, (fields hq).1,
      (fields hq).2, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

private theorem consistent_spec {w : Bits} {t : Pairs} (ht : bitDecode w = some t) :
    allF (fun s p => allF (fun r q => sameFirst r q == sameLast r q) p s) w w = true ↔
      ∀ p ∈ t, ∀ q ∈ t, p.1 = q.1 ↔ p.2 = q.2 := by
  let test := fun p q : ℕ × ℕ => decide (p.1 = q.1) == decide (p.2 = q.2)
  rw [allF_decode ht (Q := fun p => t.all (test p))]
  · simp [test, List.all_eq_true]
  · intro r p hr
    apply allF_decode ht
    intro s q hs
    simp only [sameFirst, sameLast, test, (fields hr).1, (fields hr).2, (fields hs).1,
      (fields hs).2]

private theorem covers_spec {G H w : Bits} {g h t : Pairs}
    (hg : bitDecode G = some g) (hh : bitDecode H = some h) (ht : bitDecode w = some t) :
    allF (fun k e => anyF edgeTest (delimit (firstFrame k) ++ e) (afterFrame k))
      (delimit w ++ G) H = true ↔ ∀ e ∈ h, ∃ d ∈ g, Matches t e d ∨ Matches t e d.swap := by
  classical
  let test := fun e d => decide (Matches t e d ∨ Matches t e d.swap)
  rw [allF_decode hh (Q := fun e => g.any (test e))]
  · simp only [test, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  · intro p e hp
    simp only [firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode hg
    intro q d hq
    rw [Bool.eq_iff_iff]
    simp only [test, decide_eq_true_eq]
    simp only [edgeTest, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.and_eq_true, hasRow_spec ht, (fields hp).1,
      (fields hp).2, (fields hq).1, (fields hq).2, Matches, Prod.fst_swap, Prod.snd_swap]

private theorem verify_spec {x w : Bits} {n m : ℕ} {g h t : Pairs}
    (hx : bitDecode x = some (n, g, m, h)) (ht : bitDecode w = some t) :
    verify (x, w) = true ↔ WellFormed (n, g, m, h) ∧ m ≤ n ∧ Covers g h t := by
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨hg, hz⟩ := decode_pair_fields hy
  obtain ⟨hm, hh⟩ := decode_pair_fields hz
  simp only [verify, hx, ht, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    graphCheck_spec hn hg, graphCheck_spec hm hh, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, (Option.some.inj hn : decodeNat _ = n), (Option.some.inj hm : decodeNat _ = m),
    consistent_spec ht, covers_spec hg hh ht, GraphColoring.WellFormed, WellFormed, Covers,
    and_assoc]

private theorem polyGraph {N E : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E) :
    IsPolyTime fun s => graphCheck (N s) (E s) :=
  (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck

private theorem polyFirst : IsPolyTime fun s => sameFirst (firstFrame s) (afterFrame s) :=
  polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)

private theorem polyLast : IsPolyTime fun s => sameLast (firstFrame s) (afterFrame s) :=
  polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem polyRow {w a b : Bits → Bits} (hw : IsPolyTime w) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => hasRow (w s) (a s) (b s) :=
  polyAnyF (P := fun p q => sameFirst p q && sameLast p q)
    (combine Bool.and polyFirst polyLast) (polyPack ha hb) hw

private theorem polyEdge : IsPolyTime fun s => edgeTest (firstFrame s) (afterFrame s) := by
  have hw := polyFirstFrame.comp polyFirstFrame
  have he := polyFirstFrame.comp polyAfterFrame
  have hu := he.comp polyFirstFrame
  have hv := he.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyRow hw hu ha) (polyRow hw hv hb))
    (combine Bool.and (polyRow hw hu hb) (polyRow hw hv ha))

private theorem polyCheck {N G M H w : Bits → Bits} (hn : IsPolyTime N) (hg : IsPolyTime G)
    (hm : IsPolyTime M) (hh : IsPolyTime H) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (N s) (G s) (M s) (H s) (w s) := by
  have hp := polyAllF (P := fun r q => sameFirst r q == sameLast r q)
    (combine (· == ·) polyFirst polyLast) polyAfterFrame polyFirstFrame
  have ht := polyAllF (P := fun t p => allF (fun r q => sameFirst r q == sameLast r q) p t)
    hp hw hw
  have hmatch := polyAnyF (P := edgeTest) polyEdge
    (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)
  have he := polyAllF (P := fun k e =>
    anyF edgeTest (delimit (firstFrame k) ++ e) (afterFrame k)) hmatch (polyPack hw hg) hh
  have hgraphs := combine Bool.and (polyGraph hn hg) (polyGraph hm hh)
  exact combine Bool.and (combine Bool.and
    (combine Bool.and hgraphs (polyNotB (polyNatLt hn hm))) ht) he

private theorem polyVerify : IsPolyTime verify := by
  have pairs : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod pairs (polyDecodable_prod polyDecodable_nat pairs))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hy := hx.comp polyAfterFrame
  have hz := hy.comp polyAfterFrame
  have hc := polyCheck (hx.comp polyFirstFrame) (hy.comp polyFirstFrame)
    (hz.comp polyFirstFrame) (hz.comp polyAfterFrame) hw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (inst _ hx) (pairs _ hw)) hc) ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **SUBGRAPH ISOMORPHISM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem subgraphIsomorphism_mem_NP :
    subgraphIsomorphismDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SubgraphIsomorphismInstance) x with
  | none => simp [subgraphIsomorphismDec, hx, verify]
  | some i =>
    obtain ⟨n, g, m, h⟩ := i
    simp only [subgraphIsomorphismDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hmn, t, ht, hl, hb⟩ := restrict hw hf
      exact ⟨bitEncode t, by simpa using short hx hl hb,
        (verify_spec hx (bitDecode_bitEncode t)).mpr ⟨hw, hmn, ht⟩⟩
    · rintro ⟨w, -, hv⟩
      cases ht : bitDecode (α := Pairs) w with
      | none => simp [verify, ht] at hv
      | some t =>
        obtain ⟨hw, hmn, hc⟩ := (verify_spec hx ht).mp hv
        exact ⟨hw, extend hw hmn hc⟩

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
