/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# PARTITION INTO TRIANGLES belongs to NP

A certificate lists the triples of vertex numbers. Every vertex of a yes-instance is an edge
endpoint, so the number of entries is at most twice the length of the edge list, even though the
vertex count is binary. The verifier checks the size and adjacency of each triple by frame loops.

The GRAPH COLORING verifier with the identity coloring checks that the input edge list is well
formed. Applying it also to the star with edges `(0, 2v + 1)` for the listed vertices `v` checks
that these vertices are distinct and in range. Thus it suffices to count them, without generating
a range from a binary number. Both checks use decoded values, not equality of raw payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (list_frames length_encode_list_le)
open EqualCardinalityPartition (shift decode_shift)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

/-! ### Certificates on decoded data -/

private abbrev Triples := List (List ℕ)

private def Triangle (E : List (ℕ × ℕ)) (t : List ℕ) : Prop :=
  t.length = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E

private def Valid (i : PartitionIntoTrianglesInstance) (ts : Triples) : Prop :=
  ts.flatten.length = i.1 ∧ ts.flatten.Nodup ∧ (∀ v ∈ ts.flatten, v < i.1) ∧
    ∀ t ∈ ts, Triangle i.2 t

private theorem valid_of_feasible {i : PartitionIntoTrianglesInstance}
    (h : PartitionIntoTrianglesFeasible i) : ∃ ts, Valid i ts := by
  obtain ⟨ts, hp, ht, ha⟩ := h
  refine ⟨ts.map (List.map Fin.val), ?_⟩
  rw [Valid, ← List.map_flatten, List.length_map, hp.length_eq, List.length_finRange]
  refine ⟨rfl, (hp.symm.nodup (List.nodup_finRange _)).map Fin.val_injective,
    List.forall_mem_map.mpr fun a _ => a.isLt, List.forall_mem_map.mpr fun t hm => ?_⟩
  refine ⟨by rw [List.length_map, (ht t hm).1], List.forall_mem_map.mpr fun a h₁ =>
    List.forall_mem_map.mpr fun b h₂ => ?_⟩
  by_cases he : a = b
  · exact Or.inl (congrArg Fin.val he)
  · exact Or.inr ((SimpleGraph.fromRel_adj _ _ _).mp (ha t hm a h₁ b h₂ he)).2

private theorem Valid.feasible {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) : PartitionIntoTrianglesFeasible i := by
  have lift : ∃ us : List (List (Fin i.1)), us.map (List.map Fin.val) = ts := by
    refine ⟨ts.attach.map (fun t => t.val.attach.map (fun a =>
      ⟨a.val, h.2.2.1 _ (List.mem_flatten.mpr ⟨t.val, t.property, a.property⟩)⟩)), ?_⟩
    simp [Function.comp_def]
  obtain ⟨us, rfl⟩ := lift
  rw [Valid, ← List.map_flatten, List.length_map] at h
  obtain ⟨hlen, hnd, -, ht⟩ := h
  have hd := List.Nodup.of_map _ hnd
  have tri := List.forall_mem_map.mp ht
  refine ⟨us, (hd.subperm (fun a _ => List.mem_finRange a)).perm_of_length_le (by simp [hlen]),
    fun t hm => ⟨by simpa using (tri t hm).1, (List.nodup_flatten.mp hd).1 t hm⟩,
    fun t hm a ha b hb hab => ?_⟩
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab,
    ((tri t hm).2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)).resolve_left
      (fun he => hab (Fin.ext he))⟩

/-- Each listed vertex occurs as one of the two endpoints of an input edge. -/
private theorem Valid.vertices_le {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) : i.1 ≤ 2 * i.2.length := by
  have sub : ts.flatten ⊆ i.2.map Prod.fst ++ i.2.map Prod.snd := by
    intro a ha
    obtain ⟨t, ht, hat⟩ := List.mem_flatten.mp ha
    obtain ⟨hl, hadj⟩ := h.2.2.2 t ht
    have hc : 1 < t.toFinset.card := by
      rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp h.2.1).1 t ht), hl]
      decide
    obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hc a
    rw [List.mem_append]
    rcases (hadj a hat b (List.mem_toFinset.mp hb)).resolve_left (Ne.symm hne) with he | he
    · exact Or.inl (List.mem_map_of_mem (f := Prod.fst) he)
    · exact Or.inr (List.mem_map_of_mem (f := Prod.snd) he)
  simpa [h.1, two_mul] using h.2.1.length_le_of_subset sub

private theorem Valid.short {x : List Bool} {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) (hx : bitDecode x = some i) :
    (bitEncode ts).length ≤ 64 * (x.length + 1) ^ 2 := by
  have hsize : i.1 ≤ 2 * x.length :=
    h.vertices_le.trans (Nat.mul_le_mul_left _ (decoded_snd_list_length_le hx))
  have hl : ts.map List.length = List.replicate ts.length 3 :=
    List.map_eq_replicate_iff.mpr fun t ht => (h.2.2.2 t ht).1
  have ht := h.1
  rw [List.length_flatten, hl, List.sum_replicate, smul_eq_mul] at ht
  have hb : ∀ t ∈ ts, (bitEncode t).length ≤ 3 * (2 * i.1 + 1) := by
    intro t hm
    have hs : ∀ a ∈ t, a.size ≤ i.1 := fun a ha => Nat.size_le.mpr
      ((h.2.2.1 a (List.mem_flatten.mpr ⟨t, hm, ha⟩)).trans Nat.lt_two_pow_self)
    simpa only [(h.2.2.2 t hm).1] using list_nat_encode_length_le t i.1 hs
  refine (length_encode_list_le ts _ hb).trans ?_
  have : ts.length ≤ 2 * x.length := by omega
  nlinarith

/-! ### Edge validity and vertex coverage via identity colorings -/

@[no_expose] public def graphCheck (N E : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) E

open GraphColoring.Verification in
public theorem graphCheck_iff {E : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (N : List Bool) : graphCheck N E = true ↔ WellFormed (decodeNat N, es) := by
  have hn : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
  simp only [graphCheck, gcCheck, bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
    hn, he, Option.map_some]
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  simp only [ok, recs, List.zipWith_self, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne _ _⟩, fun e he' => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hw e he'
    exact ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {a b} ha hb hne => ?_
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw b hb).2.2.2 ((show a = (b.2, b.1) from Prod.ext h.1 h.2) ▸ ha)

/-- Turn each framed payload `p` into a framed pair with payloads `[]` and `true :: p`. -/
private def spokes : List Bool → List Bool :=
  blocks [true, false, true, true] (fun b => [true, b]) (fun _ => [false])

private theorem decode_spokes {v : List Bool} {vs : List ℕ} (hv : bitDecode v = some vs) :
    bitDecode (spokes v) = some (vs.map fun a => (0, shift a)) := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hv
  clear hv
  induction hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, spokes, blocks_nil]
    exact bitDecode_bitEncode ([] : List (ℕ × ℕ))
  | @cons p a ps as hp _ ih =>
    have hs : ∀ r, spokes (delimit p ++ r) =
        delimit (delimit [] ++ (true :: p)) ++ spokes r := by
      intro r
      unfold spokes
      rw [blocks_frame, Cslib.Complexity.DenseSAT.Converter.delimit_eq]
      simp [delimit]
    have hd : bitDecode (α := ℕ × ℕ) (delimit [] ++ (true :: p)) = some (0, shift a) := by
      rw [bitDecode_prod_eq, undelimit_delimit]
      change some (0, decodeNat (true :: p)) = _
      rw [decode_shift, (Option.some.inj hp : decodeNat p = a)]
    rw [List.map_cons, List.flatten_cons, hs, decode_list_delimit, hd, ih]
    rfl

private theorem spokes_iff {v : List Bool} {vs : List ℕ} (hv : bitDecode v = some vs)
    (N : List Bool) : graphCheck (true :: N) (spokes v) = true ↔
      vs.Nodup ∧ ∀ a ∈ vs, a < decodeNat N := by
  have hinj : Function.Injective (fun a => (0, shift a)) := by
    intro a b h
    simp only [Prod.mk.injEq, shift] at h
    omega
  rw [graphCheck_iff (decode_spokes hv), decode_shift, WellFormed, List.nodup_map_iff hinj,
    List.forall_mem_map]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  simp [List.mem_map, shift]

/-! ### Reading the triples -/

/-- Stripping the outer framing concatenates the raw lists of vertices. -/
private theorem decode_vertices {w : List Bool} {ts : Triples} (hw : bitDecode w = some ts) :
    bitDecode (unframeBits w) = some ts.flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hw
  clear hw
  induction hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, unframeBits, blocks_nil]
    exact bitDecode_bitEncode ([] : List ℕ)
  | @cons p t ps ts hp _ ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons]
    have hu : ∀ r, unframeBits (delimit p ++ r) = p ++ unframeBits r := by
      intro r
      simp [unframeBits, blocks_frame, List.flatMap_singleton']
    rw [hu]
    rw [decode_list_nat] at hp ih ⊢
    obtain ⟨as, ha, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨bs, hb, hbs⟩ := Option.map_eq_some_iff.mp ih
    rw [blocks_decode_sound ha, blocks_decode_sound hb, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit, Option.map_some, List.map_append, hbs]

/-- The endpoints of the edge `e` match the pair `k` in either orientation. -/
private def matchesPair (k e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame k))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame k)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame k)))

-- The context for a comparison is the edge list followed by one vertex of the triple.
private def compatible (z b : List Bool) : Bool :=
  decide (decodeNat (afterFrame z) = decodeNat b) ||
    anyF matchesPair (delimit (afterFrame z) ++ b) (firstFrame z)

private def rowCheck (z a : List Bool) : Bool :=
  allF compatible (delimit (firstFrame z) ++ a) (afterFrame z)

private def triangleCheck (E t : List Bool) : Bool :=
  frameCountEq (encodeNat 3) t && allF rowCheck (delimit E ++ t) t

private theorem compatible_iff {E : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (a b : List Bool) : compatible (delimit E ++ a) b = true ↔
      decodeNat a = decodeNat b ∨ (decodeNat a, decodeNat b) ∈ es ∨
        (decodeNat b, decodeNat a) ∈ es := by
  rw [compatible, firstFrame_delimit, afterFrame_delimit,
    anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b) ∨
      e = (decodeNat b, decodeNat a))) he]
  · simp [List.any_eq_true, and_or_left, exists_or]
  · rintro e ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := decode_pair_fields h
    simp only [matchesPair, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Prod.mk.injEq, Bool.decide_or, Bool.decide_and]

private theorem triangleCheck_iff {E t : List Bool} {es : List (ℕ × ℕ)} {vs : List ℕ}
    (he : bitDecode E = some es) (ht : bitDecode t = some vs) :
    triangleCheck E t = true ↔ Triangle es vs := by
  classical
  let adjacent := fun a b : ℕ => a = b ∨ (a, b) ∈ es ∨ (b, a) ∈ es
  rw [triangleCheck, Bool.and_eq_true, frameCountEq_decode ht, decode_encodeNat,
    decide_eq_true_eq, allF_decode (Q := fun a => decide (∀ b ∈ vs, adjacent a b)) ht]
  · simp [Triangle, adjacent, List.all_eq_true]
  · intro a u hu
    rw [rowCheck, firstFrame_delimit, afterFrame_delimit,
      allF_decode (Q := fun b => decide (adjacent u b)) ht]
    · rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, decide_eq_true_eq]
    · intro b v hv
      rw [Bool.eq_iff_iff, compatible_iff he, (Option.some.inj hu : decodeNat a = u),
        (Option.some.inj hv : decodeNat b = v), decide_eq_true_eq]

/-! ### The verifier and its running time -/

private def checkRaw (N E w : List Bool) : Bool :=
  graphCheck N E && frameCountEq N (unframeBits w) &&
    graphCheck (true :: N) (spokes (unframeBits w)) && allF triangleCheck E w

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoTrianglesInstance) q.1).isSome &&
    (bitDecode (α := Triples) q.2).isSome && checkRaw (firstFrame q.1) (afterFrame q.1) q.2

private theorem verify_iff {x w : List Bool} {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ts) :
    verify (x, w) = true ↔ WellFormed i ∧ Valid i ts := by
  classical
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hv := decode_vertices hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true,
    graphCheck_iff he, frameCountEq_decode hv, decide_eq_true_eq, spokes_iff hv,
    (Option.some.inj hn : decodeNat (firstFrame x) = n)]
  rw [allF_decode (Q := fun t => decide (Triangle es t)) hw]
  · simp [Valid, List.all_eq_true, and_assoc]
  · intro t vs ht
    rw [Bool.eq_iff_iff, triangleCheck_iff he ht, decide_eq_true_eq]

public theorem polyGraphCheck {N E : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) : IsPolyTime fun s => graphCheck (N s) (E s) :=
  (polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck

private theorem polyTriangleCheck :
    IsPolyTime fun s => triangleCheck (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hm : IsPolyTime fun s => matchesPair (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g)))
      (combine Bool.and (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f)))
  have hc : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp g) g) (polyAnyF hm (polyPack (f.comp g) g) (f.comp f))
  have hr : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    polyAllF hc (polyPack (f.comp f) g) (f.comp g)
  exact combine Bool.and (polyFrameCountEq (polyConst (encodeNat 3)) g)
    (polyAllF hr (polyPack f g) g)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hv := hw.comp hu
  have hi : PolyDecodable PartitionIntoTrianglesInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have ht : PolyDecodable Triples := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hcheck := combine Bool.and (combine Bool.and
    (combine Bool.and (polyGraphCheck hn he) (polyFrameCountEq hn hv))
    (polyGraphCheck (polyAppend (polyConst [true]) hn) (hv.comp (polyBlocks _ _ _ :
      IsPolyTime spokes)))) (polyAllF polyTriangleCheck he hw)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw)) hcheck
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checkRaw, spokes, List.singleton_append]

/-- **PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoTriangles_mem_NP :
    partitionIntoTrianglesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoTrianglesInstance) x with
  | none => simp [partitionIntoTrianglesDec, verify, hx]
  | some i =>
    simp only [partitionIntoTrianglesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨ts, hts⟩ := valid_of_feasible hf
      exact ⟨bitEncode ts, by simpa using hts.short hx,
        (verify_iff hx (bitDecode_bitEncode ts)).mpr ⟨hwf, hts⟩⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Triples) w with
      | none => simp [verify, hw] at h
      | some ts =>
        obtain ⟨hwf, hv⟩ := (verify_iff hx hw).mp h
        exact ⟨hwf, hv.feasible⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
