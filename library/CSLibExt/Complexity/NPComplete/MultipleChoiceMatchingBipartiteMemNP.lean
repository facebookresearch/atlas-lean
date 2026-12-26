/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# Bipartite MULTIPLE CHOICE MATCHING belongs to NP

The witness supplies an unlabelled edge list, a list of conflicts, a two-colouring certificate
and a MATCHING WITH CONFLICT PAIRS certificate. We check the projection in lockstep and require
all distinct edges of a class to occur as a conflict, ruling out a third edge at the same time.
Extra conflicts can only restrict the matching. In particular the verifier need not construct a
quadratic list of conflicts, although such a list suffices for completeness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultipleChoiceMatching (MultipleChoiceMatchingInstance Graph edgeList
  MultipleChoiceMatchingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Edge := ℕ × ℕ
private abbrev Conflicts := List (Edge × Edge)
private abbrev Bits := List Bool

private def ends (e : Triple) : Edge := (e.1, e.2.1)

private def Covers (T : List Triple) (C : Conflicts) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, e.2.2 = f.2.2 → ends e ≠ ends f →
    (ends e, ends f) ∈ C ∧ ∀ g ∈ T, g.2.2 = e.2.2 → ends g = ends e ∨ ends g = ends f

private def conflicts (T : List Triple) : Conflicts :=
  ((T ×ˢ T).filter fun p => decide (p.1.2.2 = p.2.2.2 ∧ ends p.1 ≠ ends p.2)).map
    fun p => (ends p.1, ends p.2)

private theorem mem_conflicts {T : List Triple} {p : Edge × Edge} :
    p ∈ conflicts T ↔ ∃ e ∈ T, ∃ f ∈ T, e.2.2 = f.2.2 ∧ ends e ≠ ends f ∧
      (ends e, ends f) = p := by
  simp only [conflicts, List.mem_map, List.mem_filter, List.mem_product, decide_eq_true_eq,
    Prod.exists]
  grind

private theorem covers_conflicts {T : List Triple}
    (h : ∀ c, (T.filter fun e => e.2.2 = c).length ≤ 2) : Covers T (conflicts T) := by
  intro e he f hf hef hne
  refine ⟨mem_conflicts.mpr ⟨e, he, f, hf, hef, hne, rfl⟩, ?_⟩
  intro g hg hge
  by_contra! hn
  have nd : [g, e, f].Nodup := by
    simp [show g ≠ e from mt (congrArg ends) hn.1, show g ≠ f from mt (congrArg ends) hn.2,
      show e ≠ f from mt (congrArg ends) hne]
  have sub : [g, e, f] ⊆ T.filter (fun a => a.2.2 = e.2.2) := by
    simp [List.cons_subset, he, hf, hg, hge, hef]
  have := (nd.subperm sub).length_le.trans (h _)
  simp at this

private theorem class_bound {T : List Triple} {C : Conflicts} (nd : (T.map ends).Nodup)
    (h : Covers T C) (c : ℕ) : (T.filter fun e => e.2.2 = c).length ≤ 2 := by
  let L := T.filter fun e => e.2.2 = c
  have hL : L.Nodup := (List.Nodup.of_map _ nd).filter _
  have mem : ∀ a ∈ L, a ∈ T ∧ a.2.2 = c := by simp [L]
  change L.length ≤ 2
  by_contra! hlen
  obtain ⟨a, b, d, t, eq⟩ : ∃ a b d t, L = a :: b :: d :: t := by
    match L, hlen with
    | a :: b :: d :: t, _ => exact ⟨a, b, d, t, rfl⟩
    | [], h | [_], h | [_, _], h => simp at h
  rw [eq] at mem hL
  obtain ⟨ha, hac⟩ := mem a (by simp)
  obtain ⟨hb, hbc⟩ := mem b (by simp)
  obtain ⟨hd, hdc⟩ := mem d (by simp)
  have inj := List.inj_on_of_nodup_map nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL
  rcases (h a ha b hb (hac.trans hbc.symm) (fun e => hL.1.1 (inj ha hb e))).2 d hd
    (hdc.trans hac.symm) with eq' | eq'
  · exact hL.1.2.1 (inj ha hd eq'.symm)
  · exact hL.2.1.1 (inj hb hd eq'.symm)

-- Projecting edges into ℕ preserves both orientations of adjacency.
private theorem mem_image_iff {i : MultipleChoiceMatchingInstance} (M : (Graph i).Subgraph)
    (e : Triple) : s(e.1, e.2.1) ∈ Sym2.map Fin.val '' M.edgeSet ↔
      ∃ (hu : e.1 < i.1) (hv : e.2.1 < i.1), M.Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ := by
  constructor
  · rintro ⟨z, hz, he⟩
    induction z using Sym2.ind with
    | mk u v =>
      obtain ⟨x, y, c⟩ := e
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rw [SimpleGraph.Subgraph.mem_edgeSet] at hz
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u.isLt, v.isLt, hz⟩
      · exact ⟨v.isLt, u.isLt, hz.symm⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨_, SimpleGraph.Subgraph.mem_edgeSet.mpr h, rfl⟩

private def target (i : MultipleChoiceMatchingInstance) (C : Conflicts) :
    MatchingWithConflictPairs.MatchingWithConflictPairsInstance := (i.1, edgeList i, C, i.2.2)

private theorem to_target {i : MultipleChoiceMatchingInstance} (hw : WellFormed i)
    (hf : MultipleChoiceMatchingFeasible i) :
    MatchingWithConflictPairs.WellFormed (target i (conflicts i.2.1)) ∧
    MatchingWithConflictPairs.MatchingWithConflictPairsFeasible (target i (conflicts i.2.1)) := by
  obtain ⟨M, hm, hk, h⟩ := hf
  refine ⟨⟨⟨hw.1.1, hw.1.2.1⟩, ?_⟩, M, hm, hk, ?_⟩
  · intro p hp
    obtain ⟨e, he, f, hf, -, hn, rfl⟩ := mem_conflicts.mp hp
    exact ⟨List.mem_map_of_mem (f := ends) he, List.mem_map_of_mem (f := ends) hf, hn⟩
  · intro p hp
    obtain ⟨e, he, f, hf, hc, hn, rfl⟩ := mem_conflicts.mp hp
    rintro ⟨ha, hb⟩
    exact hn (congrArg ends (h e he f hf hc ((mem_image_iff M e).mp ha)
      ((mem_image_iff M f).mp hb)))

private theorem from_target {i : MultipleChoiceMatchingInstance} {C : Conflicts}
    (hc : Covers i.2.1 C) (hf : MatchingWithConflictPairs.MatchingWithConflictPairsFeasible
      (target i C)) : MultipleChoiceMatchingFeasible i := by
  obtain ⟨M, hm, hk, h⟩ := hf
  refine ⟨M, hm, hk, ?_⟩
  intro e he f hf hl ha hb
  by_cases eq : ends e = ends f
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    exact Prod.ext h₁ (Prod.ext h₂ hl)
  · exact (h _ (hc e he f hf hl eq).1 ⟨(mem_image_iff (i := i) M e).mpr ha,
      (mem_image_iff (i := i) M f).mpr hb⟩).elim

/-! ### Comparing the supplied lists with the labelled edges -/

private def triple (b : Bits) : Triple :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

private def edge (b : Bits) : Edge := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem triple_spec {b : Bits} {e : Triple} (h : bitDecode b = some e) : triple b = e := by
  obtain ⟨a, v, c⟩ := e
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hv, hc⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj ha) (Prod.ext (Option.some.inj hv) (Option.some.inj hc))

private theorem edge_spec {b : Bits} {e : Edge} (h : bitDecode b = some e) : edge b = e := by
  obtain ⟨a, v⟩ := e
  obtain ⟨ha, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hv)

private def aligned (t u : Bits) : Bool :=
  all2 (fun _ b p => decide (ends (triple b) = edge p)) [] t u

private theorem aligned_iff {t u : Bits} {T : List Triple} {E : List Edge}
    (ht : bitDecode t = some T) (hu : bitDecode u = some E) :
    aligned t u = true ↔ T.map ends = E := by
  rw [aligned, all2_decode ht hu (Q := fun a b => decide (ends a = b))
    (fun b p a e hb hp => by rw [triple_spec hb, edge_spec hp])]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  clear ht hu
  induction T generalizing E with
  | nil => cases E <;> simp
  | cons a T ih =>
    cases E with
    | nil => simp
    | cons b E => simp [← ih, and_left_comm]

private def listed (k p : Bits) : Bool :=
  decide (ends (triple (firstFrame k)) = edge (firstFrame p)) &&
  decide (ends (triple (afterFrame k)) = edge (afterFrame p))

private def noThird (k g : Bits) : Bool :=
  !decide ((triple g).2.2 = (triple (firstFrame k)).2.2) ||
  decide (ends (triple g) = ends (triple (firstFrame k))) ||
  decide (ends (triple g) = ends (triple (afterFrame k)))

-- `z` packs the first edge, the full list of triples and the proposed conflicts.
private def checkPair (z f : Bits) : Bool :=
  let e := firstFrame z
  let k := delimit e ++ f
  !decide ((triple e).2.2 = (triple f).2.2) || decide (ends (triple e) = ends (triple f)) ||
    (anyF listed k (afterFrame (afterFrame z)) && allF noThird k (firstFrame (afterFrame z)))

private def coverCheck (t c : Bits) : Bool :=
  allF (fun z e => allF checkPair (delimit e ++ z) (firstFrame z)) (delimit t ++ c) t

private theorem coverCheck_iff {t c : Bits} {T : List Triple} {C : Conflicts}
    (ht : bitDecode t = some T) (hc : bitDecode c = some C) :
    coverCheck t c = true ↔ Covers T C := by
  let pairTest (e f : Triple) := !decide (e.2.2 = f.2.2) || decide (ends e = ends f) ||
    (C.any (fun p => decide (ends e = p.1) && decide (ends f = p.2)) &&
      T.all fun g => !decide (g.2.2 = e.2.2) || decide (ends g = ends e) ||
        decide (ends g = ends f))
  have h : coverCheck t c = T.all (fun e => T.all (pairTest e)) := by
    refine allF_decode ht fun b e hb => ?_
    rw [firstFrame_delimit]
    refine allF_decode ht fun d f hd => ?_
    simp only [checkPair, firstFrame_delimit, afterFrame_delimit, triple_spec hb, triple_spec hd,
      pairTest]
    congr 2
    · refine anyF_decode hc fun r p hr => ?_
      obtain ⟨u, v⟩ := p
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hr
      simp only [listed, firstFrame_delimit, afterFrame_delimit, triple_spec hb, triple_spec hd,
        edge_spec h₁, edge_spec h₂]
    · refine allF_decode ht fun r g hr => ?_
      simp only [noThird, firstFrame_delimit, afterFrame_delimit, triple_spec hb, triple_spec hd,
        triple_spec hr]
  rw [h]
  simp only [pairTest, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Covers]
  constructor
  · intro h e he f hf eq ne
    obtain ⟨⟨p, hp, hp₁, hp₂⟩, hg⟩ := (h e he f hf).resolve_left (by tauto)
    exact ⟨(Prod.ext hp₁ hp₂ : (ends e, ends f) = p).symm ▸ hp, fun g hgt hge => by
      specialize hg g hgt; tauto⟩
  · intro h e he f hf
    by_cases eq : e.2.2 = f.2.2
    · by_cases ne : ends e = ends f
      · exact Or.inl (Or.inr ne)
      obtain ⟨hp, hg⟩ := h e he f hf eq ne
      refine Or.inr ⟨⟨_, hp, rfl, rfl⟩, fun g hgt => ?_⟩
      specialize hg g hgt
      tauto
    · exact Or.inl (Or.inl eq)

private theorem polyAligned {t u : Bits → Bits} (ht : IsPolyTime t) (hu : IsPolyTime u) :
    IsPolyTime fun s => aligned (t s) (u s) := by
  apply polyAll2 _ (polyConst []) ht hu
  simp only [ends, triple, edge, Prod.mk.injEq, Bool.decide_and]
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyNatEq (a.comp polyFirstFrame) (b.comp polyFirstFrame))
    (polyNatEq ((a.comp polyAfterFrame).comp polyFirstFrame) (b.comp polyAfterFrame))

private theorem polyCoverCheck {t c : Bits → Bits} (ht : IsPolyTime t) (hc : IsPolyTime c) :
    IsPolyTime fun s => coverCheck (t s) (c s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have pair {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => decide (ends (triple (x s)) = edge (y s)) := by
    simp only [ends, triple, edge, Prod.mk.injEq, Bool.decide_and]
    exact combine Bool.and (polyNatEq (hx.comp F) (hy.comp F))
      (polyNatEq ((hx.comp A).comp F) (hy.comp A))
  have same {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => decide (ends (triple (x s)) = ends (triple (y s))) := by
    simp only [ends, triple, Prod.mk.injEq, Bool.decide_and]
    exact combine Bool.and (polyNatEq (hx.comp F) (hy.comp F))
      (polyNatEq ((hx.comp A).comp F) ((hy.comp A).comp F))
  have diff {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => !decide ((triple (x s)).2.2 = (triple (y s)).2.2) :=
    polyNotB (polyNatEq ((hx.comp A).comp A) ((hy.comp A).comp A))
  have hl : IsPolyTime fun s => listed (firstFrame s) (afterFrame s) :=
    combine Bool.and (pair (F.comp F) (A.comp F)) (pair (F.comp A) (A.comp A))
  have hn : IsPolyTime fun s => noThird (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (diff A (F.comp F)) (same A (F.comp F))) (same A (F.comp A))
  have k := polyPack (F.comp F) A
  have hp : IsPolyTime fun s => checkPair (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (diff (F.comp F) A) (same (F.comp F) A))
      (combine Bool.and (polyAnyF hl k ((F.comp A).comp A)) (polyAllF hn k ((F.comp A).comp F)))
  exact polyAllF (P := fun z e => allF checkPair (delimit e ++ z) (firstFrame z))
    (polyAllF hp (polyPack A F) (F.comp F)) (polyPack ht hc) ht

/-! ### Verifier on the original bit strings -/

private def twoSides (n k : Bits) : Bool :=
  !k.isEmpty && decide (decodeNat (false :: k) = decodeNat n)

private theorem twoSides_iff (n k : Bits) :
    twoSides n k = true ↔ 0 < decodeNat k ∧ 2 * decodeNat k = decodeNat n := by
  cases k with
  | nil => simp [twoSides, decodeNat, decodeNum]
  | cons b k =>
    have pos : 0 < decodeNat (b :: k) := Nat.pos_of_ne_zero fun h =>
      List.cons_ne_nil _ _ ((decodeNat_eq_zero_iff _).mp h)
    simp [twoSides, pos, show decodeNat (false :: b :: k) = 2 * decodeNat (b :: k) by
      simp [decodeNat, decodeNum, decodePosNum, two_mul]]

private def graphInput (x u : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit u ++ bitEncode (2 : ℕ))

private def matchInput (x u c : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit u ++ (delimit c ++ afterFrame (afterFrame x)))

private theorem graphInput_decode {x u : Bits} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) (hu : bitDecode u = some (edgeList i)) :
    bitDecode (graphInput x u) = some (i.1, edgeList i, (2 : ℕ)) := by
  obtain ⟨n, T, k⟩ := i
  simp only [graphInput, bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
    (decode_pair_fields hx).1, hu, bitDecode_bitEncode, Option.map_some]

private theorem matchInput_decode {x u c : Bits} {i : MultipleChoiceMatchingInstance}
    {C : Conflicts} (hx : bitDecode x = some i) (hu : bitDecode u = some (edgeList i))
    (hc : bitDecode c = some C) : bitDecode (matchInput x u c) = some (target i C) := by
  obtain ⟨n, T, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  simp only [matchInput, target, bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
    hn, hu, hc, (decode_pair_fields hr).2, Option.map_some]

-- The last witness must respect the original verifier's own polynomial bound, not just
-- the (larger) bound on the whole certificate.
private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let x := q.1
  let u := firstFrame q.2
  let c := firstFrame (afterFrame q.2)
  let g := firstFrame (afterFrame (afterFrame q.2))
  let w := afterFrame (afterFrame (afterFrame q.2))
  let t := firstFrame (afterFrame x)
  let y := matchInput x u c
  (bitDecode (α := MultipleChoiceMatchingInstance) x).isSome &&
    (bitDecode (α := List Edge) u).isSome && (bitDecode (α := Conflicts) c).isSome &&
    twoSides (firstFrame x) (afterFrame (afterFrame x)) && aligned t u && coverCheck t c &&
    GraphColoring.Verification.gcCheck (graphInput x u) g &&
    decide (w.length ≤ p.eval y.length) && R (y, w)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := F.comp readBits
  have z := A.comp readBits
  have u := z.comp F
  have c := (z.comp A).comp F
  have g := ((z.comp A).comp A).comp F
  have w := ((z.comp A).comp A).comp A
  have n := x.comp F
  have t := (x.comp A).comp F
  have k := (x.comp A).comp A
  have y := polyPack n (polyPack u (polyPack c k))
  have inst : PolyDecodable MultipleChoiceMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
  have ep : PolyDecodable Edge := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have sides := combine Bool.and (polyNotB (k.comp polyIsEmpty))
    (polyNatEq (polyAppend (polyConst [false]) k) n)
  have gc := (polyPair (polyPack n (polyPack u (polyConst (bitEncode (2 : ℕ))))) g).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have bound := (polyPair (y.comp (polySize p)) w).comp polyLengthLe
  have dataOk := combine Bool.and (combine Bool.and (inst _ x) (polyDecodable_list ep _ u))
    (polyDecodable_list (polyDecodable_prod ep ep) _ c)
  have checks := combine Bool.and (combine Bool.and (combine Bool.and dataOk sides)
    (polyAligned t u)) (polyCoverCheck t c)
  have h := combine Bool.and (combine Bool.and (combine Bool.and checks gc) bound)
    ((polyPair y w).comp hR)
  refine polyFromRaw h ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, List.cons_append, List.nil_append, verify, matchInput, graphInput,
    twoSides]
  rfl

/-! ### Size of a certificate -/

private theorem framedList_bound {α : Type} [BitstringEncoding α] (L : List α) (b : ℕ)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ b) :
    (bitEncode L).length ≤ L.length * (2 * b + 1) := by
  induction L with
  | nil => simp [show bitEncode ([] : List α) = [] from rfl]
  | cons a L ih =>
    have ha := h a (by simp)
    specialize ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons]
    nlinarith

private noncomputable def overhead : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X + 1) ^ 3

-- Bound both the auxiliary matching instance and the part of the witness preceding its
-- NP certificate. The vertex count is binary: we bound its bit size, not its value.
private theorem overhead_bound {x : Bits} {i : MultipleChoiceMatchingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {cs : List Edge}
    (hl : cs.length = (edgeList i).length)
    (hb : ∀ a ∈ cs, a.1 < 2 * (edgeList i).length ∧ a.2 < 2 * (edgeList i).length) :
    let u := bitEncode (edgeList i)
    let c := bitEncode (conflicts i.2.1)
    (matchInput x u c).length ≤ overhead.eval x.length ∧
      (delimit u).length + (delimit c).length + (delimit (bitEncode cs)).length ≤
        overhead.eval x.length := by
  have ht : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have he : (edgeList i).length ≤ x.length := by simpa [edgeList] using ht
  have hn : i.1.size ≤ x.length + 1 := by
    have de : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, de,
      BinaryNatEncoding.length_encodeNat] at hn
    have := length_frames x
    omega
  have pair : ∀ a ∈ edgeList i, (bitEncode a).length ≤ 3 * x.length + 4 := by
    intro a ha
    have h := hw.1.2.1 a ha
    have h₁ := Nat.size_le_size h.1.le
    have h₂ := Nat.size_le_size h.2.1.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hc : (conflicts i.2.1).length ≤ x.length * x.length := by
    unfold conflicts
    rw [List.length_map]
    apply (List.length_filter_le _ _).trans
    rw [List.length_product]
    exact Nat.mul_le_mul ht ht
  have cp : ∀ a ∈ conflicts i.2.1, (bitEncode a).length ≤ 9 * x.length + 13 := by
    intro a ha
    obtain ⟨e, he, f, hf, -, -, rfl⟩ := mem_conflicts.mp ha
    have h₁ := pair (ends e) (List.mem_map_of_mem he)
    have h₂ := pair (ends f) (List.mem_map_of_mem hf)
    change (delimit (bitEncode (ends e)) ++ bitEncode (ends f)).length ≤ _
    rw [List.length_append, length_delimit]
    omega
  have hu := (framedList_bound _ _ pair).trans (Nat.mul_le_mul_right _ he)
  have hv := (framedList_bound _ _ cp).trans (Nat.mul_le_mul_right _ hc)
  have hg := (GraphColoring.Verification.witness_length_le _ _ hb).trans
    (Nat.mul_le_mul (hl.le.trans he) (Nat.add_le_add_right (Nat.mul_le_mul_left 6
      (Nat.mul_le_mul_left 2 he)) 3))
  have hn' : (firstFrame x).length ≤ x.length := by have := length_frames x; omega
  have hk := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
  simp only [matchInput, List.length_append, length_delimit, overhead, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  constructor <;> nlinarith only [hu, hv, hg, hn', hk, Nat.zero_le x.length,
    Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-- **MULTIPLE CHOICE MATCHING belongs to NP for bipartite graphs, classes of at most 2 edges and
`K = |V|/2`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem multipleChoiceMatchingBipartite_mem_NP :
    multipleChoiceMatchingBipartiteDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := MatchingWithConflictPairs.matchingWithConflictPairs_mem_NP
  refine ⟨overhead + p.comp overhead, verify p R, polyVerify p hR, fun x => ?_⟩
  cases hx : bitDecode (α := MultipleChoiceMatchingInstance) x with
  | none => simp [multipleChoiceMatchingBipartiteDec, hx, verify]
  | some i =>
    simp only [multipleChoiceMatchingBipartiteDec, hx, decide_eq_true_eq]
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨ht, hk⟩ := decode_pair_fields hr
    have hs : twoSides (firstFrame x) (afterFrame (afterFrame x)) = true ↔
        0 < i.2.2 ∧ 2 * i.2.2 = i.1 := by
      rw [twoSides_iff, (Option.some.inj hn : decodeNat (firstFrame x) = i.1),
        (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2)]
    constructor
    · rintro ⟨hw, hf⟩
      let u := bitEncode (edgeList i)
      let c := bitEncode (conflicts i.2.1)
      have hu : bitDecode u = some (edgeList i) := bitDecode_bitEncode _
      have hc : bitDecode c = some (conflicts i.2.1) := bitDecode_bitEncode _
      obtain ⟨cs, hcs, hl, hb⟩ := GraphColoring.Verification.complete
        (n := i.1) (K := 2) (es := edgeList i) ⟨hw.1.1, hw.1.2.1⟩ hw.2.1
      have hg : GraphColoring.Verification.gcCheck (graphInput x u) (bitEncode cs) = true := by
        rw [GraphColoring.Verification.gcCheck, graphInput_decode hx hu, bitDecode_bitEncode]
        exact hcs
      have hy : MatchingWithConflictPairs.matchingWithConflictPairsDec (matchInput x u c) =
          true := by
        simp only [MatchingWithConflictPairs.matchingWithConflictPairsDec,
          matchInput_decode hx hu hc, decide_eq_true_eq]
        exact to_target hw hf
      obtain ⟨w, hwlen, hwR⟩ := (spec _).mp hy
      refine ⟨delimit u ++ (delimit c ++ (delimit (bitEncode cs) ++ w)), ?_, ?_⟩
      · obtain ⟨hylen, hzlen⟩ := overhead_bound hx hw hl hb
        have hw' := hwlen.trans (TM2Composition.eval_mono p hylen)
        rw [Polynomial.eval_add, Polynomial.eval_comp]
        simp only [List.length_append, ← Nat.add_assoc]
        exact Nat.add_le_add hzlen hw'
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hu, hc,
          Option.isSome_some, Bool.and_eq_true, true_and, hs, aligned_iff ht hu,
          coverCheck_iff ht hc, hg, hwR, and_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hw.1.2.2, hw.2.2.2⟩, rfl⟩, covers_conflicts hw.2.2.1⟩, hwlen⟩
    · rintro ⟨z, -, hz⟩
      simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, hs,
        decide_eq_true_eq] at hz
      obtain ⟨⟨⟨⟨⟨⟨⟨hu, hc⟩, ⟨hpos, htwice⟩⟩, ha⟩, hcov⟩, hg⟩, hlen⟩, hw⟩ := hz
      obtain ⟨E, he⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hc
      obtain rfl := (aligned_iff ht he).mp ha
      have cov := (coverCheck_iff ht hC).mp hcov
      have hy := (spec _).mpr ⟨_, hlen, hw⟩
      simp only [MatchingWithConflictPairs.matchingWithConflictPairsDec,
        matchInput_decode hx he hC, decide_eq_true_eq] at hy
      cases hcs : bitDecode (α := List Edge) (firstFrame (afterFrame (afterFrame z))) with
      | none => simp [GraphColoring.Verification.gcCheck, graphInput_decode hx he, hcs] at hg
      | some cs =>
        have hok : GraphColoring.Verification.ok i.1 2 (edgeList i) cs = true := by
          simpa [GraphColoring.Verification.gcCheck, graphInput_decode hx he, hcs] using hg
        have h := GraphColoring.Verification.sound hok
        exact ⟨⟨⟨h.1.1, h.1.2, hpos⟩, h.2, class_bound h.1.1 cov, htwice⟩, from_target cov hy.2⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
