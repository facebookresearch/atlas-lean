/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic

/-!
# ACHROMATIC NUMBER OF COGRAPHS belongs to NP

The certificate gives the number `q` of colors and the color pairs `C` of the edges in order.
The GRAPH COLORING verifier checks consistency and properness. To check completeness, scan
zero and one color from each pair, choosing the nonzero one whenever the pair contains zero.
For each scanned color require that its successor, if below `q`, occurs paired with zero.
Thus every color below `q` is scanned, and we can check all distinct pairs by two such scans.
In particular `q ≤ |C| + 1`. Neither the vertex count nor `q`, both binary, is a loop bound.

The induced-subgraph test applies to the four-vertex path since it has no isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open AchromaticNumber (AchromaticNumberInstance AchromaticNumberFeasible)
open GraphColoring.Verification (ok gcCheck recs colorOf)
open GraphHomomorphismIdentification (recs_colors ok_map sameEdgeRaw sameEdgeRaw_eq polySameEdgeRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

@[expose] public section

/-- Well-formedness of an instance: a well-formed ACHROMATIC NUMBER instance whose graph is
a cograph (no induced path on four vertices), with `0 < K`. -/
def WellFormed (i : AchromaticNumberInstance) : Prop :=
  AchromaticNumber.WellFormed i ∧
    ¬ (SimpleGraph.pathGraph 4).IsIndContained (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    0 < i.2.2

open Classical in
/-- ACHROMATIC NUMBER OF COGRAPHS as a decision problem over bitstrings. -/
noncomputable def achromaticNumberCographsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AchromaticNumberInstance) x with
  | some i => decide (WellFormed i ∧ AchromaticNumber.AchromaticNumberFeasible i)
  | none => false

end

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-! ### A short list covering the palette -/

private def colors (C : Pairs) := 0 :: C.map fun p => if p.1 = 0 then p.2 else p.1

private def HasPair (C : Pairs) (a b : ℕ) := ∃ p ∈ C, s(a, b) = s(p.1, p.2)

private def Spans (q : ℕ) (C : Pairs) :=
  ∀ a ∈ colors C, (a + 1 < q → HasPair C (a + 1) 0) ∧
    ∀ b ∈ colors C, a ≠ b → HasPair C a b

private theorem mem_colors {q : ℕ} {C : Pairs} (hs : Spans q C) {a : ℕ} (ha : a < q) :
    a ∈ colors C := by
  induction a with
  | zero => exact List.mem_cons_self
  | succ a ih =>
    obtain ⟨⟨u, v⟩, h, he⟩ := (hs a (ih (by omega))).1 ha
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨(u, v), h, ?_⟩
    dsimp only at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem hasPair_map (E : Pairs) (f : ℕ → ℕ) (a b : ℕ) :
    HasPair (E.map fun e => (f e.1, f e.2)) a b ↔
      ∃ e ∈ E, (f e.1 = a ∧ f e.2 = b) ∨ (f e.1 = b ∧ f e.2 = a) := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact ⟨e, he, Sym2.eq_iff.mp h.symm⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, List.mem_map_of_mem he, (Sym2.eq_iff.mpr h).symm⟩

private theorem certificate {n K : ℕ} {E : Pairs} (hw : AchromaticNumber.WellFormed (n, E, K))
    (hk : 0 < K) (hf : AchromaticNumberFeasible (n, E, K)) :
    0 < n ∧ ∃ q C, K ≤ q ∧ ok n q E C = true ∧ Spans q C := by
  obtain ⟨q, hq, L, -, hb, hu, hp, hc⟩ := hf
  have hpos : 0 < q := hk.trans_le hq
  obtain ⟨v, hv, -⟩ := hu 0 hpos
  let f := fun v => L.getD v 0
  let C := E.map fun e => (f e.1, f e.2)
  have hg : ∀ e ∈ E, f e.1 < q ∧ f e.2 < q ∧ f e.1 ≠ f e.2 := fun e he =>
    ⟨hb _ (hw.2 e he).1, hb _ (hw.2 e he).2.1, hp e he⟩
  have hlt : ∀ a ∈ colors C, a < q := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact hpos
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp'
    split
    · exact (hg e he).2.1
    · exact (hg e he).1
  have ho := ok_map (K := q) hw (.inr hpos.ne') f hg
  refine ⟨Nat.zero_lt_of_lt hv, q, C, hq, ho, fun a ha => ?_⟩
  exact ⟨fun h => (hasPair_map E f _ _).mpr (hc _ h 0 hpos (by omega)),
    fun b hb' h => (hasPair_map E f _ _).mpr (hc a (hlt a ha) b (hlt b hb') h)⟩

private theorem feasible {n K q : ℕ} {E C : Pairs} (hn : 0 < n) (hk : 0 < K) (hq : K ≤ q)
    (ho : ok n q E C = true) (hs : Spans q C) : AchromaticNumberFeasible (n, E, K) := by
  have hw := (GraphColoring.Verification.sound ho).1
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho
  obtain ⟨⟨⟨hlen, -⟩, hsingle⟩, hp⟩ := ho
  let L := (List.range n).map (colorOf (recs E C))
  let f := fun i => L.getD i 0
  have hget (v : ℕ) (hv : v < n) : f v = colorOf (recs E C) v := by
    unfold f
    rw [List.getD_eq_getElem _ _ (by simpa [L] using hv)]
    simp [L]
  have hb (v : ℕ) (hv : v < n) : f v < q := (hget v hv) ▸
    GraphColoring.Verification.colorOf_lt hsingle (hk.trans_le hq) v
  have hr (r) (h : r ∈ recs E C) : f r.1 = r.2.2.1 ∧ f r.2.1 = r.2.2.2 := by
    obtain ⟨hu, hv, -⟩ := (GraphColoring.Verification.single_iff _ _ _).mp (hsingle r h)
    rw [hget _ hu, hget _ hv]
    exact GraphColoring.Verification.colorOf_rec hsingle hp h
  have hmap : E.map (fun e => (f e.1, f e.2)) = C := by
    refine Eq.trans ?_ (recs_colors hlen)
    conv_lhs => rw [← GraphColoring.Verification.map_recs E C hlen, List.map_map]
    exact List.map_congr_left fun r h => Prod.ext (hr r h).1 (hr r h).2
  have hc (a : ℕ) (ha : a < q) (b : ℕ) (hb : b < q) (h : a ≠ b) :=
    (hasPair_map E f a b).mp (hmap.symm ▸ (hs a (mem_colors hs ha)).2 b (mem_colors hs hb) h)
  refine ⟨q, hq, L, by simp [L], hb, ?_, ?_, hc⟩
  · intro a ha
    by_cases h : a = f 0
    · exact ⟨0, hn, h.symm⟩
    obtain ⟨e, he, ⟨h₁, -⟩ | ⟨-, h₂⟩⟩ := hc a ha (f 0) (hb 0 hn) h
    · exact ⟨_, (hw.2 e he).1, h₁⟩
    · exact ⟨_, (hw.2 e he).2.1, h₂⟩
  · intro e he
    obtain ⟨r, h, h₁, h₂⟩ := GraphColoring.Verification.mem_es hlen he
    change f e.1 ≠ f e.2
    rw [← h₁, ← h₂, (hr r h).1, (hr r h).2]
    exact ((GraphColoring.Verification.single_iff _ _ _).mp (hsingle r h)).2.2.2.2.2

/-! ### Checking the colors on the encoded list -/

-- Scan exactly the entries of `colors C`, carrying a context `r`.
private def eachColor (P : Bits → Bits → Bool) (r cs : Bits) : Bool :=
  P r [] && allF (fun t p => P t (if decide (decodeNat (firstFrame p) = 0)
    then afterFrame p else firstFrame p)) r cs

private theorem eachColor_iff {P : Bits → Bits → Bool} {Q : ℕ → Prop} {r cs : Bits} {C : Pairs}
    (hd : bitDecode cs = some C) (hp : ∀ a, P r a = true ↔ Q (decodeNat a)) :
    eachColor P r cs = true ↔ ∀ a ∈ colors C, Q a := by
  classical
  unfold eachColor
  rw [allF_decode hd (Q := fun p => decide (Q (if p.1 = 0 then p.2 else p.1)))]
  · simp only [Bool.and_eq_true, hp, List.all_eq_true, decide_eq_true_eq, colors,
      List.forall_mem_cons, List.forall_mem_map]
    rfl
  · intro p e h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff, hp]
    simp only [apply_ite decodeNat, decide_eq_true_eq,
      show decodeNat (firstFrame p) = e.1 from Option.some.inj h₁,
      show decodeNat (afterFrame p) = e.2 from Option.some.inj h₂]

private theorem hasPair_iff {cs : Bits} {C : Pairs} (hd : bitDecode cs = some C) (a b : Bits) :
    anyF sameEdgeRaw (delimit a ++ b) cs = true ↔ HasPair C (decodeNat a) (decodeNat b) := by
  have hab : bitDecode (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  rw [anyF_decode hd (Q := fun p => decide (s(decodeNat a, decodeNat b) = s(p.1, p.2)))
    (fun _ _ h => sameEdgeRaw_eq hab h)]
  simp only [List.any_eq_true, decide_eq_true_eq, HasPair]

-- The context consists of a color `a` and the certificate's color pairs.
private def pairTest (t b : Bits) : Bool :=
  decide (decodeNat (firstFrame t) = decodeNat b) ||
    anyF sameEdgeRaw (delimit (firstFrame t) ++ b) (afterFrame t)

-- The context consists of the binary color count and the certificate's color pairs.
private def rowTest (t a : Bits) : Bool :=
  let next := encodeNat (decodeNat a + 1)
  (!decide (decodeNat next < decodeNat (firstFrame t)) ||
    anyF sameEdgeRaw (delimit next ++ []) (afterFrame t)) &&
    eachColor pairTest (delimit a ++ afterFrame t) (afterFrame t)

private theorem spans_iff {cs : Bits} {C : Pairs} (hd : bitDecode cs = some C) (k : Bits) :
    eachColor rowTest (delimit k ++ cs) cs = true ↔ Spans (decodeNat k) C := by
  apply eachColor_iff hd
  intro a
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, hasPair_iff hd, decode_encodeNat]
  refine and_congr (or_iff_not_imp_left.trans (by rw [not_not]; rfl)) ?_
  apply eachColor_iff hd
  intro b
  simp only [pairTest, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq,
    hasPair_iff hd, or_iff_not_imp_left, ne_eq]

-- The coloring part of the verifier; the forbidden induced path is checked separately.
private def verify (p : Bits × Bits) : Bool :=
  let N := firstFrame p.1
  let E := firstFrame (afterFrame p.1)
  let K := afterFrame (afterFrame p.1)
  let Q := firstFrame p.2
  let C := afterFrame p.2
  (bitDecode (α := AchromaticNumberInstance) p.1).isSome &&
    (bitDecode (α := ℕ × Pairs) p.2).isSome && decide (0 < decodeNat N) &&
    decide (0 < decodeNat K) && !decide (decodeNat Q < decodeNat K) &&
    gcCheck (delimit N ++ (delimit E ++ Q)) C && eachColor rowTest (delimit Q ++ C) C

private theorem verify_iff {x w : Bits} {n K q : ℕ} {E C : Pairs}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (q, C)) :
    verify (x, w) = true ↔ 0 < n ∧ 0 < K ∧ K ≤ q ∧ ok n q E C = true ∧ Spans q C := by
  obtain ⟨hn, he'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields he'
  obtain ⟨hq, hc⟩ := decode_pair_fields hw
  have hg : bitDecode (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame w)) = some (n, E, q) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, hq, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, gcCheck, hg, hc, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, true_and, not_lt, spans_iff hc,
    show decodeNat (firstFrame x) = n from Option.some.inj hn,
    show decodeNat (afterFrame (afterFrame x)) = K from Option.some.inj hk,
    show decodeNat (firstFrame w) = q from Option.some.inj hq, and_assoc]

/-! ### Polynomial running time -/

private theorem polyEachColor {P : Bits → Bits → Bool}
    (hp : ∀ {r a : Bits → Bits}, IsPolyTime r → IsPolyTime a → IsPolyTime fun s => P (r s) (a s))
    {r cs : Bits → Bits} (hr : IsPolyTime r) (hc : IsPolyTime cs) :
    IsPolyTime fun s => eachColor P (r s) (cs s) := by
  have h₁ := polyAfterFrame.comp polyFirstFrame
  have h₂ := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (hp hr (polyConst []))
    (polyAllF (P := fun t p => P t (if decide (decodeNat (firstFrame p) = 0)
      then afterFrame p else firstFrame p))
      (hp polyFirstFrame (polyIte (polyNatEq h₁ (polyConst [])) h₂ h₁)) hr hc)

private theorem polyPairTest {t b : Bits → Bits} (ht : IsPolyTime t) (hb : IsPolyTime b) :
    IsPolyTime fun s => pairTest (t s) (b s) :=
  combine Bool.or (polyNatEq (ht.comp polyFirstFrame) hb)
    (polyAnyF polySameEdgeRaw (polyPack (ht.comp polyFirstFrame) hb) (ht.comp polyAfterFrame))

private theorem polyRowTest {t a : Bits → Bits} (ht : IsPolyTime t) (ha : IsPolyTime a) :
    IsPolyTime fun s => rowTest (t s) (a s) := by
  have hn : IsPolyTime fun s => encodeNat (decodeNat (a s) + 1) := by
    simpa only [decode_encodeNat] using polyEncodeAdd ha (polyConst (encodeNat 1))
  have hc := ht.comp polyAfterFrame
  exact combine Bool.and (combine Bool.or (polyNotB (polyNatLt hn (ht.comp polyFirstFrame)))
    (polyAnyF polySameEdgeRaw (polyPack hn (polyConst [])) hc))
    (polyEachColor polyPairTest (polyPack ha hc) hc)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hq := hw.comp polyFirstFrame
  have hc := hw.comp polyAfterFrame
  have hp : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable AchromaticNumberInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hd := combine Bool.and (hi _ hx) (polyDecodable_prod polyDecodable_nat hp _ hw)
  have hb := combine Bool.and (combine Bool.and (combine Bool.and hd (polyNatLt (polyConst []) hn))
    (polyNatLt (polyConst []) hk)) (polyNotB (polyNatLt hq hk))
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hq)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and hb hg)
    (polyEachColor polyRowTest (polyPack hq hc) hc)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, show decodeNat [] = 0 from rfl]

/-! ### Certificate length and membership -/

private theorem short {x : Bits} {n K q : ℕ} {E C : Pairs}
    (hx : bitDecode x = some (n, E, K)) (ho : ok n q E C = true) (hs : Spans q C) :
    (bitEncode (q, C)).length ≤ 15 * (x.length + 1) ^ 2 := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho
  obtain ⟨⟨⟨he, -⟩, hsingle⟩, -⟩ := ho
  have hc : C.length ≤ x.length := he ▸ decoded_middle_list_length_le hx
  have hsub : Finset.range q ⊆ (colors C).toFinset := fun _ h =>
    List.mem_toFinset.mpr (mem_colors hs (Finset.mem_range.mp h))
  have hq : q ≤ C.length + 1 := by
    simpa [colors] using (Finset.card_le_card hsub).trans (List.toFinset_card_le (colors C))
  have hb : ∀ p ∈ C, p.1 < q ∧ p.2 < q := by
    intro p hp
    rw [← recs_colors he] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨-, -, h₁, h₂, -⟩ := (GraphColoring.Verification.single_iff _ _ _).mp (hsingle r hr)
    exact ⟨h₁, h₂⟩
  have hsize : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlen := GraphColoring.Verification.witness_length_le C q hb
  change (delimit (bitEncode q) ++ bitEncode C).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul hc (show 6 * q + 3 ≤ 6 * (x.length + 1) + 3 by omega)]

/-- **ACHROMATIC NUMBER OF COGRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem achromaticNumberCographs_mem_NP :
    achromaticNumberCographsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨path, ht, hpath⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (SimpleGraph.pathGraph 4) (by decide)
  refine ⟨GraphColoring.Verification.witnessBound, fun p => verify p && !path p.1,
    StreamScan.polyCombinePair polyVerify (Cslib.Complexity.isPolyTime_fst.comp (polyNotB ht)),
    fun x => ?_⟩
  rw [GraphColoring.Verification.eval_witnessBound]
  cases hx : bitDecode (α := AchromaticNumberInstance) x with
  | none => simp [achromaticNumberCographsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [achromaticNumberCographsDec, hx, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true]
    constructor
    · rintro ⟨⟨hw, hnopath, hk⟩, hf⟩
      obtain ⟨hn, q, C, hq, ho, hs⟩ := certificate hw hk hf
      exact ⟨bitEncode (q, C), short hx ho hs,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hn, hk, hq, ho, hs⟩,
        fun h => hnopath ((hpath x (n, E, K) hx hw).mp h)⟩
    · rintro ⟨w, -, hv, hnopath⟩
      cases hw : bitDecode (α := ℕ × Pairs) w with
      | none => simp [verify, hw] at hv
      | some t =>
        obtain ⟨q, C⟩ := t
        obtain ⟨hn, hk, hq, ho, hs⟩ := (verify_iff hx hw).mp hv
        have hg : GraphColoring.WellFormed (n, E, K) := (GraphColoring.Verification.sound ho).1
        exact ⟨⟨hg, fun h => hnopath ((hpath x (n, E, K) hx hg).mpr h), hk⟩,
          feasible hn hk hq ho hs⟩

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs
