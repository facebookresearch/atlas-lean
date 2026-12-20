/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# L(2,1)-labeling with fixed span belongs to NP

The certificate lists the two endpoint labels of each edge, not a label for every vertex:
the binary vertex count can be exponentially larger than the input length. The sparse GRAPH
COLORING verifier checks well-formedness, consistency and the bound `K + 1`. On the same
certificate we check that some integer lies strictly between the labels on each edge and
that distinct neighbors of a vertex have different labels. Both tests use only comparisons
and loops over framed lists; the possible intermediate integers form a fixed list.

The argument works for every `K`. The lower bound `4` in `l21LabelingFixedSpan_mem_NP`
comes from the NP-completeness statement, not the membership argument.
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Extra conditions on the sparse coloring certificate -/

private def betweenLabels (ts : List ℕ) (a b : ℕ) : Bool :=
  ts.any fun t => decide (a < t) && decide (t < b)

private def gapCheck (K : ℕ) (r : Rec) : Bool :=
  betweenLabels (List.range K) r.2.2.1 r.2.2.2 || betweenLabels (List.range K) r.2.2.2 r.2.2.1

private theorem gapCheck_iff {K : ℕ} {r : Rec} (ha : r.2.2.1 < K + 1) (hb : r.2.2.2 < K + 1) :
    gapCheck K r = true ↔ r.2.2.1 + 2 ≤ r.2.2.2 ∨ r.2.2.2 + 2 ≤ r.2.2.1 := by
  simp only [gapCheck, betweenLabels, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨t, -, h, h'⟩ | ⟨t, -, h, h'⟩) <;> omega
  · rintro (h | h)
    · exact Or.inl ⟨r.2.2.1 + 1, by omega, by omega, by omega⟩
    · exact Or.inr ⟨r.2.2.2 + 1, by omega, by omega, by omega⟩

-- Edges from w to u and from z to v, with labels a at u and b at v.
private def forkOk (w u a z v b : ℕ) : Bool :=
  !decide (w = z) || decide (u = v) || !decide (a = b)

private theorem forkOk_iff (w u a z v b : ℕ) :
    forkOk w u a z v b = true ↔ (w = z → u ≠ v → a ≠ b) := by
  simp only [forkOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  tauto

-- Either end of either edge may be the common neighbor.
private def corners (r s : Rec) : Bool :=
  forkOk r.1 r.2.1 r.2.2.2 s.1 s.2.1 s.2.2.2 &&
  forkOk r.1 r.2.1 r.2.2.2 s.2.1 s.1 s.2.2.1 &&
  forkOk r.2.1 r.1 r.2.2.1 s.1 s.2.1 s.2.2.2 &&
  forkOk r.2.1 r.1 r.2.2.1 s.2.1 s.1 s.2.2.1

private def extra (K : ℕ) (rs : List Rec) : Bool :=
  rs.all fun r => gapCheck K r && rs.all (corners r)

private theorem check_sound {K n : ℕ} {es cs : List (ℕ × ℕ)}
    (hc : ok n (K + 1) es cs = true) (he : extra K (recs es cs) = true) :
    WellFormed (n, es) ∧ L21LabelingFixedSpanFeasible K (n, es) := by
  have hw : WellFormed (n, es) := (sound hc).1
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := hc
  simp only [extra, List.all_eq_true, Bool.and_eq_true] at he
  let rs := recs es cs
  let f : Fin n → Fin (K + 1) := fun u => ⟨colorOf rs u.val, colorOf_lt hs (Nat.succ_pos K) _⟩
  have record (u v : Fin n) (h : (Graph (n, es)).Adj u v) :
      ∃ r ∈ rs, (r.1 = u.val ∧ r.2.1 = v.val ∧ r.2.2.1 = (f u).val ∧ r.2.2.2 = (f v).val) ∨
        (r.1 = v.val ∧ r.2.1 = u.val ∧ r.2.2.1 = (f v).val ∧ r.2.2.2 = (f u).val) := by
    have listed (a b : Fin n) (hab : (a.val, b.val) ∈ es) :
        ∃ r ∈ rs, r.1 = a.val ∧ r.2.1 = b.val ∧ r.2.2.1 = (f a).val ∧ r.2.2.2 = (f b).val := by
      obtain ⟨r, hr, h₁, h₂⟩ := mem_es hlen hab
      obtain ⟨ca, cb⟩ := colorOf_rec hs hp hr
      rw [h₁] at ca
      rw [h₂] at cb
      exact ⟨r, hr, h₁, h₂, ca.symm, cb.symm⟩
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at h
    rcases h.2 with h | h
    · obtain ⟨r, hr, h'⟩ := listed u v h
      exact ⟨r, hr, Or.inl h'⟩
    · obtain ⟨r, hr, h'⟩ := listed v u h
      exact ⟨r, hr, Or.inr h'⟩
  refine ⟨hw, f, fun u v h => ?_, fun u v w huv hu hv => ?_⟩
  · obtain ⟨r, hr, hor⟩ := record u v h
    obtain ⟨-, -, ha, hb, -⟩ := (single_iff _ _ _).mp (hs r hr)
    have hg := (gapCheck_iff ha hb).mp (he r hr).1
    rcases hor with ⟨-, -, ha', hb'⟩ | ⟨-, -, ha', hb'⟩ <;> rw [ha', hb'] at hg
    · exact hg
    · exact hg.symm
  · obtain ⟨r, hr, hu'⟩ := record w u hu.symm
    obtain ⟨s, hs', hv'⟩ := record w v hv
    have h := (he r hr).2 s hs'
    simp only [corners, Bool.and_eq_true, forkOk_iff] at h
    have hne : u.val ≠ v.val := fun e => huv (Fin.ext e)
    change f u ≠ f v
    rw [Ne, Fin.ext_iff]
    grind

private theorem check_complete {K n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : L21LabelingFixedSpanFeasible K (n, es)) :
    ∃ cs, ok n (K + 1) es cs = true ∧ extra K (recs es cs) = true ∧
      (bitEncode cs).length ≤ es.length * (6 * (K + 1) + 3) := by
  obtain ⟨f, hadj, htwo⟩ := hf
  let g (u : ℕ) := if h : u < n then (f ⟨u, h⟩).val else 0
  let colors (e : ℕ × ℕ) := (g e.1, g e.2)
  have bound (u : ℕ) : g u < K + 1 := by
    unfold g
    split
    · exact Fin.isLt _
    · exact Nat.succ_pos K
  have edge (e : ℕ × ℕ) (he : e ∈ es) :
      (Graph (n, es)).Adj ⟨e.1, (hw.2 e he).1⟩ ⟨e.2, (hw.2 e he).2.1⟩ :=
    ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  have gap (e : ℕ × ℕ) (he : e ∈ es) : g e.1 + 2 ≤ g e.2 ∨ g e.2 + 2 ≤ g e.1 := by
    simpa only [g, (hw.2 e he).1, (hw.2 e he).2.1, ↓reduceDIte] using hadj _ _ (edge e he)
  have fork {w u z v : Fin n} (hu : (Graph (n, es)).Adj w u) (hv : (Graph (n, es)).Adj z v) :
      forkOk w.val u.val (g u.val) z.val v.val (g v.val) = true := by
    rw [forkOk_iff]
    intro h hne
    obtain rfl : w = z := Fin.ext h
    simp only [g, u.isLt, v.isLt, ↓reduceDIte]
    exact fun e => htwo u v w (fun he => hne (congrArg Fin.val he)) hu.symm hv (Fin.ext e)
  refine ⟨es.map colors, ?_, ?_, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, List.length_map, recs_map, List.all_eq_true,
      allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, by simp⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      have hg := gap e he
      exact (single_iff _ _ _).mpr ⟨(hw.2 e he).1, (hw.2 e he).2.1, bound _, bound _,
        (hw.2 e he).2.2.1, show g e.1 ≠ g e.2 by omega⟩
    · refine hw.1.imp_of_mem fun {e d} he hd hne => ?_
      rw [pairOk_iff]
      dsimp only [colors]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, congrArg g, congrArg g,
        congrArg g, congrArg g⟩
      apply (hw.2 d hd).2.2.2
      rwa [show (d.2, d.1) = e from Prod.ext h.1.symm h.2.symm]
  · rw [extra, recs_map, List.all_eq_true]
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rw [Bool.and_eq_true, gapCheck_iff (bound e.1) (bound e.2), List.all_eq_true]
    refine ⟨gap e he, fun s hs => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    simp only [corners, Bool.and_eq_true]
    exact ⟨⟨⟨fork (edge e he) (edge d hd), fork (edge e he) (edge d hd).symm⟩,
      fork (edge e he).symm (edge d hd)⟩, fork (edge e he).symm (edge d hd).symm⟩
  · rw [← List.length_map (f := colors) (as := es)]
    apply witness_length_le
    intro c hc
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨bound _, bound _⟩

/-! ### Running the two checks on the original bit strings -/

private def rawRecord (e c : List Bool) : Rec :=
  (decodeNat (firstFrame e), decodeNat (afterFrame e),
    decodeNat (firstFrame c), decodeNat (afterFrame c))

private def inner (p e c : List Bool) : Bool :=
  corners (rawRecord (firstFrame p) (afterFrame p)) (rawRecord e c)

private def outer (K : ℕ) (p e c : List Bool) : Bool :=
  gapCheck K (rawRecord e c) && all2 inner (delimit e ++ c) (firstFrame p) (afterFrame p)

private def extraRaw (K : ℕ) (E C : List Bool) : Bool :=
  all2 (outer K) (delimit E ++ C) E C

-- On two lists of the same length, a parallel scan reads exactly the coloring records.
private theorem allRecords {E C : List Bool} {es cs : List (ℕ × ℕ)}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hl : es.length = cs.length)
    {P : List Bool → List Bool → List Bool → Bool} {p : List Bool} {Q : Rec → Bool}
    (h : ∀ e c, P p e c = Q (rawRecord e c)) : all2 P p E C = (recs es cs).all Q := by
  let mk (x : (ℕ × ℕ) × (ℕ × ℕ)) : Rec := (x.1.1, x.1.2, x.2.1, x.2.2)
  have hr : recs es cs = (es.zip cs).map mk := by rw [List.map_zip_eq_zipWith]; rfl
  rw [hr, List.all_map, all2_decode hE hC (Q := fun e c => Q (mk (e, c))) fun e c a b he hc => by
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    obtain ⟨ha, hb⟩ := decode_pair_fields hc
    rw [h, rawRecord, (Option.some.inj hu : decodeNat (firstFrame e) = a.1),
      (Option.some.inj hv : decodeNat (afterFrame e) = a.2),
      (Option.some.inj ha : decodeNat (firstFrame c) = b.1),
      (Option.some.inj hb : decodeNat (afterFrame c) = b.2)]]
  rw [decide_eq_true hl, Bool.true_and]
  rfl

private theorem extraRaw_eq (K : ℕ) {E C : List Bool} {es cs : List (ℕ × ℕ)}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hl : es.length = cs.length) :
    extraRaw K E C = extra K (recs es cs) := by
  unfold extraRaw extra
  apply allRecords hE hC hl
  intro e c
  rw [outer, firstFrame_delimit, afterFrame_delimit]
  congr 1
  apply allRecords hE hC hl
  intro e' c'
  rw [inner, firstFrame_delimit, afterFrame_delimit]

private def coloringInput (K : ℕ) (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (K + 1))

private def verify (K : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := L21LabelingFixedSpanInstance) q.1).isSome &&
    gcCheck (coloringInput K q.1) q.2 && extraRaw K (afterFrame q.1) q.2

private theorem verify_iff (K : ℕ) {x w : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) : verify K (x, w) = true ↔
      ∃ cs, bitDecode w = some cs ∧ ok n (K + 1) es cs = true ∧ extra K (recs es cs) = true := by
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  have hi : bitDecode (coloringInput K x) = some (n, es, K + 1) := by
    simp only [coloringInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, hE, bitDecode_bitEncode, Option.map_some]
  unfold verify gcCheck
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [hx, hi]
  | some cs =>
    simp only [hx, hi, Option.isSome_some, Bool.true_and, Bool.and_eq_true, Option.some.injEq]
    by_cases h : ok n (K + 1) es cs = true
    · have hl : es.length = cs.length := by
        simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.1.1
      simp [extraRaw_eq K hE hw hl]
    · simp [h]

/-! ### Polynomial time -/

private theorem polyBetween (ts : List ℕ) {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime fun s => betweenLabels ts (decodeNat (a s)) (decodeNat (b s)) := by
  induction ts with
  | nil => exact polyHead (polyConst [])
  | cons t ts ih =>
    have ht := polyConst (encodeNat t)
    have hm := combine Bool.and (polyNatLt ha ht) (polyNatLt ht hb)
    simp only [decode_encodeNat] at hm
    exact combine Bool.or hm ih

private theorem polyFork {w u a z v b : List Bool → List Bool}
    (hw : IsPolyTime w) (hu : IsPolyTime u) (ha : IsPolyTime a)
    (hz : IsPolyTime z) (hv : IsPolyTime v) (hb : IsPolyTime b) :
    IsPolyTime fun s => forkOk (decodeNat (w s)) (decodeNat (u s)) (decodeNat (a s))
      (decodeNat (z s)) (decodeNat (v s)) (decodeNat (b s)) :=
  combine Bool.or (combine Bool.or (polyNotB (polyNatEq hw hz)) (polyNatEq hu hv))
    (polyNotB (polyNatEq ha hb))

private theorem polyExtra (K : ℕ) {E C : List Bool → List Bool} (he : IsPolyTime E)
    (hc : IsPolyTime C) : IsPolyTime fun s => extraRaw K (E s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := hA.comp hF
  have hC := hA.comp hA
  have hi : IsPolyTime fun s => inner (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hu := (hF.comp hF).comp hF
    have hv := (hF.comp hF).comp hA
    have ha := (hF.comp hA).comp hF
    have hb := (hF.comp hA).comp hA
    have hx := hE.comp hF
    have hy := hE.comp hA
    have hc' := hC.comp hF
    have hd := hC.comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyFork hu hv hb hx hy hd) (polyFork hu hv hb hy hx hc'))
      (polyFork hv hu ha hx hy hd)) (polyFork hv hu ha hy hx hc')
  have ho : IsPolyTime fun s => outer K (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.or (polyBetween (List.range K) (hC.comp hF) (hC.comp hA))
      (polyBetween (List.range K) (hC.comp hA) (hC.comp hF)))
      (polyAll2 hi (polyPack hE hC) (hF.comp hF) (hF.comp hA))
  exact polyAll2 ho (polyPack he hc) he hc

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable L21LabelingFixedSpanInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hy : IsPolyTime (coloringInput K) :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst (bitEncode (K + 1))))
  have hg := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hx.comp hy) hw).comp
    isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (hi _ hx) hg)
    (polyExtra K (hx.comp polyAfterFrame) hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

private theorem memNP (K : ℕ) : l21LabelingFixedSpanDec K ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * Polynomial.C (6 * (K + 1) + 3), verify K, polyVerify K, fun x => ?_⟩
  unfold l21LabelingFixedSpanDec
  cases hx : bitDecode (α := L21LabelingFixedSpanInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hc, he, hl⟩ := check_complete hw hf
      have hlen := Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
      exact ⟨bitEncode cs, hl.trans (Nat.mul_le_mul_right _ hlen),
        (verify_iff K hx).mpr ⟨cs, bitDecode_bitEncode _, hc, he⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨cs, -, hc, he⟩ := (verify_iff K hx).mp hv
      exact check_sound hc he

/-- **L(2,1)-LABELING WITH FIXED SPAN `K` belongs to NP for every fixed `K ≥ 4`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem l21LabelingFixedSpan_mem_NP (K : ℕ) (_hK : 4 ≤ K) :
    l21LabelingFixedSpanDec K ∈ Cslib.Complexity.NP :=
  memNP K

end MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan
