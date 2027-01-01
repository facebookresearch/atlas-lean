/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphsSatDecPolyManyOneRedPrecoloringExtensionIntervalGraphs
public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# Precoloring extension on interval graphs belongs to NP
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs

open PrecoloringExtension (PrecoloringExtensionInstance)
open IntervalGraphCompletion (IsIntervalGraph)

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyFromRaw)
open PrecoloringExtension (precoloringExtensionDec PrecoloringExtensionFeasible)

private abbrev Bits := List Bool
private abbrev Endpoints := ℕ × ℕ

private def overlaps (a b : Endpoints) : Prop := a.1 ≤ b.2 ∧ b.1 ≤ a.2

private theorem closed_overlap {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, hcx, hxd⟩
    exact ⟨hax.trans hxd, hcx.trans hxb⟩
  · rintro ⟨had, hcb⟩
    exact ⟨max a c, ⟨le_max_left _ _, max_le ha hcb⟩, le_max_right _ _, max_le had hc⟩

-- Counting only left endpoints suffices: the left endpoint itself witnesses strict inclusion.
private theorem compress {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsIntervalGraph G) :
    ∃ f : Fin n → Endpoints, (∀ v, (f v).1 < 2 * n ∧ (f v).2 < 2 * n ∧ (f v).1 ≤ (f v).2) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ overlaps (f u) (f v)) := by
  obtain ⟨l, r, hl, ha⟩ := h
  let active (x : ℝ) := Finset.univ.filter fun u => l u ≤ x
  have mono : Monotone active := by
    intro x y hxy u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hu).2 hxy⟩
  have cmp (u v : Fin n) : (active (l u)).card ≤ (active (r v)).card ↔ l u ≤ r v := by
    refine ⟨fun hle => le_of_not_gt fun hgt => ?_, fun hle => Finset.card_le_card (mono hle)⟩
    apply (not_lt_of_ge hle)
    refine Finset.card_lt_card ⟨mono hgt.le, fun hsub => ?_⟩
    have hu : u ∈ active (l u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    exact hgt.not_ge (Finset.mem_filter.mp (hsub hu)).2
  refine ⟨fun v => ((active (l v)).card, (active (r v)).card), fun v => ?_, fun u v huv => ?_⟩
  · have bound (x : ℝ) : (active x).card < 2 * n := by
      have hle : (active x).card ≤ n := by simpa using (active x).card_le_univ
      have := v.isLt
      omega
    exact ⟨bound _, bound _, (cmp v v).mpr (hl v)⟩
  · rw [ha u v huv, closed_overlap (hl u) (hl v)]
    exact and_congr (cmp u v).symm (cmp v u).symm

private theorem wellFormed_iff {i : PrecoloringExtensionInstance}
    (hw : PrecoloringExtension.WellFormed i) (hf : PrecoloringExtensionFeasible i) :
    WellFormed i ↔ 0 < i.2.2.2 ∧ IsIntervalGraph (edgeGraph i.1 i.2.1) := by
  refine ⟨fun h => ⟨h.2.2.1, h.2.1⟩, fun ⟨hk, hg⟩ => ⟨hw, hg, hk, ?_, ?_⟩⟩
  · obtain ⟨c, -, hlt, heq, -⟩ := hf
    intro v hv
    have := hlt v hv
    have := heq v hv
    omega
  · obtain ⟨c, -, -, heq, hne⟩ := hf
    intro e he hu h
    obtain ⟨ha, hb, -⟩ := hw.2.1 e he
    apply hne e he
    rw [heq _ ha hu, heq _ hb (h ▸ hu), h]

/-! ### Comparing the interval table with the input graph -/

private def vertexCode {n : ℕ} (u : Fin n) : Bits := encodeNat u.val

private def isArc (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))

private def listed (E u v : Bits) : Bool :=
  decide (decodeNat u = decodeNat v) || anyF isArc (delimit u ++ v) E ||
    anyF isArc (delimit v ++ u) E

private theorem listed_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    {n : ℕ} (u v : Fin n) : listed E (vertexCode u) (vertexCode v) = true ↔
      u = v ∨ (edgeGraph n es).Adj u v := by
  have arc (a b : Fin n) : anyF isArc (delimit (vertexCode a) ++ vertexCode b) E = true ↔
      (a.val, b.val) ∈ es := by
    rw [anyF_decode (Q := fun p => decide (p = (a.val, b.val))) he]
    · simp [List.any_eq_true]
    · intro z p hz
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hz
      simp [isArc, vertexCode, Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]
  simp only [listed, Bool.or_eq_true, arc, decide_eq_true_eq, edgeGraph, SimpleGraph.fromRel_adj]
  simp only [vertexCode, decode_encodeNat, Fin.ext_iff]
  tauto

private theorem polyListed {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => listed (E s) (u s) (v s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have arc : IsPolyTime fun s => isArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g))
  exact combine Bool.or (combine Bool.or (polyNatEq hu hv) (polyAnyF arc (polyPack hu hv) he))
    (polyAnyF arc (polyPack hv hu) he)

private def indices (t : Bits) : Bits := bitEncode (List.range (frameMarks t).length)

private def label (t u : Bits) : Endpoints :=
  let p := frameAt u t
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

-- The diagonal checks nonempty intervals; off the diagonal we check adjacency both ways.
private def compareAt (c v : Bits) : Bool :=
  let u := firstFrame c
  let E := firstFrame (afterFrame c)
  let t := afterFrame (afterFrame c)
  let a := label t u
  let b := label t v
  listed E u v == (!decide (b.2 < a.1) && !decide (a.2 < b.1))

private def row (c u : Bits) : Bool :=
  allF compareAt (delimit u ++ afterFrame c) (firstFrame c)

private def check (x t : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame (afterFrame x))
  let vs := indices t
  !K.isEmpty && (bitDecode (α := List Endpoints) t).isSome && frameCountEq (firstFrame x) vs &&
    allF row (delimit vs ++ (delimit E ++ t)) vs

private theorem polyIndices : IsPolyTime indices := by
  have hm : IsPolyTime frameMarks := StreamScan.polyScan _ _ _
  have h := polyTabulate hm polyFirstFrame (f := fun u _ => delimit (encodeNat u.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  convert h using 2 with t
  change ((((List.range (frameMarks t).length).map encodeNat).map delimit).flatten) = _
  simp only [List.length_replicate, List.map_map, List.flatMap_def, Function.comp_def]

private theorem polyCompareAt : IsPolyTime fun s => compareAt (firstFrame s) (afterFrame s) := by
  have u := polyFirstFrame.comp polyFirstFrame
  have v := polyAfterFrame
  have r := polyFirstFrame.comp polyAfterFrame
  have a := polyFrameAt u (r.comp polyAfterFrame)
  have b := polyFrameAt v (r.comp polyAfterFrame)
  exact combine (· == ·) (polyListed (r.comp polyFirstFrame) u v)
    (combine Bool.and (polyNotB (polyNatLt (b.comp polyAfterFrame) (a.comp polyFirstFrame)))
      (polyNotB (polyNatLt (a.comp polyAfterFrame) (b.comp polyFirstFrame))))

private theorem polyCheck {x t : Bits → Bits} (hx : IsPolyTime x) (ht : IsPolyTime t) :
    IsPolyTime fun s => check (x s) (t s) := by
  have a := polyAfterFrame
  have f := polyFirstFrame
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF polyCompareAt (polyPack a (f.comp a)) (f.comp f)
  have vs := ht.comp polyIndices
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hk := polyNotB ((((hx.comp a).comp a).comp a).comp polyIsEmpty)
  exact combine Bool.and (combine Bool.and (combine Bool.and hk (hd _ ht))
    (polyFrameCountEq (hx.comp f) vs))
    (polyAllF hr (polyPack vs (polyPack ((hx.comp a).comp f) ht)) vs)

private theorem all_indices {t : Bits} {n : ℕ} (h : (frameMarks t).length = n)
    (P : Bits → Bits → Bool) (c : Bits) :
    allF P c (indices t) = true ↔ ∀ u : Fin n, P c (vertexCode u) = true := by
  unfold indices
  rw [h]
  change allF P c (((List.range n).map encodeNat).map delimit).flatten = true ↔ _
  rw [allF, undelimitBlocks_flatten_delimit]
  simp [List.all_eq_true, Fin.forall_iff, vertexCode]

private theorem check_iff {x : Bits} {i : PrecoloringExtensionInstance}
    (hx : bitDecode x = some i) (t : Bits) :
    check x t = true ↔ 0 < i.2.2.2 ∧ (bitDecode (α := List Endpoints) t).isSome = true ∧
      (frameMarks t).length = i.1 ∧ ∀ u v : Fin i.1,
        (u = v ∨ (edgeGraph i.1 i.2.1).Adj u v) ↔
          overlaps (label t (vertexCode u)) (label t (vertexCode v)) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hp⟩ := decode_pair_fields hr
  obtain ⟨_, hk⟩ := decode_pair_fields hp
  have hK : (afterFrame (afterFrame (afterFrame x))).isEmpty = false ↔ 0 < i.2.2.2 := by
    rw [Bool.eq_false_iff, Ne, List.isEmpty_iff, ← Option.some.inj hk, Nat.pos_iff_ne_zero,
      Ne, decodeNat_eq_zero_iff]
  have hc : frameCountEq (firstFrame x) (indices t) = decide ((frameMarks t).length = i.1) := by
    rw [indices, frameCountEq_decode (bitDecode_bitEncode _), List.length_range, Option.some.inj hn]
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', hK, hc, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [all_indices h]
  refine forall_congr' fun u => ?_
  simp only [row, firstFrame_delimit, afterFrame_delimit, all_indices h]
  refine forall_congr' fun v => ?_
  simp only [compareAt, firstFrame_delimit, afterFrame_delimit, beq_iff_eq]
  rw [Bool.eq_iff_iff, listed_iff he]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, overlaps]

private theorem sound {x t : Bits} {i : PrecoloringExtensionInstance}
    (hx : bitDecode x = some i) (h : check x t = true) :
    0 < i.2.2.2 ∧ IsIntervalGraph (edgeGraph i.1 i.2.1) := by
  obtain ⟨hk, -, -, hm⟩ := (check_iff hx t).mp h
  let f (u : Fin i.1) := label t (vertexCode u)
  have ht (u : Fin i.1) : ((f u).1 : ℝ) ≤ (f u).2 :=
    Nat.cast_le.mpr ((hm u u).mp (Or.inl rfl)).1
  refine ⟨hk, fun u => (f u).1, fun u => (f u).2, ht, fun u v huv => ?_⟩
  rw [closed_overlap (ht u) (ht v), Nat.cast_le, Nat.cast_le]
  exact (or_iff_right huv).symm.trans (hm u v)

private theorem label_ofFn {n : ℕ} (f : Fin n → Endpoints) (u : Fin n) :
    label (bitEncode (List.ofFn f)) (vertexCode u) = f u := by
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn f)) (j := vertexCode u)
    (by simp [vertexCode])
  have hd : bitDecode (frameAt (vertexCode u) (bitEncode (List.ofFn f))) = some (f u) := by
    simpa [vertexCode] using h
  obtain ⟨hl, hr⟩ := decode_pair_fields hd
  exact Prod.ext (Option.some.inj hl) (Option.some.inj hr)

private theorem complete {x : Bits} {i : PrecoloringExtensionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    ∃ t, t.length ≤ x.length * (12 * x.length + 3) ∧ check x t = true := by
  obtain ⟨f, hb, ha⟩ := compress hw.2.1
  refine ⟨bitEncode (List.ofFn f), ?_, (check_iff hx _).mpr ⟨hw.2.2.1, ?_, ?_, ?_⟩⟩
  · have hn : i.1 ≤ x.length := hw.1.2.2 ▸
      (decoded_middle_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
    refine (GraphColoring.Verification.witness_length_le _ (2 * i.1) ?_).trans ?_
    · intro p hp
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨(hb v).1, (hb v).2.1⟩
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hn (by omega)
  · simp
  · change (frameMarks (((List.ofFn f).map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map, List.length_ofFn]
  · intro u v
    rw [label_ofFn, label_ofFn]
    by_cases h : u = v
    · subst v
      simp [overlaps, (hb u).2.2]
    exact (or_iff_right h).trans (ha u v h)

/-! ### Combining the two certificates -/

private def verify (bound : Bits → ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let w := firstFrame q.2
  decide (w.length ≤ bound q.1) && R (q.1, w) && check q.1 (afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hR : IsPolyTime R) :
    IsPolyTime (verify (fun x => p.eval x.length) R) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have c := polyAfterFrame.comp hu
  have w := c.comp polyFirstFrame
  have bound := (StreamScan.polyPair (x.comp (polySize p)) w).comp polyLengthLe
  have run := (StreamScan.polyPair x w).comp hR
  have extra := polyCheck x (c.comp polyAfterFrame)
  apply polyFromRaw (combine Bool.and (combine Bool.and bound run) extra)
  rintro ⟨a, b⟩
  have enc : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, List.length_replicate, verify]

/-- **PRECOLORING EXTENSION ON INTERVAL GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem precoloringExtensionIntervalGraphs_mem_NP :
    precoloringExtensionIntervalGraphsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := PrecoloringExtension.precoloringExtension_mem_NP
  refine ⟨Polynomial.C 2 * p + 1 + Polynomial.X * (Polynomial.C 12 * Polynomial.X + Polynomial.C 3),
    verify (fun x => p.eval x.length) R, polyVerify p hR, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := PrecoloringExtensionInstance) x with
    | none => simp [precoloringExtensionIntervalGraphsDec, hx] at h
    | some i =>
      simp only [precoloringExtensionIntervalGraphsDec, hx, decide_eq_true_eq] at h
      have hp : precoloringExtensionDec x = true := by
        simp only [precoloringExtensionDec, hx, decide_eq_true_eq]
        exact ⟨h.1.1, h.2⟩
      obtain ⟨w, hw, hr⟩ := (spec x).mp hp
      obtain ⟨t, ht, hc⟩ := complete hx h.1
      refine ⟨delimit w ++ t, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · simp [verify, hw, hr, hc]
  · rintro ⟨c, -, h⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := (spec x).mpr ⟨firstFrame c, h.1⟩
    cases hx : bitDecode (α := PrecoloringExtensionInstance) x with
    | none => simp [precoloringExtensionDec, hx] at hp
    | some i =>
      simp only [precoloringExtensionDec, hx, decide_eq_true_eq] at hp
      simp only [precoloringExtensionIntervalGraphsDec, hx, decide_eq_true_eq]
      exact ⟨(wellFormed_iff hp.1 hp.2).mpr (sound hx h.2), hp.2⟩

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs
