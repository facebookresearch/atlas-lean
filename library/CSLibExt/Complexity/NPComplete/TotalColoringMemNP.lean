/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# TOTAL COLORING belongs to NP

The first part of the certificate passes the GRAPH COLORING verifier on the same input.
This checks the edge list, including the absence of duplicates even for noncanonical encodings.
The second part lists incidences `((u, v), a, c)`: vertex `u` has color `a` and edge `{u, v}`
has color `c`. Each listed edge must be covered, and each incidence must have a reverse with
the same edge color and a different vertex color. Comparing incidences at the same vertex
checks that its color is consistent and distinct incident edges have different colors.

Two incidences per edge suffice. Isolated vertices can all use color zero, so even a vertex
count exponential in the input length does not force a long certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

private abbrev Incidence := (ℕ × ℕ) × ℕ × ℕ

private def covers (e : ℕ × ℕ) (r : Incidence) : Bool :=
  decide (r.1.1 = e.1) && decide (r.1.2 = e.2)

private def opposite (r t : Incidence) : Bool :=
  covers r.1.swap t && decide (r.2.2 = t.2.2) && !decide (r.2.1 = t.2.1)

private def compatible (r t : Incidence) : Bool :=
  !decide (r.1.1 = t.1.1) || (decide (r.2.1 = t.2.1) &&
    (decide (r.1.2 = t.1.2) || !decide (r.2.2 = t.2.2)))

private def colorsOk (K : ℕ) (r : Incidence) : Bool :=
  decide (r.2.1 < K) && decide (r.2.2 < K) && !decide (r.2.1 = r.2.2)

private def check (i : TotalColoringInstance) (R : List Incidence) : Bool :=
  !decide (i.2.2 = 0) && i.2.1.all (fun e => R.any (covers e)) && R.all (colorsOk i.2.2) &&
    R.all (fun r => R.any (opposite r)) && R.all (fun r => R.all (compatible r))

private theorem check_iff {i : TotalColoringInstance} {R : List Incidence} :
    check i R = true ↔ 0 < i.2.2 ∧ (∀ e ∈ i.2.1, ∃ r ∈ R, r.1 = e) ∧
      (∀ r ∈ R, r.2.1 < i.2.2 ∧ r.2.2 < i.2.2 ∧ r.2.1 ≠ r.2.2) ∧
      (∀ r ∈ R, ∃ t ∈ R, t.1 = r.1.swap ∧ r.2.2 = t.2.2 ∧ r.2.1 ≠ t.2.1) ∧
      (∀ r ∈ R, ∀ t ∈ R, r.1.1 = t.1.1 → r.2.1 = t.2.1 ∧
        (r.1.2 = t.1.2 ∨ r.2.2 ≠ t.2.2)) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.pos_iff_ne_zero, List.all_eq_true, List.any_eq_true, opposite, covers, colorsOk,
    compatible, Bool.or_eq_true, decide_eq_true_eq, ← Prod.ext_iff, ← imp_iff_not_or,
    ne_eq, and_assoc]

private theorem check_sound {i : TotalColoringInstance} {R : List Incidence}
    (h : check i R = true) : 0 < i.2.2 ∧ TotalColoringFeasible i := by
  classical
  obtain ⟨hk, hc, hb, ho, hp⟩ := check_iff.mp h
  -- All incidences at a vertex agree; assign zero when there are none.
  have vertex (v : Fin i.1) : ∃ a : Fin i.2.2, ∀ r ∈ R, r.1.1 = v.val → a.val = r.2.1 := by
    by_cases hv : ∃ r ∈ R, r.1.1 = v.val
    · obtain ⟨r, hr, he⟩ := hv
      exact ⟨⟨_, (hb r hr).1⟩, fun t ht htv => (hp r hr t ht (he.trans htv.symm)).1⟩
    · exact ⟨⟨0, hk⟩, fun r hr he => (hv ⟨r, hr, he⟩).elim⟩
  choose cv hcv using vertex
  have oriented {u v : Fin i.1} (huv : (Graph i).Adj u v) :
      ∃ r ∈ R, r.1 = (u.val, v.val) := by
    change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
    rcases huv.2 with he | he
    · exact hc _ he
    · obtain ⟨r, hr, her⟩ := hc _ he
      obtain ⟨t, ht, het, -⟩ := ho r hr
      exact ⟨t, ht, het.trans (congrArg Prod.swap her)⟩
  have proper {u v : Fin i.1} (huv : (Graph i).Adj u v) : cv u ≠ cv v := by
    obtain ⟨r, hr, her⟩ := oriented huv
    obtain ⟨t, ht, het, -, hne⟩ := ho r hr
    apply mt (congrArg Fin.val)
    rwa [hcv u r hr (by rw [her]), hcv v t ht (by simp [het, her])]
  -- Choose the two opposite incidences together, hence one color for an unordered edge.
  have edge (e : (Graph i).edgeSet) : ∃ c : Fin i.2.2, ∀ v ∈ (e : Sym2 (Fin i.1)),
      ∃ r ∈ R, r.1.1 = v.val ∧ s(r.1.1, r.1.2) = e.val.map Fin.val ∧ c.val = r.2.2 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨r, hr, her⟩ := oriented (u := u) (v := v) he
      obtain ⟨t, ht, het, heq, -⟩ := ho r hr
      refine ⟨⟨_, (hb r hr).2.1⟩, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨r, hr, by rw [her], by rw [her]; rfl, rfl⟩
      · exact ⟨t, ht, by simp [het, her], by simp [het, her, Sym2.eq_swap], heq⟩
  choose ce hce using edge
  refine ⟨hk, SimpleGraph.Coloring.mk cv proper, SimpleGraph.Coloring.mk ce ?_, ?_⟩
  · intro e f hef heq
    obtain ⟨hne, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    obtain ⟨r, hr, hur, her, hcr⟩ := hce e v hv
    obtain ⟨t, ht, hut, het, hct⟩ := hce f v hw
    have hh := hur.trans hut.symm
    have hv' := (hp r hr t ht hh).2.resolve_right
      (not_not.mpr (hcr.symm.trans ((congrArg Fin.val heq).trans hct)))
    apply hne
    apply Subtype.ext
    apply Sym2.map.injective Fin.val_injective
    rw [← her, ← het, hh, hv']
  · intro e v hv
    obtain ⟨r, hr, hur, -, hcr⟩ := hce e v hv
    change ce e ≠ cv v
    exact fun heq => (hb r hr).2.2 ((hcv v r hr hur).symm.trans
      ((congrArg Fin.val heq).symm.trans hcr))

private theorem check_complete {i : TotalColoringInstance} (hw : WellFormed i)
    (hf : TotalColoringFeasible i) : ∃ R : List Incidence, check i R = true ∧
      R.length = 2 * i.2.1.length ∧ ∀ r ∈ R, r.1.1 < i.1 ∧ r.1.2 < i.1 := by
  obtain ⟨cv, ce, hce⟩ := hf
  let row (u v : Fin i.1) (e : (Graph i).edgeSet) : Incidence :=
    ((u.val, v.val), (cv u).val, (ce e).val)
  let U (p : {p // p ∈ i.2.1}) : Fin i.1 := ⟨p.val.1, (hw.1.2 p p.property).1⟩
  let V (p : {p // p ∈ i.2.1}) : Fin i.1 := ⟨p.val.2, (hw.1.2 p p.property).2.1⟩
  have adj (p : {p // p ∈ i.2.1}) : (Graph i).Adj (U p) (V p) :=
    ⟨fun h => (hw.1.2 p p.property).2.2.1 (congrArg Fin.val h), Or.inl p.property⟩
  let E (p : {p // p ∈ i.2.1}) : (Graph i).edgeSet := ⟨s(U p, V p), adj p⟩
  let R := i.2.1.attach.flatMap fun p => [row (U p) (V p) (E p), row (V p) (U p) (E p)]
  have rows (r : Incidence) (hr : r ∈ R) : ∃ (u v : Fin i.1) (e : (Graph i).edgeSet),
      e.val = s(u, v) ∧ r = row u v e ∧ row v u e ∈ R := by
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, _, E p, rfl, rfl, List.mem_flatMap.mpr ⟨p, hp, by simp⟩⟩
    · exact ⟨V p, U p, E p, Sym2.eq_swap, rfl, List.mem_flatMap.mpr ⟨p, hp, by simp⟩⟩
  refine ⟨R, check_iff.mpr ⟨hw.2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    let q : {p // p ∈ i.2.1} := ⟨p, hp⟩
    exact ⟨row (U q) (V q) (E q), List.mem_flatMap.mpr ⟨q, by simp, by simp⟩, rfl⟩
  · intro r hr
    obtain ⟨u, v, e, he, rfl, -⟩ := rows r hr
    exact ⟨(cv u).isLt, (ce e).isLt, fun h => hce e u (by rw [he]; simp) (Fin.ext h.symm)⟩
  · intro r hr
    obtain ⟨u, v, e, he, rfl, ht⟩ := rows r hr
    have huv := e.property
    rw [he, SimpleGraph.mem_edgeSet] at huv
    exact ⟨_, ht, rfl, rfl, fun h => cv.valid huv (Fin.ext h)⟩
  · intro r hr t ht hu
    obtain ⟨u, v, e, he, rfl, -⟩ := rows r hr
    obtain ⟨w, z, f, hf, rfl, -⟩ := rows t ht
    have : u = w := Fin.ext hu
    subst w
    refine ⟨rfl, ?_⟩
    by_cases hv : v = z
    · exact Or.inl (congrArg Fin.val hv)
    · have hne : e ≠ f := by
        intro h
        have hs := he.symm.trans ((congrArg Subtype.val h).trans hf)
        exact hv ((Sym2.eq_iff.mp hs).elim And.right fun h => h.2.trans h.1)
      have hadj := SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne, u, by rw [he]; simp, by rw [hf]; simp⟩
      exact Or.inr fun h => ce.valid hadj (Fin.ext h)
  · simp [R, List.length_flatMap, Nat.mul_comm]
  · intro r hr
    obtain ⟨u, v, e, -, rfl, -⟩ := rows r hr
    exact ⟨u.isLt, v.isLt⟩

-- Each record contains two vertex names and two colors, all written in binary.
private theorem short {x : List Bool} {i : TotalColoringInstance} (hx : bitDecode x = some i)
    {R : List Incidence} (hc : check i R = true) (hl : R.length = 2 * i.2.1.length)
    (hv : ∀ r ∈ R, r.1.1 < i.1 ∧ r.1.2 < i.1) :
    (bitEncode R).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields hr
  -- Neither field needs to be canonical: normalizing it adds at most one bit.
  have h₁ := length_normalizeNat_le (firstFrame x)
  have h₂ := length_normalizeNat_le (afterFrame (afterFrame x))
  simp only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    Option.some.inj hn, Option.some.inj hk] at h₁ h₂
  have := length_frames x
  have := length_afterFrame_le (afterFrame x)
  have hb := (check_iff.mp hc).2.2.1
  have hm := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  dsimp only at hl hv hb
  change ((R.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  apply (List.sum_le_length_nsmul _ (30 * x.length + 41) ?_).trans
  · simp only [List.length_map, hl, smul_eq_mul]
    nlinarith
  · intro l hmem
    obtain ⟨frame, hf, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨bits, hp, rfl⟩ := List.mem_map.mp hf
    obtain ⟨⟨⟨u, v⟩, a, c⟩, h, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hu, hv'⟩ := hv _ h
    obtain ⟨ha, hc', -⟩ := hb _ h
    dsimp only at hu hv' ha hc'
    change (delimit (delimit (bitEncode (u, v)) ++ bitEncode (a, c))).length ≤ _
    rw [length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length, BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hv'.le
    have := Nat.size_le_size ha.le
    have := Nat.size_le_size hc'.le
    dsimp only
    omega

/-! ### Reading the incidences on bit strings -/

private def readPair (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readInc (p : List Bool) : Incidence :=
  (readPair (firstFrame p), readPair (afterFrame p))

private theorem readPair_eq {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    readPair p = a := by
  obtain ⟨a, b⟩ := a
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readInc_eq {p : List Bool} {r : Incidence} (h : bitDecode p = some r) :
    readInc p = r := by
  obtain ⟨e, c⟩ := r
  obtain ⟨he, hc⟩ := decode_pair_fields h
  exact Prod.ext (readPair_eq he) (readPair_eq hc)

-- The comparisons use decoded numbers rather than equality of their raw representations.
private def raw (x w : List Bool) : Bool :=
  let K := afterFrame (afterFrame x)
  !decide (decodeNat K = 0) &&
    allF (fun W e => anyF (fun p q => covers (readPair p) (readInc q)) e W) w
      (firstFrame (afterFrame x)) &&
    allF (fun k p => colorsOk (decodeNat k) (readInc p)) K w &&
    allF (fun W r => anyF (fun p q => opposite (readInc p) (readInc q)) r W) w w &&
    allF (fun W r => allF (fun p q => compatible (readInc p) (readInc q)) r W) w w

private theorem raw_eq {x w : List Bool} {i : TotalColoringInstance} {R : List Incidence}
    (hx : bitDecode x = some i) (hw : bitDecode w = some R) : raw x w = check i R := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hes, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  simp only [raw, check, Option.some.inj hk]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        refine allF_decode hes fun p e he => anyF_decode hw fun q r hr => ?_
        rw [readPair_eq he, readInc_eq hr]
      · exact allF_decode hw fun p r hr => by rw [readInc_eq hr, Option.some.inj hk]
    · refine allF_decode hw fun p r hr => anyF_decode hw fun q t ht => ?_
      rw [readInc_eq hr, readInc_eq ht]
  · refine allF_decode hw fun p r hr => allF_decode hw fun q t ht => ?_
    rw [readInc_eq hr, readInc_eq ht]

private theorem polyRaw {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => raw (X z) (W z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  -- The four fields of each of the two records under comparison.
  have u := (F.comp F).comp F
  have v := (F.comp F).comp A
  have a := (F.comp A).comp F
  have c := (F.comp A).comp A
  have u' := (A.comp F).comp F
  have v' := (A.comp F).comp A
  have a' := (A.comp A).comp F
  have c' := (A.comp A).comp A
  have hcov : IsPolyTime fun z => covers (readPair (firstFrame z)) (readInc (afterFrame z)) :=
    combine Bool.and (polyNatEq u' (F.comp F)) (polyNatEq v' (F.comp A))
  have hcol : IsPolyTime fun z => colorsOk (decodeNat (firstFrame z)) (readInc (afterFrame z)) :=
    combine Bool.and (combine Bool.and (polyNatLt a' F) (polyNatLt c' F))
      (polyNotB (polyNatEq a' c'))
  have hopp : IsPolyTime fun z => opposite (readInc (firstFrame z)) (readInc (afterFrame z)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatEq u' v) (polyNatEq v' u))
      (polyNatEq c c')) (polyNotB (polyNatEq a a'))
  have hcmp : IsPolyTime fun z => compatible (readInc (firstFrame z)) (readInc (afterFrame z)) :=
    combine Bool.or (polyNotB (polyNatEq u u')) (combine Bool.and (polyNatEq a a')
      (combine Bool.or (polyNatEq v v') (polyNotB (polyNatEq c c'))))
  have hK := (hx.comp A).comp A
  have hpos := polyNotB (polyNatEq hK (Complexity.KeyTheorems.PHCollapse.polyConst []))
  have h₁ := polyAllF (P := fun w e => anyF (fun p q => covers (readPair p) (readInc q)) e w)
    (polyAnyF hcov A F) hw ((hx.comp A).comp F)
  have h₂ := polyAllF (P := fun k p => colorsOk (decodeNat k) (readInc p)) hcol hK hw
  have h₃ := polyAllF (P := fun w r => anyF (fun p q => opposite (readInc p) (readInc q)) r w)
    (polyAnyF hopp A F) hw hw
  have h₄ := polyAllF (P := fun w r => allF (fun p q => compatible (readInc p) (readInc q)) r w)
    (polyAllF hcmp A F) hw hw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hpos h₁) h₂) h₃) h₄

private def verify (q : List Bool × List Bool) : Bool :=
  gcCheck q.1 (firstFrame q.2) && ((bitDecode (α := List Incidence) (afterFrame q.2)).isSome &&
    raw q.1 (afterFrame q.2))

private theorem polyVerify : IsPolyTime verify := by
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hr : PolyDecodable (List Incidence) := polyDecodable_list (polyDecodable_prod hpair hpair)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hg := (polyPair hx (hw.comp polyFirstFrame)).comp isPolyTime_gcCheck
  have hi := hw.comp polyAfterFrame
  apply Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and hg (combine Bool.and (hr _ hi) (polyRaw hx hi)))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-- **TOTAL COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalColoring_mem_NP :
    totalColoringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 111 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TotalColoringInstance) x with
  | none => simp [totalColoringDec, hx, verify, gcCheck]
  | some i =>
    simp only [totalColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hg : GraphColoring.graphColoringDec x = true := by
        unfold GraphColoring.graphColoringDec
        rw [hx]
        exact decide_eq_true ⟨hw.1, ⟨hf.choose⟩⟩
      obtain ⟨g, hlen, hgc⟩ := (GraphColoring.Verification.graphColoringDec_iff x).mp hg
      obtain ⟨R, hc, hl, hv⟩ := check_complete hw hf
      refine ⟨delimit g ++ bitEncode R, ?_, ?_⟩
      · rw [GraphColoring.Verification.eval_witnessBound] at hlen
        have hr := short hx hc hl hv
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, List.length_append, length_delimit]
        have : 0 < (x.length + 1) ^ 2 := by positivity
        omega
      · simp [verify, hgc, raw_eq hx (bitDecode_bitEncode R), hc]
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨hg, hr, hc⟩ := h
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
      rw [raw_eq hx hR] at hc
      obtain ⟨hk, hf⟩ := check_sound hc
      unfold gcCheck at hg
      rw [hx] at hg
      cases hd : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [hd] at hg
      | some cs =>
        rw [hd] at hg
        exact ⟨⟨(GraphColoring.Verification.sound hg).1, hk⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
