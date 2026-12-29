/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MapLabelingFourPositionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAP LABELING WITH FOUR POSITIONS belongs to NP

This module proves `mapLabelingFourPosition_mem_NP`, membership in NP, one of the two halves of
the NP-completeness of MAP LABELING WITH FOUR POSITIONS. The verifier and its proof are derived
here.

A certificate lists, aligned with the points, the corner `(a, b) ∈ {0, 1}²` of every label. The
verifier first checks that the frames of the points are pairwise distinct bit strings. It then
compares every point with every point: unless the two point frames are the same bit string, the
two points must differ as integer points and their labels must be separated along one axis.
Distinct frames make the skipped pairs exactly the pairs of a point with itself, and a
well-formed instance has distinct frames, since equal frames decode to equal points.

Coordinates are integers given by positive and negative parts, so the separation
`|q (xⱼ - xₖ) - p (aⱼ - aₖ)| ≥ p` is tested in natural numbers: with
`P = q xⱼ⁺ + q xₖ⁻ + p aₖ` and `N = q xⱼ⁻ + q xₖ⁺ + p aⱼ`, it reads `N + p ≤ P ∨ P + p ≤ N`. The
sums and products are computed with `polyEncodeAdd` and `polyEncodeMul`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Separation of two labels, in natural numbers -/

/-- Separation of two labels along one axis, computed in natural numbers. On that axis the two
points have coordinates `u - v` and `u' - v'`, their corners have offsets `c` and `c'`, and the
labels have side `p / q`. With `P = q u + q v' + p c'` and `N = q v + q u' + p c`, the difference
`P - N` is at least `p` in absolute value. -/
private def apart (p q u v c u' v' c' : ℕ) : Bool :=
  decide (q * v + q * u' + p * c + p ≤ q * u + q * v' + p * c') ||
    decide (q * u + q * v' + p * c' + p ≤ q * v + q * u' + p * c)

private theorem apart_iff (p q u v c u' v' c' : ℕ) : apart p q u v c u' v' c' = true ↔
    AtLeast p ((q : ℤ) * (((u : ℤ) - v) - ((u' : ℤ) - v')) - (p : ℤ) * ((c : ℤ) - c')) := by
  simp only [apart, AtLeast, Bool.or_eq_true, decide_eq_true_eq]
  zify
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Two points with their corners, each point given by the positive and negative parts of its
coordinates: the points differ as integer points, and their labels of side `p / q` are separated
along the first or along the second axis. -/
private def good (p q : ℕ) (z z' : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ) : Bool :=
  !(decide (z.1.1.1 + z'.1.1.2 = z'.1.1.1 + z.1.1.2) &&
      decide (z.1.2.1 + z'.1.2.2 = z'.1.2.1 + z.1.2.2)) &&
    (apart p q z.1.1.1 z.1.1.2 z.2.1 z'.1.1.1 z'.1.1.2 z'.2.1 ||
      apart p q z.1.2.1 z.1.2.2 z.2.2 z'.1.2.1 z'.1.2.2 z'.2.2)

private theorem good_iff (p q : ℕ) (y y' : (ℕ × ℕ) × (ℕ × ℕ)) (a b a' b' : ℕ) :
    good p q (y, a, b) (y', a', b') = true ↔
      (toInt y.1, toInt y.2) ≠ (toInt y'.1, toInt y'.2) ∧
        (AtLeast p ((q : ℤ) * (toInt y.1 - toInt y'.1) - (p : ℤ) * ((a : ℤ) - a')) ∨
          AtLeast p ((q : ℤ) * (toInt y.2 - toInt y'.2) - (p : ℤ) * ((b : ℤ) - b'))) := by
  have e (m n m' n' : ℕ) : ((m : ℤ) - n = (m' : ℤ) - n') ↔ m + n' = m' + n := by omega
  simp only [good, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Bool.or_eq_true, apart_iff, toInt, ne_eq, Prod.mk.injEq, e,
    not_and_or]

/-! ### Reading frames -/

/-- The point and corner that a point frame `t` and a corner frame `c` hold, read field by field
with the binary decoder of natural numbers. -/
private def val (t c : List Bool) : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ :=
  (((decodeNat (firstFrame (firstFrame t)), decodeNat (afterFrame (firstFrame t))),
      (decodeNat (firstFrame (afterFrame t)), decodeNat (afterFrame (afterFrame t)))),
    decodeNat (firstFrame c), decodeNat (afterFrame c))

private theorem val_eq {t c : List Bool} {y : (ℕ × ℕ) × (ℕ × ℕ)} {z : ℕ × ℕ}
    (ht : bitDecode t = some y) (hc : bitDecode c = some z) : val t c = (y, z) := by
  have hn {s : List Bool} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
    Option.some.inj h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields ht
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₁
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₂
  obtain ⟨h₇, h₈⟩ := decode_pair_fields hc
  simp only [val, hn h₃, hn h₄, hn h₅, hn h₆, hn h₇, hn h₈]

/-- `countCheck true` on two frames tests that they are the same bit string. -/
private theorem countCheck_same (t t' : List Bool) :
    countCheck true (delimit t ++ delimit t') [true, true] = decide (t = t') := by
  have h : delimit t ++ delimit t' = ([t, t'].map delimit).flatten := by simp
  rw [countCheck, h, undelimitBlocks_flatten_delimit]
  by_cases e : t = t'
  · subst e
    simp
  · simp [e, Ne.symm e, List.count_cons]

/-- `countCheck false` with a bound of two tests that the frames are pairwise distinct. -/
private theorem countCheck_distinct {s : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks s = some bs) :
    countCheck false s [true, true] = decide bs.Nodup := by
  rw [countCheck, h, Bool.eq_iff_iff, decide_eq_true_eq, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons,
    List.length_nil]
  refine ⟨fun hc a => ?_, fun hc a _ => by have := hc a; omega⟩
  by_cases ha : a ∈ bs
  · have := hc a ha
    omega
  · simp [List.count_eq_zero_of_not_mem ha]

/-! ### The verifier -/

/-- One ordered pair of points with corners. The frame `d` holds `(p, q)`, the first point and its
corner, and `t'` and `c'` are the second point and its corner. The pair passes when the two point
frames are the same bit string or when `good` accepts it. -/
private def pairOK (d t' c' : List Bool) : Bool :=
  countCheck true (delimit (firstFrame (afterFrame d)) ++ delimit t') [true, true] ||
    good (decodeNat (firstFrame (firstFrame d))) (decodeNat (afterFrame (firstFrame d)))
      (val (firstFrame (afterFrame d)) (afterFrame (afterFrame d))) (val t' c')

/-- One point `t` with its corner `c`: the corner lies in `{0, 1}²` and the pair with every point
passes. The frame `e` holds `(p, q)`, the points and the corners. -/
private def rowOK (e t c : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) < 2) && decide (decodeNat (afterFrame c) < 2) &&
    all2 pairOK (delimit (firstFrame e) ++ (delimit t ++ c)) (firstFrame (afterFrame e))
      (afterFrame (afterFrame e))

/-- The verifier: the instance decodes and the certificate decodes as a list of corners, `p` and
`q` are positive, the point frames are pairwise distinct, and `rowOK` accepts every point with its
corner. -/
private def verify (z : List Bool × List Bool) : Bool :=
  (bitDecode (α := MapLabelingFourPositionInstance) z.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) z.2).isSome &&
    !(firstFrame (afterFrame z.1)).isEmpty && !(afterFrame (afterFrame z.1)).isEmpty &&
    countCheck false (firstFrame z.1) [true, true] &&
    all2 rowOK (delimit (afterFrame z.1) ++ (delimit (firstFrame z.1) ++ z.2)) (firstFrame z.1)
      z.2

/-! ### The verifier runs in polynomial time -/

private theorem polyApart {p q u v c u' v' c' : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) (hu : IsPolyTime u) (hv : IsPolyTime v) (hc : IsPolyTime c)
    (hu' : IsPolyTime u') (hv' : IsPolyTime v') (hc' : IsPolyTime c') :
    IsPolyTime fun s => apart (decodeNat (p s)) (decodeNat (q s)) (decodeNat (u s))
      (decodeNat (v s)) (decodeNat (c s)) (decodeNat (u' s)) (decodeNat (v' s))
      (decodeNat (c' s)) := by
  have hN := polyEncodeAdd (polyEncodeAdd (polyEncodeMul hq hv) (polyEncodeMul hq hu'))
    (polyEncodeMul hp hc)
  have hP := polyEncodeAdd (polyEncodeAdd (polyEncodeMul hq hu) (polyEncodeMul hq hv'))
    (polyEncodeMul hp hc')
  convert combine Bool.or (polyNotB (polyNatLt hP (polyEncodeAdd hN hp)))
    (polyNotB (polyNatLt hN (polyEncodeAdd hP hp))) using 2 with s
  simp only [apart, decode_encodeNat, ← Nat.not_lt, decide_not]

private theorem polyGood {p q t c t' c' : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) (ht : IsPolyTime t) (hc : IsPolyTime c) (ht' : IsPolyTime t')
    (hc' : IsPolyTime c') :
    IsPolyTime fun s => good (decodeNat (p s)) (decodeNat (q s)) (val (t s) (c s))
      (val (t' s) (c' s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x₁ := (ht.comp F).comp F
  have x₂ := (ht.comp F).comp A
  have y₁ := (ht.comp A).comp F
  have y₂ := (ht.comp A).comp A
  have u₁ := (ht'.comp F).comp F
  have u₂ := (ht'.comp F).comp A
  have w₁ := (ht'.comp A).comp F
  have w₂ := (ht'.comp A).comp A
  convert combine Bool.and
    (polyNotB (combine Bool.and (polyNatEq (polyEncodeAdd x₁ u₂) (polyEncodeAdd u₁ x₂))
      (polyNatEq (polyEncodeAdd y₁ w₂) (polyEncodeAdd w₁ y₂))))
    (combine Bool.or (polyApart hp hq x₁ x₂ (hc.comp F) u₁ u₂ (hc'.comp F))
      (polyApart hp hq y₁ y₂ (hc.comp A) w₁ w₂ (hc'.comp A))) using 2 with s
  simp only [good, val, decode_encodeNat, Function.comp_apply]
  rfl

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hpair : IsPolyTime fun s => pairOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hd := (F.comp A).comp F
    convert combine Bool.or
      ((polyPair (polyPack hd (polyPack (A.comp F) (polyConst []))) (polyConst [true, true])).comp
        (isPolyTime_countCheck true))
      (polyGood ((F.comp F).comp F) ((F.comp F).comp A) hd ((F.comp A).comp A) (A.comp F)
        (A.comp A)) using 2 with s
    simp [pairOK]
  have hrow : IsPolyTime fun s => rowOK (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hc := A.comp A
    convert combine Bool.and (combine Bool.and
      (polyNatLt (hc.comp F) (polyConst (encodeNat 2)))
      (polyNatLt (hc.comp A) (polyConst (encodeNat 2))))
      (polyAll2 hpair (polyPack (F.comp F) (polyPack (A.comp F) hc)) ((F.comp A).comp F)
        ((F.comp A).comp A)) using 2 with s
    simp [rowOK, decode_encodeNat]
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hX := F.comp hu
  have hW := A.comp hu
  have hn := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn _ hX)
      (polyDecodable_list hn _ hW))
      (polyNotB (((hX.comp A).comp F).comp polyIsEmpty)))
      (polyNotB (((hX.comp A).comp A).comp polyIsEmpty)))
      ((polyPair (hX.comp F) (polyConst [true, true])).comp (isPolyTime_countCheck false)))
    (polyAll2 hrow (polyPack (hX.comp A) (polyPack (hX.comp F) hW)) (hX.comp F) hW)
  apply polyFromRaw h
  intro z
  rw [show bitEncode z = delimit (bitEncode z.1) ++ bitEncode z.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### What the verifier checks -/

private theorem verify_iff {x w : List Bool} {i : MapLabelingFourPositionInstance}
    {C : List (ℕ × ℕ)} {bs cs : List (List Bool)} (hx : bitDecode x = some i)
    (hw : bitDecode w = some C) (hb : undelimitBlocks (firstFrame x) = some bs)
    (hc : undelimitBlocks w = some cs) :
    verify (x, w) = true ↔ 0 < i.2.1 ∧ 0 < i.2.2 ∧ bs.Nodup ∧ bs.length = cs.length ∧
      ∀ u ∈ bs.zip cs, (decodeNat (firstFrame u.2) < 2 ∧ decodeNat (afterFrame u.2) < 2) ∧
        bs.length = cs.length ∧
        ∀ u' ∈ bs.zip cs, u.1 = u'.1 ∨ good i.2.1 i.2.2 (val u.1 u.2) (val u'.1 u'.2) := by
  obtain ⟨hp, hq⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hp' : decodeNat (firstFrame (afterFrame x)) = i.2.1 := Option.some.inj hp
  have hq' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hq
  have hpos {s : List Bool} {n : ℕ} (h : decodeNat s = n) : s.isEmpty = false ↔ 0 < n := by
    rw [← h, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff, List.isEmpty_eq_false_iff]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    Bool.not_eq_true', hpos hp', hpos hq', countCheck_distinct hb, decide_eq_true_eq, all2, hb, hc,
    List.all_eq_true, rowOK, pairOK, firstFrame_delimit, afterFrame_delimit, countCheck_same,
    hp', hq', Bool.or_eq_true, and_assoc]

/-- A certificate that the verifier accepts gives a well-formed, feasible instance. -/
private theorem sound {x w : List Bool} {i : MapLabelingFourPositionInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ MapLabelingFourPositionFeasible i := by
  have hw₀ : (bitDecode (α := List (ℕ × ℕ)) w).isSome := by
    simp only [verify, Bool.and_eq_true] at hv
    exact hv.1.1.1.1.2
  obtain ⟨C, hw⟩ := Option.isSome_iff_exists.mp hw₀
  -- the frames of the points and of the corners, with what they decode to
  have hP := (decode_pair_fields hx).1
  have hw' := hw
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some _ at hP hw'
  obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hP
  obtain ⟨cs, hc, hcs⟩ := Option.bind_eq_some_iff.mp hw'
  replace hbs := List.mapM_eq_some_iff_forall₂.mp hbs
  replace hcs := List.mapM_eq_some_iff_forall₂.mp hcs
  obtain ⟨hp, hq, hnd, hlen, hall⟩ := (verify_iff hx hw hb hc).mp hv
  have hbl := hbs.length_eq
  have hcl := hcs.length_eq
  have hn : (points i).length = i.1.length := List.length_map _
  have hmem (j : ℕ) (hj : j < i.1.length) :
      (bs[j]'(by omega), cs[j]'(by omega)) ∈ bs.zip cs :=
    List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩
  have hval (j : ℕ) (hj : j < i.1.length) :
      val (bs[j]'(by omega)) (cs[j]'(by omega)) = (i.1[j], C[j]'(by omega)) :=
    val_eq (by simpa using hbs.get (by omega) hj) (by simpa using hcs.get (by omega) (by omega))
  have hgood (j k : ℕ) (hj : j < i.1.length) (hk : k < i.1.length) (hjk : j ≠ k) :
      good i.2.1 i.2.2 (i.1[j], C[j]'(by omega)) (i.1[k], C[k]'(by omega)) = true := by
    rcases (hall _ (hmem j hj)).2.2 _ (hmem k hk) with h | h
    · exact absurd (hnd.getElem_inj_iff.mp h) hjk
    · rwa [hval j hj, hval k hk] at h
  have hcorner (j : ℕ) (hj : j < i.1.length) :
      (C[j]'(by omega)).1 < 2 ∧ (C[j]'(by omega)).2 < 2 := by
    have e := congrArg Prod.snd (hval j hj)
    simp only [val] at e
    rw [← e]
    exact (hall _ (hmem j hj)).1
  refine ⟨⟨?_, hp, hq⟩, fun j => ⟨_, (hcorner j (by omega)).1⟩,
    fun j => ⟨_, (hcorner j (by omega)).2⟩, fun j k hjk => ?_⟩
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro j k hj hk hjk
    have := ((good_iff ..).mp (hgood j k (by omega) (by omega) hjk.ne)).1
    simpa [points] using this
  · have e (m : ℕ) (hm : m < i.1.length) :
        (points i)[m]'(by omega) = (toInt i.1[m].1, toInt i.1[m].2) := by
      simp [points]
    rw [Fin.getElem_fin, Fin.getElem_fin, e j (by omega), e k (by omega)]
    exact ((good_iff ..).mp (hgood j k (by omega) (by omega) (Fin.val_ne_of_ne hjk))).2

/-- A well-formed, feasible instance has a list of corners, one per point, that the verifier
accepts. -/
private theorem complete {x : List Bool} {i : MapLabelingFourPositionInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) (hf : MapLabelingFourPositionFeasible i) :
    ∃ C : List (ℕ × ℕ), C.length = i.1.length ∧ (∀ z ∈ C, z.1 < 2 ∧ z.2 < 2) ∧
      verify (x, bitEncode C) = true := by
  obtain ⟨a, b, hab⟩ := hf
  have hn : (points i).length = i.1.length := List.length_map _
  let C := List.ofFn fun j : Fin (points i).length => ((a j : ℕ), (b j : ℕ))
  have hCl : C.length = i.1.length := by simp [C, hn]
  have hP := (decode_pair_fields hx).1
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some _ at hP
  obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hP
  replace hbs := List.mapM_eq_some_iff_forall₂.mp hbs
  have hbl := hbs.length_eq
  have hc : undelimitBlocks (bitEncode C) = some (C.map bitEncode) :=
    undelimitBlocks_flatten_delimit (C.map bitEncode)
  have hdec (j : ℕ) (hj : j < i.1.length) : bitDecode (bs[j]'(by omega)) = some i.1[j] := by
    simpa using hbs.get (by omega) hj
  have hval (j : ℕ) (hj : j < i.1.length) :
      val (bs[j]'(by omega)) (bitEncode (C[j]'(by omega))) =
        (i.1[j], ((a ⟨j, by omega⟩ : ℕ), (b ⟨j, by omega⟩ : ℕ))) := by
    rw [val_eq (hdec j hj) (bitDecode_bitEncode _)]
    simp [C]
  have hne (j k : ℕ) (hj : j < i.1.length) (hk : k < i.1.length) (hjk : j ≠ k) :
      (toInt i.1[j].1, toInt i.1[j].2) ≠ (toInt i.1[k].1, toInt i.1[k].2) := fun h =>
    hjk ((hwf.1.getElem_inj_iff (i := j) (j := k) (hi := by omega) (hj := by omega)).mp
      (by simpa [points] using h))
  refine ⟨C, hCl, fun z hz => ?_,
    (verify_iff hx (bitDecode_bitEncode C) hb hc).mpr ⟨hwf.2.1, hwf.2.2, ?_, by simp [hbl, hCl],
      fun u hu => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨(a j).isLt, (b j).isLt⟩
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro j k hj hk hjk he
    exact hne j k (by omega) (by omega) hjk.ne (by
      rw [Option.some.inj ((hdec j (by omega)).symm.trans (he ▸ hdec k (by omega)))])
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    simp only [List.length_zip, List.length_map, hbl, hCl, Nat.min_self] at hj
    have e := hval j hj
    simp only [val, Prod.mk.injEq] at e
    simp only [List.getElem_zip, List.getElem_map]
    refine ⟨⟨e.2.1 ▸ (a _).isLt, e.2.2 ▸ (b _).isLt⟩, by simp [hbl, hCl], fun u' hu' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu'
    simp only [List.length_zip, List.length_map, hbl, hCl, Nat.min_self] at hk
    simp only [List.getElem_zip, List.getElem_map]
    by_cases hjk : j = k
    · exact Or.inl (by subst hjk; rfl)
    · refine Or.inr ?_
      rw [hval j hj, hval k hk, good_iff]
      have h := hab ⟨j, by omega⟩ ⟨k, by omega⟩ (fun h => hjk (Fin.mk.inj h))
      simp only [points, Fin.getElem_fin, List.getElem_map] at h
      exact ⟨hne j k hj hk hjk, h⟩

/-- **MAP LABELING WITH FOUR POSITIONS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem mapLabelingFourPosition_mem_NP :
    mapLabelingFourPositionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 15 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  rcases hx : bitDecode (α := MapLabelingFourPositionInstance) x with _ | i
  · simp [mapLabelingFourPositionDec, hx, verify]
  · simp only [mapLabelingFourPositionDec, hx, decide_eq_true_eq]
    refine ⟨fun ⟨hwf, hf⟩ => ?_, fun ⟨_, _, hv⟩ => sound hx hv⟩
    -- the corners, at most fifteen bits each, one per point
    obtain ⟨C, hl, hC, hv⟩ := complete hx hwf hf
    have := decoded_fst_list_length_le hx
    have := GraphColoring.Verification.witness_length_le C 2 hC
    refine ⟨bitEncode C, ?_, hv⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition
