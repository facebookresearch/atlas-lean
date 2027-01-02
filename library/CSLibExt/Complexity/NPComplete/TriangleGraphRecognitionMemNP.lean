/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

/-!
# Recognition of triangle graphs belongs to NP

We prove `triangleGraphRecognition_mem_NP` using endpoint ranks for the nonisolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition

open DominatingSetCoTrapezoidGraphs (trapezoid)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MaximumLeafSpanningTree (pairEqRaw pairEqRaw_eq inListRaw length_encode_list_le
  length_encode_vrec_le)
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw)
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open scoped Pointwise

/-! ### Intersection in terms of the two endpoint orders -/

private theorem not_right {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hef : e ≤ f) (hgh : g ≤ h) {p : ℝ × ℝ} (hp : p ∈ trapezoid a b c d)
    (hq : p ∈ trapezoid e f g h) : e ≤ b ∨ g ≤ d := by
  by_contra! hr
  let L := LinearMap.fst ℝ ℝ ℝ - (b - d) • LinearMap.snd ℝ ℝ ℝ
  have hl : trapezoid a b c d ⊆ {z | L z ≤ d} := by
    refine convexHull_min ?_ (convex_halfSpace_le L.isLinear d)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, L,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hu : trapezoid e f g h ⊆ {z | d < L z} := by
    refine convexHull_min ?_ (convex_halfSpace_gt L.isLinear d)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, L,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  exact (not_lt_of_ge (show L p ≤ d from hl hp)) (hu hq)

private theorem intersect_iff {a b c d e f g h : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hef : e ≤ f) (hgh : g ≤ h) :
    (trapezoid a b c d ∩ trapezoid e f g h).Nonempty ↔
      (a ≤ f ∨ c ≤ h) ∧ (e ≤ b ∨ g ≤ d) := by
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨not_right hef hgh hab hcd hq hp, not_right hab hcd hef hgh hp hq⟩
  -- The horizontal differences of points at equal height form an interval.
  let D := LinearMap.inl ℝ ℝ ℝ ⁻¹' (trapezoid a b c d - trapezoid e f g h)
  have hd : Convex ℝ D := ((convex_convexHull ℝ _).sub (convex_convexHull ℝ _)).linear_preimage _
  have diff {x y t : ℝ} (hx : (x, t) ∈ trapezoid a b c d)
      (hy : (y, t) ∈ trapezoid e f g h) : x - y ∈ D := by
    change (x - y, 0) ∈ trapezoid a b c d - trapezoid e f g h
    simpa only [Prod.mk_sub_mk, sub_self] using Set.sub_mem_sub hx hy
  rintro ⟨h₁, h₂⟩
  have lo : ∃ x ∈ D, x ≤ 0 := by
    rcases h₁ with h₁ | h₁
    · exact ⟨_, diff (t := 1) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)), sub_nonpos.mpr h₁⟩
    · exact ⟨_, diff (t := 0) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)), sub_nonpos.mpr h₁⟩
  have hi : ∃ y ∈ D, 0 ≤ y := by
    rcases h₂ with h₂ | h₂
    · exact ⟨_, diff (t := 1) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)), sub_nonneg.mpr h₂⟩
    · exact ⟨_, diff (t := 0) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)), sub_nonneg.mpr h₂⟩
  obtain ⟨x, hx, hx₀⟩ := lo
  obtain ⟨y, hy, hy₀⟩ := hi
  have hz : (0 : ℝ) ∈ D := hd.ordConnected.out hx hy ⟨hx₀, hy₀⟩
  exact Set.not_disjoint_iff_nonempty_inter.mp (Set.zero_mem_sub_iff.mp hz)

/-! ### Sparse certificates -/

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- Each frame carries a vertex label followed by four endpoint ranks.
private def key (r : Bits) := decodeNat (firstFrame r)
private def topL (r : Bits) := key (afterFrame r)
private def topR (r : Bits) := topL (afterFrame r)
private def botL (r : Bits) := topR (afterFrame r)
private def botR (r : Bits) := decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r))))

private def Linked (es : Edges) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- Repeated labels need not be identified: the test compares every pair of representatives.
private def Valid (es : Edges) (rs : List Bits) : Prop :=
  (∀ e ∈ es, e.1 ∈ rs.map key ∧ e.2 ∈ rs.map key) ∧
  (∀ r ∈ rs, topL r ≤ topR r ∧ botL r ≤ botR r ∧ (topL r = topR r ∨ botL r = botR r)) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, key r ≠ key s → (Linked es (key r) (key s) ↔
    (topL r ≤ topR s ∨ botL r ≤ botR s) ∧ (topL s ≤ topR r ∨ botL s ≤ botR r))

private theorem realize {n : ℕ} {es : Edges} {rs : List Bits} (h : Valid es rs) :
    TriangleGraphRecognitionFeasible (n, es) := by
  -- Use one row per represented vertex and distinct negative segments for the rest.
  have pick (u : Fin n) : ∃ p : (Bits → ℕ) → ℝ,
      (∃ r ∈ rs, key r = u.val ∧ ∀ f, p f = f r) ∨
      (u.val ∉ rs.map key ∧ ∀ f, p f = -(u.val : ℝ) - 1) := by
    by_cases hu : u.val ∈ rs.map key
    · obtain ⟨r, hr, hk⟩ := List.mem_map.mp hu
      exact ⟨fun f => f r, Or.inl ⟨r, hr, hk, fun _ => rfl⟩⟩
    · exact ⟨fun _ => -(u.val : ℝ) - 1, Or.inr ⟨hu, fun _ => rfl⟩⟩
  choose p hp using pick
  have shape (u : Fin n) : p u topL ≤ p u topR ∧ p u botL ≤ p u botR ∧
      (p u topL = p u topR ∨ p u botL = p u botR) := by
    rcases hp u with ⟨r, hr, -, he⟩ | ⟨-, he⟩
    · simpa only [he, Nat.cast_le, Nat.cast_inj] using h.2.1 r hr
    · simp [he]
  refine ⟨fun u => p u topL, fun u => p u topR, fun u => p u botL, fun u => p u botR, shape, ?_⟩
  intro u v huv
  have covered : Linked es u.val v.val → u.val ∈ rs.map key ∧ v.val ∈ rs.map key := by
    rintro (he | he)
    · exact h.1 _ he
    · exact (h.1 _ he).symm
  rw [intersect_iff (shape u).1 (shape u).2.1 (shape v).1 (shape v).2.1]
  change (u ≠ v ∧ Linked es u.val v.val) ↔ _
  rw [and_iff_right huv]
  have gap (i j : ℕ) : ¬ (i : ℝ) ≤ -(j : ℝ) - 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  rcases hp u with ⟨r, hr, hu, eu⟩ | ⟨hu, eu⟩ <;>
    rcases hp v with ⟨s, hs, hv, ev⟩ | ⟨hv, ev⟩
  · have hn : key r ≠ key s := by rw [hu, hv]; exact Fin.val_ne_of_ne huv
    simpa only [hu, hv, eu, ev, Nat.cast_le] using h.2.2 r hr s hs hn
  · simp [eu, ev, gap, show ¬Linked es u.val v.val from fun hl => hv (covered hl).2]
  · simp [eu, ev, gap, show ¬Linked es u.val v.val from fun hl => hu (covered hl).1]
  · simp only [eu, ev, or_self, iff_false_left (fun hl => hu (covered hl).1)]
    rintro ⟨hle, hge⟩
    apply huv
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-! ### A quadratic bound on the certificate -/

private theorem small_model {n : ℕ} {es : Edges} {x : Bits} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : TriangleGraphRecognitionFeasible (n, es)) :
    ∃ rs, Valid es rs ∧ (rs.map delimit).flatten.length ≤ 240 * (x.length + 1) ^ 2 := by
  obtain ⟨a, b, c, d, shape, meet⟩ := hf
  let vs : List (Fin n) := es.attach.flatMap fun e =>
    [⟨e.val.1, (hw.2 _ e.property).1⟩, ⟨e.val.2, (hw.2 _ e.property).2.1⟩]
  have hv : vs.length ≤ 2 * x.length := by
    simpa [vs, List.length_flatMap, Nat.mul_comm] using Nat.mul_le_mul_left 2
      (decoded_snd_list_length_le hx)
  let S := (vs.flatMap fun u => [a u, b u, c u, d u]).toFinset
  have hs : S.card ≤ 8 * x.length := by
    apply (List.toFinset_card_le _).trans
    simp [List.length_flatMap]
    omega
  let rank := (S.orderIsoOfFin rfl).symm
  have cmp (x y : S) : (rank x).val ≤ (rank y).val ↔ x ≤ y := rank.le_iff_le
  have mem (u : {u // u ∈ vs}) : a u ∈ S ∧ b u ∈ S ∧ c u ∈ S ∧ d u ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_flatMap]
    exact ⟨⟨u, u.property, by simp⟩, ⟨u, u.property, by simp⟩,
      ⟨u, u.property, by simp⟩, ⟨u, u.property, by simp⟩⟩
  let row (u : {u // u ∈ vs}) := (u.val.val, (rank ⟨a u, (mem u).1⟩).val,
    (rank ⟨b u, (mem u).2.1⟩).val, (rank ⟨c u, (mem u).2.2.1⟩).val,
    (rank ⟨d u, (mem u).2.2.2⟩).val)
  let rows := vs.attach.map row
  let raw (u : {u // u ∈ vs}) := bitEncode (row u)
  have readRow (u : {u // u ∈ vs}) : raw u = delimit (encodeNat u.val.val) ++
      (delimit (encodeNat (row u).2.1) ++ (delimit (encodeNat (row u).2.2.1) ++
        (delimit (encodeNat (row u).2.2.2.1) ++ encodeNat (row u).2.2.2.2))) := rfl
  have hk (u) : key (raw u) = u.val.val := by simp [key, readRow, decode_encodeNat]
  refine ⟨rows.map bitEncode, ?_, ?_⟩
  · rw [show rows.map bitEncode = vs.attach.map raw from List.map_map]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have covers (u : Fin n) (hu : u ∈ vs) : u.val ∈ (vs.attach.map raw).map key :=
        List.mem_map.mpr ⟨_, List.mem_map_of_mem (List.mem_attach vs ⟨u, hu⟩), hk _⟩
      exact ⟨covers ⟨e.1, (hw.2 _ he).1⟩ (List.mem_flatMap.mpr ⟨⟨e, he⟩, es.mem_attach _,
        by simp⟩), covers ⟨e.2, (hw.2 _ he).2.1⟩ (List.mem_flatMap.mpr
          ⟨⟨e, he⟩, es.mem_attach _, by simp⟩)⟩
    · intro r hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hab, hcd, ht⟩ := shape u
      simp only [botR, botL, topR, topL, key, readRow, firstFrame_delimit, afterFrame_delimit,
        decode_encodeNat, row, cmp, Subtype.mk_le_mk]
      refine ⟨hab, hcd, ?_⟩
      rcases ht with ht | ht
      · exact Or.inl (congrArg (fun z => (rank z).val) (Subtype.ext ht))
      · exact Or.inr (congrArg (fun z => (rank z).val) (Subtype.ext ht))
    · intro r hr s hs'
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs'
      rw [hk, hk]
      intro hne
      have huv : u.val ≠ v.val := fun he => hne (congrArg Fin.val he)
      have hm := meet u v huv
      rw [intersect_iff (shape u).1 (shape u).2.1 (shape v).1 (shape v).2.1] at hm
      change (u.val ≠ v.val ∧ Linked es u.val.val v.val.val) ↔ _ at hm
      rw [and_iff_right huv] at hm
      simpa only [botR, botL, topR, topL, key, readRow, firstFrame_delimit, afterFrame_delimit,
        decode_encodeNat, row, cmp, Subtype.mk_le_mk] using hm
  · have hn : n.size ≤ x.length + 1 := by
      have h := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
      rw [show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1] at h
      have := length_frames x
      omega
    change (bitEncode rows).length ≤ _
    refine (length_encode_list_le rows (B := 58 * x.length + 6) ?_).trans ?_
    · intro r hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      have hu := (Nat.size_le_size u.val.isLt.le).trans hn
      have ht := length_encode_vrec_le (row u).2 (M := S.card) (Fin.isLt _) (Fin.isLt _)
        (Fin.isLt _) (Fin.isLt _)
      change (delimit (bitEncode u.val.val) ++ bitEncode (row u).2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    · simp only [rows, List.length_map, List.length_attach]
      exact (Nat.mul_le_mul_right _ hv).trans (by nlinarith)

/-! ### The verifier on raw strings -/

private def hasArc (E u v : Bits) := inListRaw E (delimit u ++ v)

private theorem hasArc_eq {E : Bits} {es : Edges} (he : bitDecode E = some es) (u v : Bits) :
    hasArc E u v = decide ((decodeNat u, decodeNat v) ∈ es) := by
  have hp : bitDecode (delimit u ++ v) = some (decodeNat u, decodeNat v) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  unfold hasArc inListRaw
  rw [anyF_decode he (fun _ _ h => pairEqRaw_eq hp h), Bool.eq_iff_iff]
  simp

private def simple (x : Bits) :=
  let E := afterFrame x
  nodupRaw false E && allF arcOkRaw (firstFrame x) E &&
    allF (fun t e => !hasArc t (afterFrame e) (firstFrame e)) E E

private theorem simple_iff {x : Bits} {n : ℕ} {es : Edges} (hx : bitDecode x = some (n, es)) :
    simple x = true ↔ WellFormed (n, es) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have rev : allF (fun t e => !hasArc t (afterFrame e) (firstFrame e)) (afterFrame x)
      (afterFrame x) = es.all (fun e => !decide ((e.2, e.1) ∈ es)) := by
    refine allF_decode he fun b e hb => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    rw [hasArc_eq he, Option.some.inj hu, Option.some.inj hv]
  simp only [simple, nodupRaw_pair he, allF_decode he (fun _ _ h => arcOkRaw_eq (firstFrame x) h),
    rev, Option.some.inj hn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, arcOk,
    Bool.not_eq_true', decide_eq_false_iff_not, WellFormed, and_assoc, forall_and]

private def covers (w e : Bits) :=
  anyF (fun u r => decide (key r = decodeNat u)) (firstFrame e) w &&
  anyF (fun v r => decide (key r = decodeNat v)) (afterFrame e) w

private def triangle (r : Bits) :=
  !decide (topR r < topL r) && !decide (botR r < botL r) &&
    (decide (topL r = topR r) || decide (botL r = botR r))

private def reaches (r s : Bits) := !decide (topR s < topL r) || !decide (botR s < botL r)

private def comparePair (c s : Bits) :=
  let r := firstFrame c
  let E := afterFrame c
  decide (key r = key s) ||
    ((hasArc E (firstFrame r) (firstFrame s) || hasArc E (firstFrame s) (firstFrame r)) ==
      (reaches r s && reaches s r))

private def checkRow (c r : Bits) :=
  triangle r && allF comparePair (delimit r ++ afterFrame c) (firstFrame c)

private def drawing (E w : Bits) := allF covers w E && allF checkRow (delimit w ++ E) w

private theorem drawing_iff {E w : Bits} {es : Edges} {rs : List Bits} (he : bitDecode E = some es)
    (hw : undelimitBlocks w = some rs) : drawing E w = true ↔ Valid es rs := by
  have hc : allF covers w E = es.all (fun e => decide (e.1 ∈ rs.map key) &&
      decide (e.2 ∈ rs.map key)) := by
    refine allF_decode he fun b e hb => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff]
    simp only [covers, anyF, hw, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      Option.some.inj hu, Option.some.inj hv, List.mem_map]
  have hp (r s : Bits) : comparePair (delimit r ++ E) s = true ↔
      (key r ≠ key s → (Linked es (key r) (key s) ↔
        (topL r ≤ topR s ∨ botL r ≤ botR s) ∧ (topL s ≤ topR r ∨ botL s ≤ botR r))) := by
    rw [comparePair, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.eq_iff_iff,
      or_iff_not_imp_left]
    simp only [firstFrame_delimit, afterFrame_delimit, hasArc_eq he, Bool.or_eq_true,
      reaches, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_lt, Linked, key, ne_eq]
  rw [drawing, hc]
  simp only [allF, hw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    checkRow, firstFrame_delimit, afterFrame_delimit, hp, triangle, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Bool.or_eq_true, Valid, and_assoc, forall_and]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TriangleGraphRecognitionInstance) q.1).isSome && simple q.1 &&
    drawing (afterFrame q.1) q.2

/-! ### Polynomial running time, including on malformed inputs -/

private theorem polyHasArc {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun x => hasArc (E x) (u x) (v x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have test : IsPolyTime fun x => pairEqRaw (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact polyAnyF test (polyPack hu hv) he

private theorem polyReaches {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun x => reaches (r x) (s x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have l := hr.comp a
  have u := (hs.comp a).comp a
  exact combine Bool.or (polyNotB (polyNatLt (u.comp f) (l.comp f)))
    (polyNotB (polyNatLt ((u.comp a).comp a) (((l.comp a).comp a).comp f)))

private theorem polyRow : IsPolyTime fun x => checkRow (firstFrame x) (afterFrame x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have r := (f.comp f).comp f
  have s := a.comp f
  have e := f.comp a
  have pair : IsPolyTime fun x => comparePair (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNatEq r s) (combine (· == ·)
      (combine Bool.or (polyHasArc e r s) (polyHasArc e s r))
      (combine Bool.and (polyReaches (f.comp f) a) (polyReaches a (f.comp f))))
  have t := a.comp a
  have b := (t.comp a).comp a
  have tl := t.comp f
  have tr := (t.comp a).comp f
  have bl := b.comp f
  have br := b.comp a
  have tri : IsPolyTime fun x => triangle (afterFrame x) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatLt tr tl)) (polyNotB (polyNatLt br bl)))
      (combine Bool.or (polyNatEq tl tr) (polyNatEq bl br))
  exact combine Bool.and tri (polyAllF pair (polyPack a e) (f.comp f))

/-- The verifier runs in polynomial time. The input framing follows
`CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionMemNP`. -/
private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp readBits
  have w := a.comp readBits
  have E := x.comp a
  have dec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have rev : IsPolyTime fun t => !hasArc (firstFrame t) (afterFrame (afterFrame t))
      (firstFrame (afterFrame t)) := polyNotB (polyHasArc f (a.comp a) (a.comp f))
  have simpleCheck : IsPolyTime fun t => simple (unframeBits (firstFrame t)) :=
    combine Bool.and (combine Bool.and (polyNodupRaw false E) (polyAllF polyArcOkRaw (x.comp f) E))
      (polyAllF (P := fun t e => !hasArc t (afterFrame e) (firstFrame e)) rev E E)
  have found := polyNatEq (a.comp f) f
  have cover : IsPolyTime fun t => covers (firstFrame t) (afterFrame t) :=
    combine Bool.and
      (polyAnyF (P := fun u r => decide (key r = decodeNat u)) found (a.comp f) f)
      (polyAnyF (P := fun u r => decide (key r = decodeNat u)) found (a.comp a) f)
  have draw := combine Bool.and (polyAllF cover w E) (polyAllF polyRow (polyPack w E) w)
  apply polyFromRaw (combine Bool.and (combine Bool.and (dec _ x) simpleCheck) draw)
  rintro ⟨i, c⟩
  rw [show bitEncode (i, c) = delimit (bitEncode i) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, drawing]

/-- **RECOGNITION OF TRIANGLE GRAPHS (PI* GRAPHS) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem triangleGraphRecognition_mem_NP :
    triangleGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 240 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TriangleGraphRecognitionInstance) x with
  | none => simp [triangleGraphRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    have he := (decode_pair_fields hx).2
    simp only [triangleGraphRecognitionDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, simple_iff hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hv, hb⟩ := small_model hx hw hf
      exact ⟨_, by simpa using hb, hw, (drawing_iff he (undelimitBlocks_flatten_delimit rs)).mpr hv⟩
    · rintro ⟨w, -, hw, hd⟩
      cases h : undelimitBlocks w with
      | none => simp [drawing, allF, h] at hd
      | some rs => exact ⟨hw, realize ((drawing_iff he h).mp hd)⟩

end MetaMathlibExt.Complexity.NPComplete.TriangleGraphRecognition
