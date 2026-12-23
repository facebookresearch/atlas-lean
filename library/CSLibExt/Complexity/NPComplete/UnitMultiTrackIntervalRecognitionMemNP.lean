/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Unit d-track interval graph recognition belongs to NP

The certificate for `unitMultiTrackIntervalRecognition_mem_NP` need only list endpoints of
edges. The binary vertex count can be large, but we can place all missing vertices at separate
negative positions. On each track, rank the integer and fractional parts of the left endpoints
separately. Include the successor of each integer part in the ranking: a gap larger than one
must not shrink to one. This preserves even intersections at a single point.

The rank argument generalizes `CliqueBOneVPGMemNP`'s `rank_le_iff` and uses the consecutive
levels idea from `PartialThreeDimensionalGridRecognitionMemNP`. We adapt the identity coloring
check from `DomaticNumberCircularArcMemNP` to validate the input graph. As in
`GridIntersectionGraphRecognition`, we compare every pair of records, so any occurrence of
an endpoint supplies a valid representative. The verifier reads missing coordinates as zeros;
soundness needs no assumption on the contents of a record.

The argument works for any fixed number of tracks; `_hd` retains the range of the stated problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition

open TrackIntervalGraphRecognition (TrackIntervalGraphRecognitionInstance WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Code := ℕ × ℕ

/-! ### Comparing and compressing unit intervals -/

-- The first left endpoint is at most the second right endpoint.
private def reaches (p q : Code) : Bool :=
  !decide (q.1 < p.1) || (!decide (q.1 + 1 < p.1) && !decide (q.2 < p.2))

private theorem reaches_iff (p q : Code) : reaches p q = true ↔
    p.1 ≤ q.1 ∨ (p.1 ≤ q.1 + 1 ∧ p.2 ≤ q.2) := by
  simp [reaches]

private theorem unit_le (a b : ℤ) {s t : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (a : ℝ) + s ≤ b + t + 1 ↔ a ≤ b ∨ (a ≤ b + 1 ∧ s ≤ t) := by
  by_cases h : a ≤ b
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    exact iff_of_true (by linarith) (.inl h)
  by_cases h' : a ≤ b + 1
  · have : (a : ℝ) = b + 1 := by exact_mod_cast (show a = b + 1 by omega)
    simp only [h, h', false_or, true_and]
    constructor <;> intro <;> linarith
  · have : (b : ℝ) + 2 ≤ a := by exact_mod_cast (show b + 2 ≤ a by omega)
    simp only [h, h', false_and, or_self, iff_false]
    linarith

private theorem intersect_iff (x y : ℝ) :
    (Set.Icc x (x + 1) ∩ Set.Icc y (y + 1)).Nonempty ↔ x ≤ y + 1 ∧ y ≤ x + 1 := by
  simp [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, and_comm]

-- Any natural number codes a fractional part, including on arbitrary verifier payloads.
private noncomputable def fraction (k : ℕ) : ℝ := 1 - ((k : ℝ) + 1)⁻¹

private theorem fraction_mem (k : ℕ) : 0 ≤ fraction k ∧ fraction k < 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp)), sub_lt_self _ (by positivity)⟩

private noncomputable def left (p : Code) : ℝ := p.1 + fraction p.2

private theorem left_nonneg (p : Code) : 0 ≤ left p :=
  add_nonneg (Nat.cast_nonneg _) (fraction_mem _).1

private theorem left_le (p q : Code) : left p ≤ left q + 1 ↔ reaches p q = true := by
  have h : fraction p.2 ≤ fraction q.2 ↔ p.2 ≤ q.2 := by
    rw [fraction, fraction, sub_le_sub_iff_left, inv_le_inv₀ (by positivity) (by positivity)]
    simp
  have hl := unit_le (p.1 : ℤ) (q.1 : ℤ) (fraction_mem p.2).1 (fraction_mem p.2).2
    (fraction_mem q.2).1 (fraction_mem q.2).2
  rw [reaches_iff]
  rw [h, show (p.1 : ℤ) ≤ q.1 + 1 ↔ p.1 ≤ q.1 + 1 by omega] at hl
  simpa [left] using hl

private def below {α : Type} [LinearOrder α] (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card

private theorem below_le {α : Type} [LinearOrder α] {s : Finset α} {y : α} (hy : y ∈ s)
    (x : α) : below s x ≤ below s y ↔ x ≤ y := by
  have mono : Monotone (fun a : α => s.filter (· < a)) := fun _ _ h =>
    Finset.monotone_filter_right s fun _ _ hz => hz.trans_le h
  refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => Finset.card_le_card (mono h)⟩
  exact h.not_gt (Finset.card_lt_card ⟨mono hlt.le, fun sub =>
    (lt_irrefl y) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hy, hlt⟩))).2⟩)

-- Counting levels below the next integer includes exactly one more level.
private theorem below_succ {s : Finset ℤ} {a : ℤ} (ha : a ∈ s) :
    below s (a + 1) = below s a + 1 := by
  have h : s.filter (· < a + 1) = insert a (s.filter (· < a)) := by
    ext b
    simp only [Finset.mem_filter, Int.lt_add_one_iff, Finset.mem_insert, le_iff_eq_or_lt]
    by_cases he : b = a <;> simp [he, ha]
  rw [below, h, Finset.card_insert_of_notMem (by simp), below]

private theorem compress (s : Finset ℝ) : ∃ c : ℝ → Code,
    (∀ x, (c x).1 ≤ 2 * s.card ∧ (c x).2 ≤ s.card) ∧
    ∀ x y, y ∈ s → (reaches (c x) (c y) = true ↔ x ≤ y + 1) := by
  let floors := s.image Int.floor
  let levels := floors ∪ floors.image (· + 1)
  let parts := s.image Int.fract
  refine ⟨fun x => (below levels ⌊x⌋, below parts (Int.fract x)), fun x => ?_, ?_⟩
  · have h : floors.card ≤ s.card := Finset.card_image_le
    exact ⟨(Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans
      (by rw [two_mul]; exact Nat.add_le_add h (Finset.card_image_le.trans h))),
      (Finset.card_filter_le _ _).trans Finset.card_image_le⟩
  · intro x y hy
    have hf : ⌊y⌋ ∈ floors := Finset.mem_image_of_mem _ hy
    have hl : ⌊y⌋ ∈ levels := Finset.mem_union_left _ hf
    have hn : ⌊y⌋ + 1 ∈ levels := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)
    have hp : Int.fract y ∈ parts := Finset.mem_image_of_mem _ hy
    simp only [reaches_iff, ← below_succ hl, below_le hl, below_le hn, below_le hp]
    simpa only [Int.floor_add_fract] using (unit_le ⌊x⌋ ⌊y⌋ (Int.fract_nonneg x)
      (Int.fract_lt_one x) (Int.fract_nonneg y) (Int.fract_lt_one y)).symm

/-! ### Records for the endpoints of edges -/

private def label (r : Bits) : ℕ := decodeNat (firstFrame r)

private def coord (r : Bits) (j : ℕ) : Code :=
  let b := frameAt (encodeNat j) (afterFrame r)
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def meet (d : ℕ) (r s : Bits) : Bool :=
  (List.finRange d).any fun j =>
    reaches (coord r j) (coord s j) && reaches (coord s j) (coord r j)

private theorem meet_iff (d : ℕ) (r s : Bits) : meet d r s = true ↔
    ∃ j : Fin d, reaches (coord r j) (coord s j) = true ∧
      reaches (coord s j) (coord r j) = true := by
  simp [meet, List.any_eq_true, List.mem_finRange]

private def Listed (rs : List Bits) (v : ℕ) : Prop := ∃ r ∈ rs, label r = v

private def Linked (es : Edges) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

private def Valid (d : ℕ) (es : Edges) (rs : List Bits) : Prop :=
  (∀ e ∈ es, Listed rs e.1 ∧ Listed rs e.2) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, label r ≠ label s → (Linked es (label r) (label s) ↔ meet d r s = true)

private theorem sound_table {d n : ℕ} {es : Edges} {rs : List Bits} (h : Valid d es rs) :
    UnitMultiTrackIntervalRecognitionFeasible d (n, es) := by
  classical
  have select (v : Fin n) : ∃ f : Fin d → ℝ,
      (∃ r ∈ rs, label r = v.val ∧ ∀ j, f j = left (coord r j)) ∨
      (¬ Listed rs v.val ∧ ∀ j, f j = -2 * ((v.val : ℝ) + 1)) := by
    by_cases hv : Listed rs v.val
    · obtain ⟨r, hr, hl⟩ := hv
      exact ⟨_, Or.inl ⟨r, hr, hl, fun _ => rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hv, fun _ => rfl⟩⟩
  choose f hf using select
  refine ⟨f, fun u v huv => ?_⟩
  have ne : u.val ≠ v.val := mt Fin.ext huv
  have both (he : Linked es u v) : Listed rs u ∧ Listed rs v := by
    rcases he with e | e
    · exact h.1 _ e
    · exact (h.1 _ e).symm
  change (u ≠ v ∧ Linked es u v) ↔ _
  rw [and_iff_right huv]
  simp only [intersect_iff]
  rcases hf u with ⟨r, hr, hu, er⟩ | ⟨hu, er⟩ <;>
    rcases hf v with ⟨s, hs, hv, es'⟩ | ⟨hv, es'⟩
  · simp only [er, es', left_le, ← meet_iff]
    rw [← hu, ← hv]
    exact h.2 r hr s hs (by rwa [hu, hv])
  · refine ⟨fun e => (hv (both e).2).elim, ?_⟩
    rintro ⟨j, hj, -⟩
    rw [er, es'] at hj
    linarith [left_nonneg (coord r j), Nat.cast_nonneg (α := ℝ) v.val]
  · refine ⟨fun e => (hu (both e).1).elim, ?_⟩
    rintro ⟨j, -, hj⟩
    rw [er, es'] at hj
    linarith [left_nonneg (coord s j), Nat.cast_nonneg (α := ℝ) u.val]
  · refine ⟨fun e => (hu (both e).1).elim, ?_⟩
    rintro ⟨j, hj, hk⟩
    rw [er, es'] at hj hk
    rcases lt_or_gt_of_ne ne with hl | hl
    · have : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast hl
      linarith
    · have : (v.val : ℝ) + 1 ≤ u.val := by exact_mod_cast hl
      linarith

private def row {d : ℕ} (v : ℕ) (c : Fin d → Code) : Bits :=
  delimit (encodeNat v) ++ bitEncode (List.ofFn c)

private theorem coord_row {d : ℕ} (v : ℕ) (c : Fin d → Code) (j : Fin d) :
    coord (row v c) j = c j := by
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn c)) (j := encodeNat j.val)
    (by simp)
  simp only [decode_encodeNat, List.getElem_ofFn, Fin.eta] at h
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  simp only [coord, row, afterFrame_delimit]
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

-- Only the label and d pairs per record contribute to the certificate length.
private theorem table_length {d n : ℕ} {x : Bits} {es : Edges}
    (hx : bitDecode x = some (n, es)) (vs : List ℕ) (hv : ∀ v ∈ vs, v < n)
    (hlen : vs.length ≤ 2 * x.length) (c : ℕ → Fin d → Code)
    (hc : ∀ v j, (c v j).1 ≤ 4 * x.length ∧ (c v j).2 ≤ 4 * x.length) :
    (((vs.map fun v => row v (c v)).map delimit).flatten).length ≤
      2 * x.length * (4 * x.length + 7 + 2 * (d * (6 * (4 * x.length + 1) + 3))) := by
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨a, b, he, ha, -⟩ := decoded_pair_parts hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le a
    rw [show decodeNat a = n from Option.some.inj ha] at h
    rw [he, List.length_append, length_delimit]
    omega
  let data := vs.map fun v => (v, List.ofFn (c v))
  let B := 2 * x.length + 3 + d * (6 * (4 * x.length + 1) + 3)
  have he : bitEncode data = ((vs.map fun v => row v (c v)).map delimit).flatten := by
    change ((data.map bitEncode).map delimit).flatten = _
    simp only [data, List.map_map, Function.comp_def]
    rfl
  rw [← he]
  refine (MinimumEquivalentDigraph.length_encode_list_le data B ?_).trans ?_
  · simp only [data, List.forall_mem_map]
    intro v h
    have hl := (Nat.size_le_size (hv v h).le).trans hn
    have hw := witness_length_le (List.ofFn (c v)) (4 * x.length + 1)
      (List.forall_mem_ofFn_iff.mpr fun j => ⟨Nat.lt_succ_of_le (hc v j).1,
        Nat.lt_succ_of_le (hc v j).2⟩)
    rw [List.length_ofFn] at hw
    change (delimit (encodeNat v) ++ bitEncode (List.ofFn (c v))).length ≤ B
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    unfold B
    omega
  · simp only [data, List.length_map]
    exact Nat.mul_le_mul hlen (by unfold B; omega)

private theorem complete_table {d n : ℕ} {x : Bits} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : UnitMultiTrackIntervalRecognitionFeasible d (n, es)) :
    ∃ rs, Valid d es rs ∧ ((rs.map delimit).flatten).length ≤
      2 * x.length * (4 * x.length + 7 + 2 * (d * (6 * (4 * x.length + 1) + 3))) := by
  classical
  obtain ⟨l, hl⟩ := hf
  let vs := es.flatMap fun e => [e.1, e.2]
  have hv (v : ℕ) (h : v ∈ vs) : v < n := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hlen : vs.length ≤ 2 * x.length := by
    simpa [vs, List.length_flatMap, Nat.mul_comm] using
      (Nat.mul_le_mul_right 2 (decoded_snd_list_length_le hx))
  let f (j : Fin d) (v : ℕ) := if h : v < n then l ⟨v, h⟩ j else 0
  let s (j : Fin d) := (vs.map (f j)).toFinset
  choose code hb hc using fun j => compress (s j)
  let c (v : ℕ) (j : Fin d) := code j (f j v)
  let R (v : ℕ) := row v (c v)
  have lab (v : ℕ) : label (R v) = v := by simp [label, R, row]
  have mem (v : ℕ) (h : v ∈ vs) (j : Fin d) : f j v ∈ s j :=
    List.mem_toFinset.mpr (List.mem_map_of_mem h)
  refine ⟨vs.map R, ⟨?_, ?_⟩, table_length hx vs hv hlen c ?_⟩
  · intro e he
    have listed (v : ℕ) (h : v ∈ [e.1, e.2]) : Listed (vs.map R) v :=
      ⟨R v, List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, h⟩), lab v⟩
    exact ⟨listed _ (by simp), listed _ (by simp)⟩
  · simp only [List.forall_mem_map, lab]
    intro u hu v hv' hne
    have hn : (⟨u, hv u hu⟩ : Fin n) ≠ ⟨v, hv v hv'⟩ := fun h => hne (congrArg Fin.val h)
    have ha := hl _ _ hn
    change (_ ≠ _ ∧ Linked es u v) ↔ _ at ha
    rw [and_iff_right hn] at ha
    rw [ha, meet_iff]
    apply exists_congr
    intro j
    rw [intersect_iff]
    simp only [R, coord_row, c, hc j _ _ (mem v hv' j), hc j _ _ (mem u hu j)]
    simp only [f, hv u hu, hv v hv', ↓reduceDIte]
  · intro v j
    have h : (s j).card ≤ 2 * x.length :=
      (List.toFinset_card_le _).trans (by simpa using hlen)
    dsimp only [c]
    have := hb j (f j v)
    omega

/-! ### Checking the raw strings -/

private def hasLabel (v r : Bits) : Bool := decide (label r = decodeNat v)

private def covers (w e : Bits) : Bool :=
  anyF hasLabel (firstFrame e) w && anyF hasLabel (afterFrame e) w

private def isEdge (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))

private def adjacent (E r s : Bits) : Bool :=
  anyF isEdge (delimit (firstFrame r) ++ firstFrame s) E ||
    anyF isEdge (delimit (firstFrame s) ++ firstFrame r) E

-- The outer loop adds the first record to the context containing the edge list.
private def agree (d : ℕ) (c s : Bits) : Bool :=
  let r := afterFrame c
  decide (label r = label s) || (adjacent (firstFrame c) r s == meet d r s)

private def checkRow (d : ℕ) (c r : Bits) : Bool :=
  allF (agree d) (delimit (firstFrame c) ++ r) (afterFrame c)

private def checkTable (d : ℕ) (E w : Bits) : Bool :=
  allF covers w E && allF (checkRow d) (delimit E ++ w) w

private def verify (d : ℕ) (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let E := afterFrame q.1
  (bitDecode (α := TrackIntervalGraphRecognitionInstance) q.1).isSome &&
    gcCheck (delimit n ++ (delimit E ++ n)) E && checkTable d E q.2

private theorem adjacent_iff {E : Bits} {es : Edges} (he : bitDecode E = some es) (r s : Bits) :
    adjacent E r s = true ↔ Linked es (label r) (label s) := by
  have test (u v : Bits) : anyF isEdge (delimit u ++ v) E = true ↔
      (decodeNat u, decodeNat v) ∈ es := by
    rw [anyF_decode (Q := fun e => decide (e.1 = decodeNat u) && decide (e.2 = decodeNat v)) he]
    · simp [List.any_eq_true]
    · intro b e hb
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
      simp only [isEdge, firstFrame_delimit, afterFrame_delimit,
        show decodeNat (firstFrame b) = e.1 from Option.some.inj h₁,
        show decodeNat (afterFrame b) = e.2 from Option.some.inj h₂]
  rw [adjacent, Bool.or_eq_true, test, test]
  rfl

private theorem table_iff {d : ℕ} {E w : Bits} {es : Edges} {rs : List Bits}
    (he : bitDecode E = some es) (hw : undelimitBlocks w = some rs) :
    checkTable d E w = true ↔ Valid d es rs := by
  let listed (v : ℕ) := rs.any fun r => decide (label r = v)
  have h : allF covers w E = es.all fun e => listed e.1 && listed e.2 := by
    refine allF_decode he fun b e hb => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    unfold covers hasLabel
    simp only [anyF, hw, listed,
      show decodeNat (firstFrame b) = e.1 from Option.some.inj hu,
      show decodeNat (afterFrame b) = e.2 from Option.some.inj hv]
  have pair (r s : Bits) : agree d (delimit E ++ r) s = true ↔
      (label r ≠ label s → (Linked es (label r) (label s) ↔ meet d r s = true)) := by
    simp only [agree, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    rw [Bool.eq_iff_iff, adjacent_iff he, imp_iff_not_or, not_not]
  rw [checkTable, h]
  simp only [Valid, Bool.and_eq_true, List.all_eq_true, Listed, listed, List.any_eq_true,
    decide_eq_true_eq, allF, hw, checkRow, firstFrame_delimit, afterFrame_delimit, pair]

-- The identity-color check adapts `simple_iff` from `DomaticNumberCircularArcMemNP`.
private theorem graph_ok (n : ℕ) (es : Edges) : ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (sound h).1, fun ⟨hd, hw⟩ => ?_⟩
  have eq := recs_map es id
  simp only [List.map_id_fun, id_eq] at eq
  simp only [ok, eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, hd.imp_of_mem fun {e f} he hf hne => ?_⟩
  · intro e he
    obtain ⟨hu, hv, hn, -⟩ := hw e he
    exact ⟨hu, hv, hu, hv, hn, hn⟩
  · rw [pairOk_iff]
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw e he).2.2.2
      ((Prod.ext h.2 h.1 : (e.2, e.1) = f).symm ▸ hf), id, id, id, id⟩

private theorem verify_iff {d n : ℕ} {x w : Bits} {es : Edges} (hx : bitDecode x = some (n, es)) :
    verify d (x, w) = true ↔ WellFormed (n, es) ∧ checkTable d (afterFrame x) w = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, Option.isSome_some, Bool.true_and, gcCheck,
    GraphColoring.GraphColoringInstance, Top.decode_delimit_append, hn, he, Option.bind_some,
    Option.map_some, Bool.and_eq_true, graph_ok]

/-! ### Polynomial time on arbitrary verifier inputs -/

private theorem polyReaches {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s)
    (j : ℕ) : IsPolyTime fun x => reaches (coord (r x) j) (coord (s x) j) := by
  have a := polyFrameAt (polyConst (encodeNat j)) (hr.comp polyAfterFrame)
  have b := polyFrameAt (polyConst (encodeNat j)) (hs.comp polyAfterFrame)
  have hi := a.comp polyFirstFrame
  have hj := b.comp polyFirstFrame
  have next := polyNatLt (polyEncodeAdd hj (polyConst (encodeNat 1))) hi
  simp only [decode_encodeNat] at next
  exact combine Bool.or (polyNotB (polyNatLt hj hi)) (combine Bool.and (polyNotB next)
    (polyNotB (polyNatLt (b.comp polyAfterFrame) (a.comp polyAfterFrame))))

private theorem polyMeet (d : ℕ) {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun x => meet d (r x) (s x) := by
  unfold meet
  generalize List.finRange d = js
  induction js with
  | nil => exact polyHead (polyConst [])
  | cons j _ ih =>
    exact combine Bool.or (combine Bool.and (polyReaches hr hs j) (polyReaches hs hr j)) ih

private theorem polyTable (d : ℕ) {E w : Bits → Bits} (he : IsPolyTime E) (hw : IsPolyTime w) :
    IsPolyTime fun x => checkTable d (E x) (w x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have lab : IsPolyTime fun x => hasLabel (firstFrame x) (afterFrame x) :=
    polyNatEq (A.comp F) F
  have cov : IsPolyTime fun x => covers (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyAnyF lab (A.comp F) F) (polyAnyF lab (A.comp A) F)
  have edge : IsPolyTime fun x => isEdge (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A))
  have u := (F.comp A).comp F
  have v := A.comp F
  have adj := combine Bool.or (polyAnyF edge (polyPack u v) (F.comp F))
    (polyAnyF edge (polyPack v u) (F.comp F))
  have pair : IsPolyTime fun x => agree d (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNatEq u v) (combine (· == ·) adj (polyMeet d (F.comp A) A))
  have one : IsPolyTime fun x => checkRow d (firstFrame x) (afterFrame x) :=
    polyAllF pair (polyPack (F.comp F) A) (F.comp A)
  exact combine Bool.and (polyAllF cov hw he) (polyAllF one (polyPack he hw) hw)

private theorem polyVerify (d : ℕ) : IsPolyTime (verify d) := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp bits
  have hw := polyAfterFrame.comp bits
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have dec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have graph := (polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  refine polyFromRaw (combine Bool.and (combine Bool.and (dec _ hx) graph)
    (polyTable d he hw)) fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem memNP (d : ℕ) : unitMultiTrackIntervalRecognitionDec d ∈ Cslib.Complexity.NP := by
  let X := Polynomial.X (R := ℕ)
  refine ⟨2 * X * (4 * X + 7 + 2 * (Polynomial.C d * (6 * (4 * X + 1) + 3))),
    verify d, polyVerify d, fun x => ?_⟩
  cases hx : bitDecode (α := TrackIntervalGraphRecognitionInstance) x with
  | none => simp [unitMultiTrackIntervalRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    have he := (decode_pair_fields hx).2
    simp only [unitMultiTrackIntervalRecognitionDec, hx, decide_eq_true_eq, verify_iff hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hv, hb⟩ := complete_table hx hw hf
      exact ⟨(rs.map delimit).flatten, by simpa [X] using hb, hw,
        (table_iff he (undelimitBlocks_flatten_delimit rs)).mpr hv⟩
    · rintro ⟨w, -, hw, hc⟩
      cases h : undelimitBlocks w with
      | none => simp [checkTable, allF, h] at hc
      | some rs => exact ⟨hw, sound_table ((table_iff he h).mp hc)⟩

/-- **UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiTrackIntervalRecognition_mem_NP (d : ℕ) (_hd : 2 ≤ d) :
    unitMultiTrackIntervalRecognitionDec d ∈ Cslib.Complexity.NP :=
  memNP d

end MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
