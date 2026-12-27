/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain

/-!
# DECISION TREE with at most three positives belongs to NP

The certificate lists one row per subtree: its objects and a unary budget for its external
path length measured from its own root. A singleton needs no further justification. For every
other row the verifier finds a listed test and two rows for the two parts of the split. Their
budgets plus the length of the parent object list must equal the parent budget. Thus the verifier
only needs bounded searches through lists, not a machine that traverses an encoded tree.

A nonempty object list makes both child budgets strictly smaller. This rules out circular
justifications, even for a malicious table with repeated rows or objects. Conversely, an
identifying tree on `n` objects has `2n - 1` rows and each budget is at most `n²`. A listed test
bounds `n` by the input length; without tests only a single leaf can work.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

open DecisionTree (Tree DecisionTreeInstance Identifies externalPathLength test)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Local conditions on rows -/

private abbrev Row := List ℕ × List ℕ

private def part (S : Finset ℕ) (T : List Bool) (b : Bool) : Finset ℕ :=
  S.filter fun x => T.getD x false = b

private def Step (tests : List (List Bool)) (w : List Row) (r : Row) : Prop :=
  0 < r.1.length ∧ (r.1.length = 1 ∨
    ∃ T ∈ tests, ∃ z ∈ w, ∃ o ∈ w,
      z.1.toFinset = part r.1.toFinset T false ∧ o.1.toFinset = part r.1.toFinset T true ∧
      r.2.length = r.1.length + z.2.length + o.2.length)

private def Valid (i : DecisionTreeInstance) (w : List Row) : Prop :=
  WellFormed i ∧ (∀ r ∈ w, Step i.2.1 w r) ∧
    ∃ r ∈ w, r.1.length = i.1 ∧ (r.1 ++ [i.1]).Pairwise (· < ·) ∧ r.2.length ≤ i.2.2

private theorem part_card (S : Finset ℕ) (T : List Bool) :
    (part S T false).card + (part S T true).card = S.card := by
  simpa [part] using S.card_filter_add_card_filter_not (fun x => T.getD x false = false)

private theorem down_one {i : DecisionTreeInstance} {S : Finset ℕ} {tr : Tree}
    (h : Identifies i S tr) (d : ℕ) :
    externalPathLength (d + 1) tr = externalPathLength d tr + S.card := by
  induction tr generalizing S d with
  | leaf x => simp [Identifies] at h; simp [h, externalPathLength]
  | node t z o iz io =>
    rw [Identifies] at h
    rw [externalPathLength, externalPathLength, iz h.2.1, io h.2.2]
    have hc := part_card S (i.2.1.getD t [])
    unfold part at hc
    unfold test
    omega

private theorem node_cost {i : DecisionTreeInstance} {S : Finset ℕ} {t : ℕ} {z o : Tree}
    (h : Identifies i S (.node t z o)) :
    externalPathLength 0 (.node t z o) = S.card + externalPathLength 0 z +
      externalPathLength 0 o := by
  rw [Identifies] at h
  rw [externalPathLength, down_one h.2.1, down_one h.2.2]
  have hc := part_card S (i.2.1.getD t [])
  unfold part at hc
  unfold test
  omega

private theorem tree_bounds {i : DecisionTreeInstance} {S : Finset ℕ} {tr : Tree}
    (h : Identifies i S tr) : 0 < S.card ∧ externalPathLength 0 tr ≤ S.card ^ 2 := by
  induction tr generalizing S with
  | leaf x => rw [Identifies] at h; simp [h, externalPathLength]
  | node t z o iz io =>
    rw [node_cost h]
    rw [Identifies] at h
    obtain ⟨hz, hzc⟩ := iz h.2.1
    obtain ⟨ho, hoc⟩ := io h.2.2
    have hc := part_card S (i.2.1.getD t [])
    unfold part at hc
    unfold test at hz ho hzc hoc
    rw [← hc]
    exact ⟨by omega, by nlinarith⟩

/-- Each row yields an identifying tree within budget: a split pays at least once per distinct
object, even when the list repeats an index. -/
private theorem realize {i : DecisionTreeInstance} {w : List Row}
    (hw : ∀ r ∈ w, Step i.2.1 w r) (r : Row) (hr : r ∈ w) :
    ∃ tr, Identifies i r.1.toFinset tr ∧ externalPathLength 0 tr ≤ r.2.length := by
  induction r using WellFounded.induction (measure (fun r : Row => r.2.length)).wf with
  | h r ih =>
    obtain ⟨hp, hs⟩ := hw r hr
    rcases hs with hl | ⟨T, hT, z, hz, o, ho, ez, eo, hc⟩
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
      exact ⟨.leaf x, by simp [Identifies, hx], by simp [externalPathLength]⟩
    obtain ⟨tz, htz, bz⟩ := ih z (show z.2.length < r.2.length by omega) hz
    obtain ⟨to', hto, bo⟩ := ih o (show o.2.length < r.2.length by omega) ho
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hT
    rw [ez] at htz
    rw [eo] at hto
    have hnode : Identifies i r.1.toFinset (.node t tz to') := by
      rw [Identifies]
      simp only [test, List.getD_eq_getElem _ _ ht]
      exact ⟨ht, htz, hto⟩
    refine ⟨_, hnode, ?_⟩
    rw [node_cost hnode]
    have hcard := List.toFinset_card_le (l := r.1)
    omega

private theorem sound {i : DecisionTreeInstance} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ DecisionTree.DecisionTreeFeasible i := by
  obtain ⟨hw, hs, r, hr, hl, hp, hb⟩ := h
  obtain ⟨tr, ht, hc⟩ := realize (i := i) hs r hr
  obtain ⟨hord, -, hend⟩ := List.pairwise_append.mp hp
  have he : r.1.toFinset = Finset.range i.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_range.mpr (hend x (List.mem_toFinset.mp hx) _ (by simp))
    · rw [List.toFinset_card_of_nodup (hord.imp ne_of_lt), Finset.card_range, hl]
  rw [he] at ht
  exact ⟨hw, tr, ht, hc.trans hb⟩

/-! ### Constructing a short table -/

private def row (S : Finset ℕ) (tr : Tree) : Row :=
  (S.sort, List.replicate (externalPathLength 0 tr) 0)

private def table (i : DecisionTreeInstance) (S : Finset ℕ) : Tree → List Row
  | .leaf x => [row S (.leaf x)]
  | .node t z o => row S (.node t z o) ::
      (table i (part S (i.2.1.getD t []) false) z ++ table i (part S (i.2.1.getD t []) true) o)

private theorem row_mem (i : DecisionTreeInstance) (S : Finset ℕ) (tr : Tree) :
    row S tr ∈ table i S tr := by cases tr <;> simp [table]

private theorem table_steps {i : DecisionTreeInstance} {S : Finset ℕ} {tr : Tree}
    (h : Identifies i S tr) {w : List Row} (hw : table i S tr ⊆ w) :
    ∀ r ∈ table i S tr, Step i.2.1 w r := by
  induction tr generalizing S with
  | leaf x =>
    rw [Identifies] at h
    simp [table, Step, row, h]
  | node t z o iz io =>
    have hc := node_cost h
    have hp := (tree_bounds h).1
    rw [Identifies] at h
    let T := i.2.1.getD t []
    have hz : table i (part S T false) z ⊆ w := fun a ha =>
      hw (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    have ho : table i (part S T true) o ⊆ w := fun a ha =>
      hw (List.mem_cons_of_mem _ (List.mem_append_right _ ha))
    intro r hr
    rw [table, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · have hT : T ∈ i.2.1 := by
        rw [show T = i.2.1[t] from List.getD_eq_getElem _ _ h.1]
        exact List.getElem_mem _
      refine ⟨by simpa [row] using hp, Or.inr ⟨T, hT, _, hz (row_mem ..), _, ho (row_mem ..), ?_⟩⟩
      simp [row, hc]
    · exact iz h.2.1 hz _ hr
    · exact io h.2.2 ho _ hr

private theorem complete {i : DecisionTreeInstance} (hw : WellFormed i) {tr : Tree}
    (h : Identifies i (Finset.range i.1) tr) (hc : externalPathLength 0 tr ≤ i.2.2) :
    Valid i (table i (Finset.range i.1) tr) := by
  refine ⟨hw, table_steps h (List.Subset.refl _), _, row_mem .., ?_⟩
  simp only [row, Finset.sort_range, List.length_range, List.length_replicate, ← List.range_succ]
  exact ⟨trivial, List.pairwise_lt_range, hc⟩

private theorem row_size {i : DecisionTreeInstance} {S : Finset ℕ} {tr : Tree}
    (h : Identifies i S tr) (hs : S ⊆ Finset.range i.1) :
    (delimit (bitEncode (row S tr))).length ≤ 12 * (i.1 + 1) ^ 2 := by
  have hn := Finset.card_le_card hs
  rw [Finset.card_range] at hn
  have ha := bounded_nat_list_encode_length_le S.sort i.1 (by simpa using hn)
    (fun a ha => Finset.mem_range.mp (hs ((Finset.mem_sort _).mp ha)))
  have hb := list_nat_encode_length_le (List.replicate (externalPathLength 0 tr) 0) 0
    (by simp)
  have hc := (tree_bounds h).2.trans (Nat.pow_le_pow_left hn 2)
  change (delimit (delimit (bitEncode S.sort) ++
    bitEncode (List.replicate (externalPathLength 0 tr) (0 : ℕ)))).length ≤ _
  simp only [List.length_replicate, List.length_append, length_delimit] at hb ⊢
  nlinarith

private theorem table_size {i : DecisionTreeInstance} {S : Finset ℕ} {tr : Tree}
    (h : Identifies i S tr) (hs : S ⊆ Finset.range i.1) :
    (bitEncode (table i S tr)).length + 12 * (i.1 + 1) ^ 2 ≤
      2 * S.card * (12 * (i.1 + 1) ^ 2) := by
  induction tr generalizing S with
  | leaf x =>
    have hr := row_size h hs
    rw [Identifies] at h
    change (delimit (bitEncode (row S (.leaf x))) ++ []).length + _ ≤ _
    rw [List.append_nil, h, Finset.card_singleton, mul_one, two_mul]
    rw [h] at hr
    exact Nat.add_le_add_right hr _
  | node t z o iz io =>
    have hr := row_size h hs
    rw [Identifies] at h
    let T := i.2.1.getD t []
    have hz := iz h.2.1 ((Finset.filter_subset _ S).trans hs)
    have ho := io h.2.2 ((Finset.filter_subset _ S).trans hs)
    have enc (a b : List Row) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
      change (((a ++ b).map bitEncode).map delimit).flatten = _
      rw [List.map_append, List.map_append, List.flatten_append]
      rfl
    change (delimit (bitEncode (row S (.node t z o))) ++
      bitEncode (table i (part S T false) z ++ table i (part S T true) o)).length + _ ≤ _
    rw [enc, List.length_append, List.length_append, ← part_card S T, mul_add, add_mul]
    unfold part T
    unfold test at hz ho
    omega

private theorem short {i : DecisionTreeInstance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) {tr : Tree} (h : Identifies i (Finset.range i.1) tr) :
    (bitEncode (table i (Finset.range i.1) tr)).length ≤ 24 * (x.length + 2) ^ 3 := by
  have hn : i.1 ≤ x.length + 1 := by
    cases ht : i.2.1 with
    | nil =>
      cases tr with
      | leaf a =>
        rw [Identifies] at h
        have hc := congrArg Finset.card h
        simp only [Finset.card_range, Finset.card_singleton] at hc
        omega
      | node t z o => simp [Identifies, ht] at h
    | cons T ts =>
      have he := hw.1.1 T (by rw [ht]; simp)
      obtain ⟨p, r, hpr, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
      obtain ⟨u, v, huv, hu, -⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hr
      rw [ht] at hu
      have hl := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hu
      simp only [List.map_cons, List.sum_cons] at hl
      rw [hpr, huv, List.length_append, List.length_append, length_delimit, length_delimit]
      omega
  have hb := table_size h (Finset.Subset.refl _)
  rw [Finset.card_range] at hb
  calc
    _ ≤ 2 * i.1 * (12 * (i.1 + 1) ^ 2) := (Nat.le_add_right _ _).trans hb
    _ ≤ 2 * (x.length + 2) * (12 * (x.length + 2) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2))
    _ = _ := by ring

/-! ### Raw checks on frames

Each search over a list carries a fixed context `c`. Starting at `stepRaw` with the table and
tests, the nested searches select a test, a zero row and a one row. At `forkRaw` the context
holds the zero row, the test and the parent row. The final `all2` compares frame counts only:
the second field of each row stores the budget as a list whose values do not matter.

For the root, comparing consecutive indices with `n` as a final sentinel checks that the `n`
entries are strictly increasing below `n`. No loop runs up to a binary-encoded bound.
-/

private abbrev Bits := List Bool

private def containsRaw (s x : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) x s

private def outcomeRaw (T x : Bits) : Bool := frameLt x T && (frameAt x T).headD false

/-- Check both inclusions by testing all indices occurring on either side. -/
private def agreesRaw (b : Bool) (c x : Bits) : Bool :=
  containsRaw (firstFrame c) x == (containsRaw (firstFrame (afterFrame c)) x &&
    (outcomeRaw (afterFrame (afterFrame c)) x == b))

private def sideRaw (b : Bool) (T s v : Bits) : Bool :=
  allF (agreesRaw b) (delimit v ++ (delimit s ++ T)) (v ++ s)

private def forkRaw (c o : Bits) : Bool :=
  let z := firstFrame c
  let T := firstFrame (afterFrame c)
  let r := afterFrame (afterFrame c)
  sideRaw false T (firstFrame r) (firstFrame z) &&
    sideRaw true T (firstFrame r) (firstFrame o) &&
    all2 (fun _ _ _ => true) [] (afterFrame r) (firstFrame r ++ afterFrame z ++ afterFrame o)

private def zeroRaw (c z : Bits) : Bool :=
  anyF forkRaw (delimit z ++ afterFrame c) (firstFrame c)

private def splitRaw (c T : Bits) : Bool :=
  anyF zeroRaw (delimit (firstFrame c) ++ (delimit T ++ afterFrame c)) (firstFrame c)

private def stepRaw (c r : Bits) : Bool :=
  frameLt [] (firstFrame r) && (frameCountEq (encodeNat 1) (firstFrame r) ||
    anyF splitRaw (delimit (firstFrame c) ++ r) (afterFrame c))

private def rootRaw (x r : Bits) : Bool :=
  let s := firstFrame r
  frameCountEq (firstFrame x) s &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] s
      (afterFrame s ++ delimit (firstFrame x)) &&
    !frameLt (afterFrame (afterFrame x)) (afterFrame r)

/-- Emit one bit at the end of each positive test entry. -/
private def positives : Bits → Bits :=
  blocks [] (fun _ => []) (fun last => if last = some true then [true] else [])

private def testRaw (n T : Bits) : Bool :=
  frameCountEq n T && (positives T).tail.tail.tail.isEmpty

private def checkRaw (x w : Bits) : Bool :=
  let tests := firstFrame (afterFrame x)
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    allF testRaw (firstFrame x) tests && allF stepRaw (delimit w ++ tests) w && anyF rootRaw x w

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := DecisionTreeInstance) p.1).isSome &&
    (bitDecode (α := List Row) p.2).isSome && checkRaw p.1 p.2

/-! ### Relating the searches to the decoded table -/

private theorem search_iff {α : Type} [BitstringEncoding α] {s c : Bits} {l : List α}
    (hs : bitDecode s = some l) {p : Bits → Bits → Bool} (P : α → Prop)
    (h : ∀ a y, bitDecode a = some y → (p c a ↔ P y)) :
    anyF p c s ↔ ∃ y ∈ l, P y := by
  classical
  rw [anyF_decode hs (Q := fun y => decide (P y)) (fun a y ha =>
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h a y ha))]
  simp

private theorem every_iff {α : Type} [BitstringEncoding α] {s c : Bits} {l : List α}
    (hs : bitDecode s = some l) {p : Bits → Bits → Bool} (P : α → Prop)
    (h : ∀ a y, bitDecode a = some y → (p c a ↔ P y)) :
    allF p c s ↔ ∀ y ∈ l, P y := by
  classical
  rw [allF_decode hs (Q := fun y => decide (P y)) (fun a y ha =>
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h a y ha))]
  simp

private theorem join_lists {s v : Bits} {S V : List ℕ}
    (hs : bitDecode s = some S) (hv : bitDecode v = some V) :
    bitDecode (s ++ v) = some (S ++ V) := by
  rw [decode_list_nat] at hs hv ⊢
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [blocks_decode_sound ha, blocks_decode_sound hb, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

private theorem contains_iff {s x : Bits} {S : List ℕ} {a : ℕ} (hs : bitDecode s = some S)
    (hx : bitDecode x = some a) : containsRaw s x ↔ a ∈ S := by
  unfold containsRaw
  rw [search_iff hs (fun y => a = y) (fun b y hb => by
    simp only [decide_eq_true_eq, Option.some.inj hx, Option.some.inj hb])]
  simp

private theorem outcome_eq {t x : Bits} {T : List Bool} {a : ℕ} (ht : bitDecode t = some T)
    (hx : bitDecode x = some a) : outcomeRaw t x = T.getD a false := by
  have he : decodeNat x = a := Option.some.inj hx
  subst a
  rw [outcomeRaw, frameLt_decode ht]
  by_cases h : decodeNat x < T.length
  · simp [h, bool_eq_of_decode (frameAt_decode ht h)]
  · simp [h, List.getD_eq_getElem?_getD]

private theorem side_iff {s v t : Bits} {S V : List ℕ} {T : List Bool} (b : Bool)
    (ht : bitDecode t = some T) (hs : bitDecode s = some S) (hv : bitDecode v = some V) :
    sideRaw b t s v ↔ V.toFinset = part S.toFinset T b := by
  unfold sideRaw
  rw [every_iff (join_lists hv hs) (fun a => a ∈ V ↔ a ∈ S ∧ T.getD a false = b) (by
    intro x a hx
    simp only [agreesRaw, firstFrame_delimit, afterFrame_delimit, beq_iff_eq, outcome_eq ht hx]
    rw [Bool.eq_iff_iff, contains_iff hv hx, Bool.and_eq_true, contains_iff hs hx, beq_iff_eq])]
  simp only [Finset.ext_iff, part, Finset.mem_filter, List.mem_toFinset, List.mem_append]
  exact ⟨fun h a => ⟨fun ha => (h a (.inl ha)).mp ha, fun ha => (h a (.inr ha.1)).mpr ha⟩,
    fun h a _ => h a⟩

private theorem fork_iff {r t z o : Bits} {R Z O : Row} {T : List Bool}
    (hr : bitDecode r = some R) (ht : bitDecode t = some T) (hz : bitDecode z = some Z)
    (ho : bitDecode o = some O) :
    forkRaw (delimit z ++ (delimit t ++ r)) o ↔
      Z.1.toFinset = part R.1.toFinset T false ∧ O.1.toFinset = part R.1.toFinset T true ∧
      R.2.length = R.1.length + Z.2.length + O.2.length := by
  obtain ⟨rs, rc⟩ := decode_pair_fields hr
  obtain ⟨zs, zc⟩ := decode_pair_fields hz
  obtain ⟨os, oc⟩ := decode_pair_fields ho
  simp only [forkRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    side_iff false ht rs zs, side_iff true ht rs os]
  rw [all2_decode rc (join_lists (join_lists rs zc) oc) (Q := fun _ _ => true)
    (fun _ _ _ _ _ _ => rfl)]
  simp [and_assoc, Nat.add_assoc]

private theorem step_iff {w u r : Bits} {W : List Row} {U : List (List Bool)} {R : Row}
    (hw : bitDecode w = some W) (hu : bitDecode u = some U) (hr : bitDecode r = some R) :
    stepRaw (delimit w ++ u) r ↔ Step U W R := by
  have hs := (decode_pair_fields hr).1
  simp only [stepRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hs,
    frameCountEq_decode hs, decode_encodeNat, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Step]
  refine and_congr_right fun _ => or_congr_right ?_
  refine search_iff hu _ fun t T ht => ?_
  simp only [splitRaw, firstFrame_delimit, afterFrame_delimit]
  refine search_iff hw _ fun z Z hz => ?_
  simp only [zeroRaw, firstFrame_delimit, afterFrame_delimit]
  exact search_iff hw _ fun o O ho => fork_iff hr ht hz ho

private theorem root_iff {x r : Bits} {i : DecisionTreeInstance} {R : Row}
    (hx : bitDecode x = some i) (hr : bitDecode r = some R) :
    rootRaw x r ↔ 0 < R.1.length ∧ R.1.length = i.1 ∧
      (R.1 ++ [i.1]).Pairwise (· < ·) ∧ R.2.length ≤ i.2.2 := by
  obtain ⟨hn, hu⟩ := decode_pair_fields hx
  have hk := (decode_pair_fields hu).2
  obtain ⟨hs, hc⟩ := decode_pair_fields hr
  have hnext : bitDecode (afterFrame (firstFrame r) ++ delimit (firstFrame x)) =
      some (R.1.tail ++ [i.1]) := by
    apply join_lists
    · rw [decode_list_nat] at hs ⊢
      obtain ⟨ps, hb, hps⟩ := Option.map_eq_some_iff.mp hs
      rw [blocks_decode_sound hb, ← hps]
      cases ps <;> simp [undelimitBlocks_flatten_delimit, show undelimitBlocks [] = some [] by rfl]
    · rw [decode_list_nat, ← Option.some.inj hn]
      have he := undelimitBlocks_flatten_delimit [firstFrame x]
      simpa using congrArg (Option.map (List.map decodeNat)) he
  rw [rootRaw, Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hs,
    all2_decode hs hnext (Q := fun a b => decide (a < b)) (fun _ _ _ _ ha hb => by
      rw [Option.some.inj ha, Option.some.inj hb]), frameLt_decode hc]
  simp only [Option.some.inj hn, Option.some.inj hk, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true, and_assoc]
  cases R.1 with
  | nil => simp
  | cons a l =>
    rw [← List.isChain_iff_pairwise, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    simp

private theorem positives_length {t : Bits} {T : List Bool} (ht : bitDecode t = some T) :
    (positives t).length = T.count true := by
  obtain ⟨ps, hb, hps⟩ := Option.bind_eq_some_iff.mp ht
  rw [blocks_decode_sound hb]
  have h := List.mapM_eq_some_iff_forall₂.mp hps
  clear ht hps hb
  unfold positives
  induction h with
  | nil => simp
  | @cons p a ps T ha _ ih =>
    rw [List.map_cons, List.flatten_cons, blocks_frame, bool_eq_of_decode ha]
    cases a <;> simp [ih]

private theorem check_iff {x w : Bits} {i : DecisionTreeInstance} {W : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) : checkRaw x w ↔ Valid i W := by
  obtain ⟨hn, hu⟩ := decode_pair_fields hx
  obtain ⟨ht, hk⟩ := decode_pair_fields hu
  simp only [checkRaw, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hk]
  rw [every_iff ht (fun T => T.length = i.1 ∧ T.count true ≤ 3) (by
    intro t T hT
    rw [testRaw, frameCountEq_decode hT, Option.some.inj hn, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff, ← List.length_eq_zero_iff, List.length_tail, List.length_tail,
      List.length_tail, positives_length hT]
    omega), every_iff hw (Step i.2.1 W) (fun _ _ => step_iff hw ht)]
  have form : (decodeNat [] < i.2.2 ∧ ∀ T ∈ i.2.1, T.length = i.1 ∧ T.count true ≤ 3) ↔
      WellFormed i := by
    exact ⟨fun ⟨hp, h⟩ => ⟨⟨fun T hT => (h T hT).1, hp⟩, fun T hT => (h T hT).2⟩,
      fun h => ⟨h.1.2, fun T hT => ⟨h.1.1 T hT, h.2 T hT⟩⟩⟩
  rw [form, and_assoc, Valid]
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  rw [search_iff hw (fun R => 0 < R.1.length ∧ R.1.length = i.1 ∧
      (R.1 ++ [i.1]).Pairwise (· < ·) ∧ R.2.length ≤ i.2.2) (fun _ _ => root_iff hx)]
  exact ⟨fun ⟨R, hR, _, hv⟩ => ⟨R, hR, hv⟩, fun ⟨R, hR, hv⟩ => ⟨R, hR, (hs R hR).1, hv⟩⟩

/-! ### Polynomial running time on all bit strings -/

private theorem polyContains {s x : Bits → Bits} (hs : IsPolyTime s) (hx : IsPolyTime x) :
    IsPolyTime fun q => containsRaw (s q) (x q) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hx hs

private theorem polySide (b : Bool) {t s v : Bits → Bits} (ht : IsPolyTime t) (hs : IsPolyTime s)
    (hv : IsPolyTime v) : IsPolyTime fun q => sideRaw b (t q) (s q) (v q) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have T := (f.comp a).comp a
  have out : IsPolyTime fun q => outcomeRaw (afterFrame (afterFrame (firstFrame q)))
      (afterFrame q) := combine Bool.and (polyFrameLt a T) (polyHead (polyFrameAt a T))
  have ok : IsPolyTime fun q => agreesRaw b (firstFrame q) (afterFrame q) :=
    combine (fun x y => x == y) (polyContains (f.comp f) a)
      (combine Bool.and (polyContains ((f.comp a).comp f) a)
        (combine (fun x _ => x == b) out out))
  exact polyAllF ok (polyPack hv (polyPack hs ht)) (polyAppend hv hs)

private theorem polyFork : IsPolyTime fun q => forkRaw (firstFrame q) (afterFrame q) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have z := f.comp f
  have t := (f.comp a).comp f
  have r := (f.comp a).comp a
  have always : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
  exact combine Bool.and
    (combine Bool.and (polySide false t (r.comp f) (z.comp f))
      (polySide true t (r.comp f) (a.comp f)))
    (polyAll2 (P := fun _ _ _ => true) always (polyConst []) (r.comp a)
      (polyAppend (polyAppend (r.comp f) (z.comp a)) (a.comp a)))

private theorem polyStep : IsPolyTime fun q => stepRaw (firstFrame q) (afterFrame q) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hz : IsPolyTime fun q => zeroRaw (firstFrame q) (afterFrame q) :=
    polyAnyF polyFork (polyPack a (f.comp a)) (f.comp f)
  have ht : IsPolyTime fun q => splitRaw (firstFrame q) (afterFrame q) :=
    polyAnyF hz (polyPack (f.comp f) (polyPack a (f.comp a))) (f.comp f)
  exact combine Bool.and (polyFrameLt (polyConst []) (a.comp f))
    (combine Bool.or (polyFrameCountEq (polyConst (encodeNat 1)) (a.comp f))
      (polyAnyF ht (polyPack (f.comp f) a) (f.comp a)))

private theorem polyRoot : IsPolyTime fun q => rootRaw (firstFrame q) (afterFrame q) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := f.comp f
  have s := a.comp f
  exact combine Bool.and (combine Bool.and (polyFrameCountEq n s)
    (polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
      (polyNatLt (a.comp f) (a.comp a)) (polyConst []) s
      (polyAppend (s.comp a) (n.comp polyDelimit))))
    (polyNotB (polyFrameLt ((f.comp a).comp a) (a.comp a)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun q => checkRaw (x q) (w q) := by
  have hp : IsPolyTime positives := polyBlocks _ _ _
  have htest : IsPolyTime fun q => testRaw (firstFrame q) (afterFrame q) :=
    combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
      (((((polyAfterFrame.comp hp).comp polyTail).comp polyTail).comp polyTail).comp polyIsEmpty)
  have rest := hx.comp polyAfterFrame
  have tests := rest.comp polyFirstFrame
  have pos := polyNatLt (polyConst []) (rest.comp polyAfterFrame)
  have form := combine Bool.and pos (polyAllF htest (hx.comp polyFirstFrame) tests)
  exact combine Bool.and (combine Bool.and form (polyAllF polyStep (polyPack hw tests) hw))
    (polyAnyF polyRoot hx hw)

private theorem polyVerify : IsPolyTime verify := by
  have hlist := polyDecodable_list polyDecodable_nat
  have htable : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hlist hlist)
  have hinput : PolyDecodable DecisionTreeInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp unpack
  have hw := polyAfterFrame.comp unpack
  refine polyFromRaw (combine Bool.and (combine Bool.and (hinput _ hx) (htable _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **DECISION TREE (tests with at most three positives) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem decisionTreeThreePositives_mem_NP :
    decisionTreeThreePositivesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + Polynomial.C 2) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DecisionTreeInstance) x with
  | none => simp [decisionTreeThreePositivesDec, hx, verify]
  | some i =>
    simp only [decisionTreeThreePositivesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, tr, h, hc⟩
      refine ⟨bitEncode (table i (Finset.range i.1) tr), ?_, ?_⟩
      · simpa using short hx hw h
      · have hv := (check_iff hx (bitDecode_bitEncode _)).mpr (complete hw h hc)
        simp [verify, hx, hv]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some W =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((check_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
