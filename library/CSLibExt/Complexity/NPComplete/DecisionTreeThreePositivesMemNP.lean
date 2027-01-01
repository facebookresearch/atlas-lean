/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort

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
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Local conditions on rows -/

private abbrev Row := List ℕ × List ℕ

private def part (S : Finset ℕ) (T : List Bool) (b : Bool) : Finset ℕ :=
  S.filter fun x => T.getD x false = b

private def Step (tests : List (List Bool)) (w : List Row) (r : Row) : Prop :=
  0 < r.1.length ∧ (r.1.length = 1 ∨
    ∃ T ∈ tests, ∃ z ∈ w, ∃ o ∈ w,
      z.1.toFinset = part r.1.toFinset T false ∧ o.1.toFinset = part r.1.toFinset T true ∧
      r.2.length = r.1.length + z.2.length + o.2.length)

-- Generate the root indices from the length of the listed row, not the binary object count.
private def Valid (i : DecisionTreeInstance) (w : List Row) : Prop :=
  WellFormed i ∧ (∀ r ∈ w, Step i.2.1 w r) ∧
    ∃ r ∈ w, r.1.length = i.1 ∧ r.1 = List.range r.1.length ∧ r.2.length ≤ i.2.2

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
  rw [hp, hl, List.toFinset_range] at ht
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
  simp [row, hc]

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
    have hz := iz h.2.1 ((Finset.filter_subset _ S).trans hs)
    have ho := io h.2.2 ((Finset.filter_subset _ S).trans hs)
    rw [table, PolyRaw.encode_cons, PolyRaw.encode_append, List.length_append, List.length_append,
      ← part_card S (i.2.1.getD t []), mul_add, add_mul]
    unfold part
    unfold test at hz ho
    omega

private theorem short {i : DecisionTreeInstance} (hw : WellFormed i) {tr : Tree}
    (h : Identifies i (Finset.range i.1) tr) :
    (bitEncode (table i (Finset.range i.1) tr)).length ≤ 24 * ((bitEncode i).length + 2) ^ 3 := by
  have hn : i.1 ≤ (bitEncode i).length + 1 := by
    cases tr with
    | leaf x =>
      rw [Identifies] at h
      have hc := congrArg Finset.card h
      simp only [Finset.card_range, Finset.card_singleton] at hc
      omega
    | node t z o =>
      rw [Identifies] at h
      let T := i.2.1[t]'h.1
      have ht : T ∈ i.2.1 := List.getElem_mem h.1
      calc
        i.1 = T.length := (hw.1.1 T ht).symm
        _ ≤ (bitEncode T).length := PolyRaw.length_le_encode_list _
        _ ≤ (bitEncode i.2.1).length := PolyRaw.length_encode_mem_le ht
        _ ≤ (bitEncode i.2).length := PolyRaw.length_encode_fst_le _
        _ ≤ (bitEncode i).length := PolyRaw.length_encode_snd_le _
        _ ≤ _ := Nat.le_succ _
  have hb := table_size h (Finset.Subset.refl _)
  rw [Finset.card_range] at hb
  calc
    _ ≤ 2 * i.1 * (12 * (i.1 + 1) ^ 2) := (Nat.le_add_right _ _).trans hb
    _ ≤ 2 * ((bitEncode i).length + 2) * (12 * ((bitEncode i).length + 2) ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2))
    _ = _ := by ring

/-! ### Polynomial time on decoded tables -/

private instance instDecidableValid (i : DecisionTreeInstance) (w : List Row) :
    Decidable (Valid i w) := by
  unfold Valid Step WellFormed DecisionTree.WellFormed
  infer_instance

private def check (z : DecisionTreeInstance × List Row) : Bool := decide (Valid z.1 z.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  classical
  unfold check
  simp only [Valid, WellFormed, DecisionTree.WellFormed, Step, part, List.filter_toFinset,
    Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset, List.count_eq_length_filter,
    beq_eq_decide, Bool.decide_and, Bool.decide_or, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **DECISION TREE (tests with at most three positives) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem decisionTreeThreePositives_mem_NP :
    decisionTreeThreePositivesDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_list polyCanonical_nat
  have dn := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DecisionTree.DecisionTreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod hn hn)) (polyDecodable_list (polyDecodable_prod dn dn))
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 24 * (Polynomial.X + Polynomial.C 2) ^ 3) ?_
  · cases h : bitDecode (α := DecisionTreeInstance) x <;> simp [decisionTreeThreePositivesDec, h]
  · rintro i ⟨hw, tr, h, hc⟩
    exact ⟨_, decide_eq_true (complete hw h hc), by simpa using short hw h⟩

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
