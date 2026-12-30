/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeAlignmentUnitMetricDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Tactic.Ring

/-!
# TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP

A certificate gives the label of the root and, for every other vertex, an alignment of its label
with the label of its parent. An alignment is a list of columns `(x, y)`, where each of `x` and `y`
is a letter or a gap, that is, a word of length at most one. The words `x` spell the label of the
vertex, and the words `y` the label of its parent.

* `check`: the verifier on decoded input. It asks that the instance is well formed, that the labels
  read off the certificate are words over the alphabet and agree with the given leaf labels, that
  the second row of each alignment is the label of the parent, and that at most `K` columns in total
  have two different entries.
* `sound`, `check_certificate`: an instance that passes the check with some certificate is well
  formed and feasible; conversely, a labelling of cost at most `K` of a well-formed instance gives a
  certificate that passes it.
* `exists_short_labelling`: a feasible well-formed instance with `n` vertices whose leaf labels have
  length at most `m` has a labelling of cost at most `K` with labels of length at most `m * n`.
* `exists_short_certificate`: a feasible well-formed instance encoded by `x` passes the check with a
  certificate of at most `100 * (|x| + 1) ^ 4` bits.
* `polyCheck`, `isPolyTime_verify`: the verifier runs in polynomial time.
* `treeAlignmentUnitMetric_mem_NP`: TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric

open Cslib.Algorithms.Lean
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BitstringEncoding ComplexityTheory Computability

private abbrev Word := List ℕ

/-- A column of an alignment of two words: each entry is a letter or, for a gap, the empty word. -/
private abbrev Column := Word × Word

/-- The label of the root, and an alignment for each vertex `v + 1`. -/
private abbrev Certificate := Word × List (List Column)

/-- The input of the verifier: an instance and a certificate. -/
private abbrev Input := TreeAlignmentUnitMetricInstance × Certificate

/-- The labels of the vertices `0, 1, …` read off a certificate. -/
private def labels (c : Certificate) : List Word := c.1 :: c.2.map fun e => e.flatMap Prod.fst

/-- The columns with two different entries. -/
private def mismatches (e : List Column) : List Column := e.filter fun b => !decide (b.1 = b.2)

/-- Well-formedness of an instance, except that the leaf labels are over the alphabet. The third
condition says that the number of children of `v` and twice the number of labels given for `v` add
up to two: either `v` has two children and no label, or it has no child and one label. -/
private def formed (i : TreeAlignmentUnitMetricInstance) : Bool :=
  decide (1 < i.1) &&
    (List.range i.2.1.length).all (fun v => decide (i.2.1.getD v 0 < v + 1)) &&
    (List.range (numVertices i)).all (fun v =>
      decide ((i.2.1 ++ (i.2.2.1.map Prod.fst ++ i.2.2.1.map Prod.fst)).count v = 2)) &&
    i.2.2.1.all fun q => decide (q.1 < numVertices i)

/-- The verifier on a decoded instance and a decoded certificate. -/
private def check (i : TreeAlignmentUnitMetricInstance) (c : Certificate) : Bool :=
  formed i &&
    (labels c).all (fun w => w.all fun a => decide (a < i.1)) &&
    i.2.2.1.all (fun q => decide ((labels c).getD q.1 [] = q.2)) &&
    c.2.all (fun e => e.all fun b => decide (b.1.length < 2) && decide (b.2.length < 2)) &&
    (List.range i.2.1.length).all (fun v =>
      decide ((c.2.getD v []).flatMap Prod.snd = (labels c).getD (i.2.1.getD v 0) [])) &&
    decide (((List.range i.2.1.length).flatMap fun v => mismatches (c.2.getD v [])).length <
      i.2.2.2 + 1)

/-! ### Alignments -/

private theorem editDist_le_mismatches {e : List Column}
    (h : ∀ b ∈ e, b.1.length ≤ 1 ∧ b.2.length ≤ 1) :
    editDist (e.flatMap Prod.fst) (e.flatMap Prod.snd) ≤ (mismatches e).length := by
  induction e with
  | nil => exact (editDistance_self _).le
  | cons b e ih =>
    obtain ⟨hb, he⟩ := List.forall_mem_cons.mp h
    obtain ⟨x, y⟩ := b
    have hx : editDist x y ≤ if x = y then 0 else 1 := by
      split
      · subst_vars
        exact (editDistance_self _).le
      · match x, y, hb with
        | [], y, hb => exact (editDistance_nil_left y).trans_le hb.2
        | a :: x, [], hb => exact (editDistance_nil_right _).trans_le hb.1
        | [a], [c], _ =>
          exact editDistance_minimal [a] [c] [.substitute a c]
            (by simp [EditScript.Transforms, EditScript.apply?])
        | _ :: _ :: _, _ :: _, hb => simp at hb
        | _ :: _, _ :: _ :: _, hb => simp at hb
    refine (editDistance_append_le x _ y _).trans ((Nat.add_le_add hx (ih he)).trans ?_)
    by_cases hxy : x = y <;> simp [mismatches, hxy, Nat.add_comm]

/-- The column written by an edit step. -/
private def column : EditStep ℕ → Column
  | .keep a => ([a], [a])
  | .delete a => ([a], [])
  | .insert a => ([], [a])
  | .substitute a b => ([a], [b])

/-- The alignment of two words given by an edit script of least cost. -/
private def align (x y : Word) : List Column := (editDistance x y).ret.script.map column

private theorem rows_align (x y : Word) :
    (align x y).flatMap Prod.fst = x ∧ (align x y).flatMap Prod.snd = y := by
  have h := editDistance_script_applies x y
  unfold align
  generalize (editDistance x y).ret.script = s at h ⊢
  induction s generalizing x y with
  | nil => cases x <;> simp_all [EditScript.Transforms, EditScript.apply?]
  | cons op s ih =>
    cases op <;> cases x <;> simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq,
      ite_eq_iff, Option.map_eq_some_iff, reduceCtorEq, and_false, or_false] at h
    all_goals first
      | obtain ⟨rfl, z, hz, rfl⟩ := h
      | obtain ⟨rfl, hz⟩ := h
      | obtain ⟨z, hz, rfl⟩ := h
    all_goals simp [column, ih _ _ hz]

private theorem length_column_align (x y : Word) :
    ∀ b ∈ align x y, b.1.length ≤ 1 ∧ b.2.length ≤ 1 := by
  refine List.forall_mem_map.mpr ?_
  rintro (_ | _ | _ | _) _ <;> simp [column]

private theorem length_align_le (x y : Word) : (align x y).length ≤ x.length + y.length := by
  simpa only [align, List.length_map, editDistance_reconstructionSteps] using
    editDistance_reconstructionSteps_le x y

private theorem length_mismatches_align_le (x y : Word) :
    (mismatches (align x y)).length ≤ editDist x y := by
  refine le_trans ?_ (editDistance_script_cost x y).le
  unfold align
  induction (editDistance x y).ret.script with
  | nil => rfl
  | cons op s ih =>
    refine (Nat.le_trans ?_ (Nat.add_le_add_left ih op.cost) : _ ≤ op.cost + EditScript.cost s)
    cases op <;> simp only [mismatches, column, EditStep.cost, List.map_cons, List.filter_cons]
    all_goals split <;> simp_all [Nat.add_comm]

/-! ### Correctness of the check -/

private theorem formed_iff (i : TreeAlignmentUnitMetricInstance) :
    WellFormed i ↔ formed i ∧ ∀ q ∈ i.2.2.1, ∀ a ∈ q.2, a < i.1 := by
  have hc (v : ℕ) : (i.2.1 ++ (i.2.2.1.map Prod.fst ++ i.2.2.1.map Prod.fst)).count v =
      children i v + 2 * (i.2.2.1.map Prod.fst).count v := by
    rw [List.count_append, List.count_append, two_mul, children]
  simp only [WellFormed, formed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.nodup_iff_count_le_one,
    ← List.count_pos_iff (l := i.2.2.1.map Prod.fst), hc]
  constructor
  · rintro ⟨hσ, hp, h₀, h₁, h₂, hq⟩
    refine ⟨⟨⟨⟨hσ, fun v hv => ?_⟩, fun v hv => ?_⟩, fun q h => (hq q h).1⟩, fun q h => (hq q h).2⟩
    · exact List.getD_eq_getElem _ _ hv ▸ Nat.lt_succ_of_le (hp ⟨v, hv⟩)
    · have := h₀ v hv
      have := h₁ v
      have := h₂ v hv
      omega
  · rintro ⟨⟨⟨⟨hσ, hp⟩, h₀⟩, hq⟩, ha⟩
    refine ⟨hσ, fun v => ?_, fun v hv => ?_, fun v => ?_, fun v hv => ?_,
      fun q h => ⟨hq q h, ha q h⟩⟩
    · have := hp v v.isLt
      rw [List.getD_eq_getElem _ _ v.isLt] at this
      exact Nat.le_of_lt_succ this
    · have := h₀ v hv
      omega
    · by_cases hv : v ∈ i.2.2.1.map Prod.fst
      · obtain ⟨q, h, rfl⟩ := List.mem_map.mp hv
        have := h₀ q.1 (hq q h)
        omega
      · simp [List.count_eq_zero_of_not_mem hv]
    · have := h₀ v hv
      omega

private theorem forall_mem_getD {α : Type} {P : α → Prop} {l : List (List α)}
    (h : ∀ w ∈ l, ∀ a ∈ w, P a) (v : ℕ) : ∀ a ∈ l.getD v [], P a := by
  rcases lt_or_ge v l.length with hv | hv
  · rw [List.getD_eq_getElem _ _ hv]
    exact h _ (List.getElem_mem hv)
  · rw [List.getD_eq_default _ _ hv]
    simp

private theorem sound {i : TreeAlignmentUnitMetricInstance} {c : Certificate} (h : check i c) :
    WellFormed i ∧ TreeAlignmentUnitMetricFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff] at h
  obtain ⟨⟨⟨⟨⟨hf, ha⟩, hl⟩, hb⟩, he⟩, hK⟩ := h
  have hlab := forall_mem_getD ha
  refine ⟨(formed_iff i).mpr ⟨hf, fun q hq => hl q hq ▸ hlab q.1⟩,
    fun v => (labels c).getD v [], fun v _ => hlab v, hl, le_trans ?_ hK⟩
  rw [List.length_flatMap]
  refine List.sum_le_sum fun v hv => ?_
  have hs : (labels c).getD (v + 1) [] = (c.2.getD v []).flatMap Prod.fst :=
    List.getD_map c.2 [] fun e : List Column => e.flatMap Prod.fst
  dsimp only
  rw [hs, ← he v (List.mem_range.mp hv)]
  exact editDist_le_mismatches (forall_mem_getD hb v)

private theorem parent_lt {i : TreeAlignmentUnitMetricInstance} (hw : WellFormed i) {v : ℕ}
    (hv : v < i.2.1.length) : i.2.1.getD v 0 < numVertices i :=
  List.getD_eq_getElem _ _ hv ▸ (hw.2.1 ⟨v, hv⟩).trans_lt (hv.trans (Nat.lt_succ_self _))

/-- The certificate given by a labelling of the vertices. -/
private def certificate (i : TreeAlignmentUnitMetricInstance) (lab : ℕ → Word) : Certificate :=
  (lab 0, (List.range i.2.1.length).map fun v => align (lab (v + 1)) (lab (i.2.1.getD v 0)))

private theorem check_certificate {i : TreeAlignmentUnitMetricInstance} (hw : WellFormed i)
    {lab : ℕ → Word} (ha : ∀ v < numVertices i, ∀ a ∈ lab v, a < i.1)
    (hl : ∀ q ∈ i.2.2.1, lab q.1 = q.2) (hc : cost i lab ≤ i.2.2.2) :
    check i (certificate i lab) := by
  have getD_range {α : Type} {f : ℕ → List α} {n v : ℕ} (hv : v < n) :
      ((List.range n).map f).getD v [] = f v := by
    rw [List.getD_eq_getElem _ _ (by simpa using hv)]
    simp
  have hlab : labels (certificate i lab) = (List.range (numVertices i)).map lab := by
    simp [labels, certificate, numVertices, List.range_succ_eq_map, rows_align]
  have hal : (certificate i lab).2 = (List.range i.2.1.length).map fun v =>
      align (lab (v + 1)) (lab (i.2.1.getD v 0)) := rfl
  have hq := (formed_iff i).mp hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, hlab, hal, List.forall_mem_map]
  refine ⟨⟨⟨⟨⟨hq.1, fun v hv => ha v (Nat.lt_succ_of_le hv)⟩, fun q h => ?_⟩,
    fun v _ => length_column_align _ _⟩, fun v hv => ?_⟩, ?_⟩
  · rw [getD_range (hw.2.2.2.2.2 q h).1, hl q h]
  · rw [getD_range hv, getD_range (parent_lt hw hv)]
    exact (rows_align _ _).2
  · refine le_trans ?_ hc
    rw [List.length_flatMap]
    refine List.sum_le_sum fun v hv => ?_
    rw [getD_range (List.mem_range.mp hv)]
    exact length_mismatches_align_le _ _

/-! ### Short labels -/

private theorem exists_short_labelling {i : TreeAlignmentUnitMetricInstance} (hw : WellFormed i)
    (hf : TreeAlignmentUnitMetricFeasible i) {m : ℕ} (hm : ∀ q ∈ i.2.2.1, q.2.length ≤ m) :
    ∃ lab : ℕ → Word, (∀ v < numVertices i, ∀ a ∈ lab v, a < i.1) ∧
      (∀ q ∈ i.2.2.1, lab q.1 = q.2) ∧ cost i lab ≤ i.2.2.2 ∧
      ∀ v < numVertices i, (lab v).length ≤ m * numVertices i := by
  obtain ⟨-, hp, -, -, hL, hq⟩ := hw
  obtain ⟨lab, ha, hl, hc⟩ := hf
  have leaf (v : ℕ) (hv : v < numVertices i) (h : children i v = 0) : (lab v).length ≤ m := by
    obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp ((hL v hv).mpr h)
    exact hl q hqm ▸ hm q hqm
  by_cases h : i.2.1.length * m ≤ i.2.2.2
  · -- Empty labels at the vertices with children are cheap enough.
    let blank := fun v => if children i v = 0 then lab v else []
    have short (v : ℕ) (hv : v < numVertices i) : (blank v).length ≤ m := by
      unfold blank
      split
      exacts [leaf v hv ‹_›, Nat.zero_le _]
    refine ⟨blank, fun v hv => ?_, fun q h => ?_, le_trans ?_ h, fun v hv =>
      (short v hv).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
    · unfold blank
      split
      exacts [ha v hv, by simp]
    · exact (ite_eq_left ((hL q.1 (hq q h).1).mp (List.mem_map_of_mem h))).trans (hl q h)
    · refine (List.sum_le_length_nsmul _ m ?_).trans (by simp)
      simp only [List.forall_mem_map, List.mem_range]
      intro v hv
      have h₀ : blank (i.2.1.getD v 0) = [] := ite_eq_right (by
        rw [List.getD_eq_getElem _ _ hv]
        exact (List.count_pos_iff.mpr (List.getElem_mem hv)).ne')
      rw [h₀]
      exact (editDistance_nil_right _).trans_le (short _ (Nat.succ_lt_succ hv))
  · -- A label is longer than that of some leaf below its vertex by at most the total cost.
    let d := fun u => editDist (lab (u + 1)) (lab (i.2.1.getD u 0))
    have mono {u v : ℕ} (h : u ≤ v) : ∑ j ∈ Finset.range u, d j ≤ ∑ j ∈ Finset.range v, d j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have bound (v : ℕ) (hv : v < numVertices i) :
        (lab v).length + ∑ j ∈ Finset.range v, d j ≤ m + cost i lab := by
      induction hk : i.2.1.length - v using Nat.strong_induction_on generalizing v with
      | _ k ih =>
        by_cases h₀ : children i v = 0
        · exact Nat.add_le_add (leaf v hv h₀) (mono (Nat.le_of_lt_succ hv))
        · obtain ⟨u, hu, he⟩ := List.mem_iff_getElem.mp
            (List.count_pos_iff.mp (Nat.pos_of_ne_zero h₀))
          have hvu : v ≤ u := he.symm.trans_le (hp ⟨u, hu⟩)
          have h₁ := ih _ (by omega) (u + 1) (Nat.succ_lt_succ hu) rfl
          have h₂ : (lab v).length ≤ (lab (u + 1)).length + d u := by
            simp only [d, List.getD_eq_getElem _ _ hu, he]
            exact length_le_length_add_editDistance _ _
          have h₃ := mono hvu
          rw [Finset.sum_range_succ] at h₁
          omega
    refine ⟨lab, ha, hl, hc, fun v hv => ?_⟩
    have := bound v hv
    rw [numVertices, Nat.mul_succ, mul_comm m]
    omega

/-! ### Polynomial time -/

open PolyRaw (fst snd const boolOp length succ rangeLength listMap listFlatMap)

section Tools

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyEqNat {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem polyLtNat {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem polyFilter {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).filter (f a) := by
  refine (listFlatMap (f := fun a d => if f a d then [d] else []) hh
    (hf.ite (PolyRaw.singleton snd) PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => cases hd : f a d <;> simp [hd, ih]

private theorem polyAll {h : α → List δ} {f : α → δ → Bool} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => (h a).all (f a) := by
  refine (polyEqNat ((polyFilter hh hf).comp length) (hh.comp length)).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_filter_eq_length_iff]

private theorem polyCount {l : α → List ℕ} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) :
    PolyRaw fun a => (l a).count (n a) := by
  refine ((polyFilter (f := fun a d => decide (d = n a)) hl
    (polyEqNat snd (fst.comp hn))).comp length).congr fun a => ?_
  rw [List.count_eq_length_filter]
  rfl

private theorem polyWordEq {f g : α → Word} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := by
  refine (boolOp and (polyEqNat (hf.comp length) (hg.comp length))
    (polyAll (f := fun _ p => decide (p.1 = p.2)) ((hf.pair hg).comp PolyRaw.zip)
      (snd.comp PolyRaw.natEq))).congr fun a => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    ← List.forall₂_eq_eq_eq, List.forall₂_iff_zip]
  simp

private theorem polyGetD {d : δ} (hd : bitEncode d = []) {l : α → List δ} {n : α → ℕ}
    (hl : PolyRaw l) (hn : PolyRaw n) : PolyRaw fun a => (l a).getD (n a) d := by
  refine (hl.pair hn).comp (g := fun p : List δ × ℕ => p.1.getD p.2 d)
    ⟨fun x => frameAt (afterFrame x) (firstFrame x), polyFrameAt polyAfterFrame polyFirstFrame,
      fun p => ?_⟩
  have hb : undelimitBlocks (bitEncode p.1) = some (p.1.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_nat,
    frameAt, hb, decode_encodeNat]
  rw [← hd, List.getD_map]

end Tools

private theorem polyFormed : PolyRaw formed := by
  have p : PolyRaw fun i : TreeAlignmentUnitMetricInstance => i.2.1 := snd.comp fst
  have l : PolyRaw fun i : TreeAlignmentUnitMetricInstance => i.2.2.1 := (snd.comp snd).comp fst
  have named := listMap (f := fun _ => Prod.fst) l (snd.comp fst)
  have parents := polyAll (f := fun (i : TreeAlignmentUnitMetricInstance) v =>
    decide (i.2.1.getD v 0 < v + 1)) (p.comp rangeLength)
    (polyLtNat (polyGetD rfl (fst.comp p) snd) (snd.comp succ))
  have counts := polyAll (f := fun (i : TreeAlignmentUnitMetricInstance) v =>
    decide ((i.2.1 ++ (i.2.2.1.map Prod.fst ++ i.2.2.1.map Prod.fst)).count v = 2))
    (((const 0).cons p).comp rangeLength)
    (polyEqNat (polyCount (fst.comp (p.append (named.append named))) snd) (const 2))
  have vertices := polyAll (f := fun (i : TreeAlignmentUnitMetricInstance) (q : ℕ × Word) =>
    decide (q.1 < numVertices i)) l
    (polyLtNat (snd.comp fst) (((fst.comp p).comp length).comp succ))
  exact boolOp and (boolOp and (boolOp and (polyLtNat (const 1) fst) parents) counts) vertices

private theorem polyCheck : PolyRaw fun q : Input => check q.1 q.2 := by
  have σ : PolyRaw fun q : Input => q.1.1 := fst.comp fst
  have p : PolyRaw fun q : Input => q.1.2.1 := (fst.comp snd).comp fst
  have l : PolyRaw fun q : Input => q.1.2.2.1 := ((fst.comp snd).comp snd).comp fst
  have K : PolyRaw fun q : Input => q.1.2.2.2 := ((fst.comp snd).comp snd).comp snd
  have es : PolyRaw fun q : Input => q.2.2 := snd.comp snd
  have e : PolyRaw fun r : Input × ℕ => r.1.2.2.getD r.2 [] := polyGetD rfl (fst.comp es) snd
  have lab : PolyRaw fun q : Input => labels q.2 := (snd.comp fst).cons
    (listMap (f := fun _ (e : List Column) => e.flatMap Prod.fst) es
      (listFlatMap (f := fun _ => Prod.fst) snd (snd.comp fst)))
  have letters := polyAll (f := fun (q : Input) (w : Word) => w.all fun a => decide (a < q.1.1))
    lab (polyAll (f := fun (r : Input × Word) a => decide (a < r.1.1.1)) snd
      (polyLtNat snd ((fst.comp fst).comp σ)))
  have leaves := polyAll (f := fun (q : Input) (r : ℕ × Word) =>
    decide ((labels q.2).getD r.1 [] = r.2)) l
    (polyWordEq (polyGetD rfl (fst.comp lab) (snd.comp fst)) (snd.comp snd))
  have columns := polyAll (f := fun (_ : Input) (e : List Column) =>
    e.all fun b => decide (b.1.length < 2) && decide (b.2.length < 2)) es
    (polyAll (f := fun _ (b : Column) => decide (b.1.length < 2) && decide (b.2.length < 2)) snd
      (boolOp and (polyLtNat ((snd.comp fst).comp length) (const 2))
        (polyLtNat ((snd.comp snd).comp length) (const 2))))
  have parents := polyAll (f := fun (q : Input) v =>
    decide ((q.2.2.getD v []).flatMap Prod.snd = (labels q.2).getD (q.1.2.1.getD v 0) []))
    (p.comp rangeLength) (polyWordEq (listFlatMap (f := fun _ => Prod.snd) e (snd.comp snd))
      (polyGetD rfl (fst.comp lab) (polyGetD rfl (fst.comp p) snd)))
  have differ : PolyRaw fun r : (Input × ℕ) × Column => !decide (r.2.1 = r.2.2) :=
    have h := polyWordEq (snd.comp fst) (snd.comp snd)
    boolOp (fun b _ => !b) h h
  have total := listFlatMap (f := fun (q : Input) v => mismatches (q.2.2.getD v []))
    (p.comp rangeLength) (polyFilter (f := fun _ (b : Column) => !decide (b.1 = b.2)) e differ)
  exact boolOp and (boolOp and (boolOp and (boolOp and (boolOp and (fst.comp polyFormed)
    letters) leaves) columns) parents) (polyLtNat (total.comp length) (K.comp succ))

/-- The verifier on raw bit strings, which rejects a pair unless both strings decode. -/
private def verify (z : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit z.1 ++ z.2)).elim false fun q => check q.1 q.2

private theorem isPolyTime_verify : IsPolyTime verify := by
  have wordC := polyCanonical_list polyCanonical_nat
  have wordD := polyDecodable_list polyDecodable_nat
  have inputC : PolyCanonical Input := polyCanonical_prod
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod wordC (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat wordC)) polyCanonical_nat)))
    (polyCanonical_prod wordC (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod wordC wordC))))
  have inputD : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod wordD (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat wordD)) polyDecodable_nat)))
    (polyDecodable_prod wordD (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod wordD wordD))))
  have pack : PolyRaw fun z : List Bool × List Bool => delimit z.1 ++ z.2 :=
    (fst.comp (PolyRaw.of_bits polyDelimit)).append snd
  exact pack.isPolyTime.comp (PolyRaw.decodeElim inputC inputD polyCheck false)

private theorem verify_iff {x w : List Bool} : verify (x, w) = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c = true := by
  unfold verify
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases h₁ : bitDecode (α := TreeAlignmentUnitMetricInstance) x <;>
    cases h₂ : bitDecode (α := Certificate) w <;> simp [h₁, h₂]

/-! ### Certificate size -/

private theorem length_certificate_le {i : TreeAlignmentUnitMetricInstance} (hw : WellFormed i)
    {lab : ℕ → Word} (ha : ∀ v < numVertices i, ∀ a ∈ lab v, a < i.1) {n : ℕ} (hσ : i.1.size ≤ n)
    (hn : numVertices i ≤ n) (hl : ∀ v < numVertices i, (lab v).length ≤ n * n) :
    (bitEncode (certificate i lab)).length ≤ 100 * n ^ 4 := by
  have word (w : Word) (h : ∀ a ∈ w, a < i.1) : (bitEncode w).length ≤ w.length * (2 * n + 1) :=
    list_nat_encode_length_le w n fun a h' => (Nat.size_le_size (h a h').le).trans hσ
  have row (x y : Word) (hx : ∀ a ∈ x, a < i.1) (hy : ∀ a ∈ y, a < i.1) :
      (bitEncode (align x y)).length ≤ (x.length + y.length) * (2 * (6 * n + 4) + 1) := by
    obtain ⟨ex, ey⟩ := rows_align x y
    refine (MinimumEquivalentDigraph.length_encode_list_le _ _ fun b h => ?_).trans
      (Nat.mul_le_mul_right _ (length_align_le x y))
    have h₁ := word b.1 fun a h' => hx a (ex ▸ List.mem_flatMap.mpr ⟨b, h, h'⟩)
    have h₂ := word b.2 fun a h' => hy a (ey ▸ List.mem_flatMap.mpr ⟨b, h, h'⟩)
    obtain ⟨h₃, h₄⟩ := length_column_align x y b h
    have h₃ := Nat.mul_le_mul_right (2 * n + 1) h₃
    have h₄ := Nat.mul_le_mul_right (2 * n + 1) h₄
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have root := (word (lab 0) (ha 0 (Nat.succ_pos _))).trans
    (Nat.mul_le_mul_right _ (hl 0 (Nat.succ_pos _)))
  have rows : (bitEncode (certificate i lab).2).length ≤
      n * (2 * ((n * n + n * n) * (2 * (6 * n + 4) + 1)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ _ ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · refine List.forall_mem_map.mpr fun v hv => ?_
      have hv := List.mem_range.mp hv
      have h₁ := Nat.succ_lt_succ hv
      have h₂ := parent_lt hw hv
      exact (row _ _ (ha _ h₁) (ha _ h₂)).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add (hl _ h₁) (hl _ h₂)))
    · simpa [certificate] using (Nat.le_succ _).trans hn
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 root) 1) rows).trans ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.succ_pos _).trans_le hn)
  ring_nf
  omega

private theorem exists_short_certificate {x : List Bool} {i : TreeAlignmentUnitMetricInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TreeAlignmentUnitMetricFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 100 * (x.length + 1) ^ 4 ∧ check i c := by
  obtain ⟨σ, p, l, K⟩ := i
  obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts hx
  obtain ⟨t, r, rfl, ht, hr⟩ := decoded_pair_parts hr
  obtain ⟨s, r, rfl, hs, -⟩ := decoded_pair_parts hr
  generalize hn : (delimit u ++ (delimit t ++ (delimit s ++ r))).length + 1 = n
  simp only [List.length_append, length_delimit] at hn
  have hσ : σ.size ≤ n := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le u
    rw [show decodeNat u = σ from Option.some.inj hu] at h
    omega
  have hp : p.length + 1 ≤ n := by
    have := decoded_list_length_le ht
    omega
  have hm : ∀ q ∈ l, q.2.length ≤ n := by
    intro q hq
    have h := sum_le_of_decode (fun q : ℕ × Word => q.2.length)
      (fun _ _ h => decoded_snd_list_length_le h) hs
    exact (List.le_sum_of_mem (List.mem_map_of_mem hq)).trans (h.trans (by omega))
  obtain ⟨lab, ha, hl, hc, hlen⟩ := exists_short_labelling hw hf hm
  exact ⟨certificate _ lab, length_certificate_le hw ha hσ hp fun v hv =>
    (hlen v hv).trans (Nat.mul_le_mul_left n hp), check_certificate hw ha hl hc⟩

/-- **TREE ALIGNMENT (given phylogeny, unit metric) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem treeAlignmentUnitMetric_mem_NP :
    treeAlignmentUnitMetricDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, verify, isPolyTime_verify, fun x => ?_⟩
  simp only [verify_iff]
  cases hx : bitDecode (α := TreeAlignmentUnitMetricInstance) x with
  | none => simp [treeAlignmentUnitMetricDec, hx]
  | some i =>
    simp only [treeAlignmentUnitMetricDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc⟩ := exists_short_certificate hx hw hf
      exact ⟨bitEncode c, by simpa using hl, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, -, j, c, hj, -, hc⟩
      cases hj
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric
