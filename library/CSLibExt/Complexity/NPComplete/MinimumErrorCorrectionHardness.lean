/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# SAT reduces to MINIMUM ERROR CORRECTION

`reduceCol` gives a loop-free graph even for an undecodable SAT input (then it gives `K₄`).
To read the edges by index we use `GraphColoring.Transducer.convF`, which replaces each edge
by a gadget preserving 3-colorability and writes the new edge list in binary frames.

Each vertex of this new graph has three rows, one per color. The available colors are those
on the same side as a distinguished row.
A triangle on the three rows forces at least one available color; for each edge and color,
a triangle with the distinguished row prevents that color being available at both ends.

Each triangle contributes three columns. A column asks for opposite bits at two rows and
has holes everywhere else. Its least cost is one if the rows are on the same side and zero
otherwise. Thus a budget of one per triangle forces every triangle to be split. This argument
is for the unrestricted matrix problem, not the gapless variant.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory

private abbrev Label := ℕ × ℕ
private abbrev Pair := Label × Label
private abbrev Triple := Label × Label × Label

private def triangle (t : Triple) : List Pair :=
  [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

private def entry (r : Label) (p : Pair) : ℕ :=
  if r = p.1 then 0 else if r = p.2 then 1 else 2

private def matrix (rs : List Label) (ts : List Triple) : MinimumErrorCorrectionInstance :=
  let ps := ts.flatMap triangle
  (ps.length, rs.map (fun r => ps.map (entry r)), ts.length)

private theorem wellFormed_matrix (rs : List Label) (ts : List Triple) :
    WellFormed (matrix rs ts) := by
  intro row hr
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨List.length_map _, fun x hx => ?_⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  unfold entry
  split_ifs <;> decide

private def uncut (s : Label → Bool) (p : Pair) : ℕ := if s p.1 = s p.2 then 1 else 0

private def splitTriple (s : Label → Bool) (t : Triple) : Prop :=
  ¬(s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2)

private theorem budget_iff (s : Label → Bool) (ts : List Triple) :
    ((ts.flatMap triangle).map (uncut s)).sum ≤ ts.length ↔ ∀ t ∈ ts, splitTriple s t := by
  suffices ts.length ≤ ((ts.flatMap triangle).map (uncut s)).sum ∧
      (((ts.flatMap triangle).map (uncut s)).sum ≤ ts.length ↔ ∀ t ∈ ts, splitTriple s t) from
    this.2
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.forall_mem_cons, ← ih.2, List.flatMap_cons, List.map_append, List.sum_append,
      List.length_cons]
    have cost : ((triangle t).map (uncut s)).sum =
        if s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2 then 3 else 1 := by
      simp only [triangle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uncut]
      cases s t.1 <;> cases s t.2.1 <;> cases s t.2.2 <;> decide
    rw [cost, splitTriple]
    have lower := ih.1
    by_cases h : s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2 <;> simp [h] <;> omega

private def errorAt (r : Label) (p : Pair) (b : Bool) : ℕ :=
  if entry r p ≠ 2 ∧ decide (entry r p = 1) ≠ b then 1 else 0

-- Only the two endpoints contribute, even when the two haplotypes have the same bit.
private theorem column_cost {rs : List Label} (hn : rs.Nodup) {p : Pair}
    (hp : p.1 ∈ rs ∧ p.2 ∈ rs ∧ p.1 ≠ p.2) (b : Label → Bool) :
    (rs.map (fun r => errorAt r p (b r))).sum =
      (if b p.1 then 1 else 0) + (if b p.2 then 0 else 1) := by
  have he (r : Label) : errorAt r p (b r) =
      (if r = p.1 then (if b r then 1 else 0) else 0) +
      (if r = p.2 then (if b r then 0 else 1) else 0) := by
    by_cases h : r = p.1
    · subst r; cases b p.1 <;> simp [errorAt, entry, hp.2.2]
    · by_cases h' : r = p.2 <;> cases b r <;> simp [errorAt, entry, h, h', hp.2.2.symm]
  simp_rw [he]
  rw [← List.sum_toFinset _ hn, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (List.mem_toFinset.mpr hp.1),
    ite_eq_left (List.mem_toFinset.mpr hp.2.1)]

private def total (rs : List Label) (ps : List Pair) (s : Label → Bool)
    (a b : Fin ps.length → Bool) : ℕ :=
  ∑ i : Fin rs.length, mismatches (ps.map (entry (rs.get i))) (if s (rs.get i) then b else a)

private theorem total_by_column {rs : List Label} (hn : rs.Nodup) {ps : List Pair}
    (hp : ∀ p ∈ ps, p.1 ∈ rs ∧ p.2 ∈ rs ∧ p.1 ≠ p.2) (s : Label → Bool)
    (a b : Fin ps.length → Bool) :
    total rs ps s a b = ∑ j : Fin ps.length,
      ((if (if s (ps.get j).1 then b j else a j) then 1 else 0) +
       (if (if s (ps.get j).2 then b j else a j) then 0 else 1)) := by
  have hr (r : Label) : mismatches (ps.map (entry r)) (if s r then b else a) =
      ∑ j : Fin ps.length, errorAt r (ps.get j) (if s r then b j else a j) := by
    rw [mismatches, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    cases s r <;> simp [errorAt]
  unfold total
  simp_rw [hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← column_cost hn (hp _ (List.get_mem ps j)) (fun r => if s r then b j else a j)]
  exact Fin.sum_univ_fun_getElem rs (fun r => errorAt r (ps.get j) (if s r then b j else a j))

private theorem feasible_iff {rs : List Label} (hn : rs.Nodup) {ts : List Triple}
    (hp : ∀ p ∈ ts.flatMap triangle, p.1 ∈ rs ∧ p.2 ∈ rs ∧ p.1 ≠ p.2) :
    MinimumErrorCorrectionFeasible (matrix rs ts) ↔ ∃ s, ∀ t ∈ ts, splitTriple s t := by
  let ps := ts.flatMap triangle
  let row := fun r => ps.map (entry r)
  let idx : Fin (rs.map row).length ≃ Fin rs.length := finCongr (List.length_map _)
  have he (a b : Fin ps.length → Bool) (s : Label → Bool) :
      (∑ j : Fin (rs.map row).length,
        mismatches ((rs.map row).get j) (if s (rs.get (idx j)) then b else a)) =
        total rs ps s a b := by
    refine Fintype.sum_equiv idx _ _ fun j => ?_
    rw [List.get_eq_getElem, List.getElem_map]
    rfl
  change (∃ a b : Fin ps.length → Bool, ∃ side : Fin (rs.map row).length → Bool,
    (∑ i, mismatches ((rs.map row).get i) (if side i then b else a)) ≤ ts.length) ↔ _
  constructor
  · rintro ⟨a, b, side, h⟩
    let s := Function.extend rs.get (side ∘ idx.symm) (fun _ => false)
    have hs : total rs ps s a b ≤ ts.length := by
      rw [← he]
      simp only [s, (List.nodup_iff_injective_get.mp hn).extend_apply,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact h
    refine ⟨s, (budget_iff s ts).mp ?_⟩
    rw [total_by_column hn hp] at hs
    rw [← Fin.sum_univ_fun_getElem]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hs
    change uncut s (ps.get j) ≤ _
    unfold uncut
    cases s (ps.get j).1 <;> cases s (ps.get j).2 <;> cases a j <;> cases b j <;> decide
  · rintro ⟨s, h⟩
    let a := fun j : Fin ps.length => s (ps.get j).1
    refine ⟨a, fun j => !a j, fun i => s (rs.get (idx i)), ?_⟩
    refine le_trans (he a (fun j => !a j) s).le ?_
    rw [total_by_column hn hp]
    have hs := (budget_iff s ts).mpr h
    rw [← Fin.sum_univ_fun_getElem] at hs
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hs
    change _ ≤ uncut s (ps.get j)
    unfold uncut a
    cases s (ps.get j).1 <;> cases s (ps.get j).2 <;> decide

/-! ### From three colors to split triangles -/

private def anchor : Label := (0, 3)

private def labels (n : ℕ) : List Label :=
  anchor :: (List.range n).flatMap fun v => [(v, 0), (v, 1), (v, 2)]

private def vertexTest (v : ℕ) : Triple := ((v, 0), (v, 1), (v, 2))

private def edgeTest (e : ℕ × ℕ) (c : ℕ) : Triple := ((e.1, c), (e.2, c), anchor)

private def tests (n : ℕ) (es : List (ℕ × ℕ)) : List Triple :=
  (List.range n).map vertexTest ++ es.flatMap fun e => [edgeTest e 0, edgeTest e 1, edgeTest e 2]

private theorem nodup_labels (n : ℕ) : (labels n).Nodup := by
  rw [labels, List.nodup_cons, List.nodup_flatMap]
  refine ⟨by simp [anchor], by simp, List.pairwise_lt_range.imp ?_⟩
  intro u v huv
  change List.Disjoint [(u, 0), (u, 1), (u, 2)] [(v, 0), (v, 1), (v, 2)]
  simp [List.disjoint_iff_ne, huv.ne]

private theorem mem_tests {n : ℕ} {es : List (ℕ × ℕ)} {t : Triple} :
    t ∈ tests n es ↔ (∃ v < n, vertexTest v = t) ∨ ∃ e ∈ es, ∃ c < 3, edgeTest e c = t := by
  simp only [tests, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  simp [Nat.lt_succ_iff, Nat.le_succ_iff, eq_comm, or_assoc]

private theorem valid_pairs {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ p ∈ (tests n es).flatMap triangle,
      p.1 ∈ labels n ∧ p.2 ∈ labels n ∧ p.1 ≠ p.2 := by
  have mem (v c : ℕ) (hv : v < n) (hc : c < 3) : (v, c) ∈ labels n := by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩)
    simp; omega
  intro p h
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp h
  simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases mem_tests.mp ht with ⟨v, hv, rfl⟩ | ⟨e, he, c, hc, rfl⟩
  · rcases hp with rfl | rfl | rfl <;>
      exact ⟨mem _ _ hv (by decide), mem _ _ hv (by decide), by simp [vertexTest]⟩
  · obtain ⟨hu, hv, hne⟩ := hb e he
    have ha : anchor ∈ labels n := List.mem_cons_self
    have ne (v : ℕ) : (v, c) ≠ anchor := fun h => hc.ne (congrArg Prod.snd h)
    rcases hp with rfl | rfl | rfl
    · exact ⟨mem _ _ hu hc, mem _ _ hv hc, fun h => hne (congrArg Prod.fst h)⟩
    · exact ⟨mem _ _ hv hc, ha, ne _⟩
    · exact ⟨ha, mem _ _ hu hc, (ne _).symm⟩

private theorem coloring_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MinimumErrorCorrectionFeasible (matrix (labels n) (tests n es)) ↔ ∃ f, ColProper f es := by
  rw [feasible_iff (nodup_labels n) (valid_pairs hb)]
  constructor
  · rintro ⟨s, hs⟩
    have available (v : ℕ) : ∃ c : Fin 3, v < n → s (v, c.val) = s anchor := by
      by_cases hv : v < n
      · have h := hs _ (mem_tests.mpr (.inl ⟨v, hv, rfl⟩))
        by_cases h₀ : s (v, 0) = s anchor
        · exact ⟨0, fun _ => h₀⟩
        by_cases h₁ : s (v, 1) = s anchor
        · exact ⟨1, fun _ => h₁⟩
        refine ⟨2, fun _ => ?_⟩
        change s (v, 2) = s anchor
        simp only [splitTriple, vertexTest] at h
        revert h₀ h₁ h
        cases s anchor <;> cases s (v, 0) <;> cases s (v, 1) <;> cases s (v, 2) <;> decide
      · exact ⟨0, fun h => (hv h).elim⟩
    choose f hf using available
    refine ⟨f, fun e he h => ?_⟩
    obtain ⟨hu, hv, _⟩ := hb e he
    have hbad := hs _ (mem_tests.mpr (.inr ⟨e, he, _, (f e.1).isLt, rfl⟩))
    apply hbad
    have h' := hf e.2 hv
    rw [← h] at h'
    exact ⟨(hf e.1 hu).trans h'.symm, h'⟩
  · rintro ⟨f, hf⟩
    let s : Label → Bool := fun r => decide (r.2 = 3 ∨ r.2 = (f r.1).val)
    refine ⟨s, fun t ht => ?_⟩
    rcases mem_tests.mp ht with ⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩
    · simp only [splitTriple, vertexTest, s]
      have h := (f v).isLt
      interval_cases (f v).val <;> simp
    · have hne : (f e.1).val ≠ (f e.2).val := fun h => hf e he (Fin.ext h)
      simp [splitTriple, edgeTest, anchor, s, hc.ne]
      grind

/-! ### Writing a polynomial number of variable-length blocks

The inner loop writes a row and the outer loop writes the matrix. `IsPolyTime.iterate` requires
bounded growth even on malformed states. We therefore allocate a polynomial number of spare bits
before the loop, spending one for each output bit. The counter runs down, so each new block is
prepended to the answer.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyLengthLe)

private abbrev Word := List Bool

private def spend (x : Word) : Word :=
  if (firstFrame x).isEmpty then x else delimit (firstFrame x).tail ++ (afterFrame x).tail

private theorem polyDrop {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have step : IsPolyTime spend := polyIte (polyFirstFrame.comp polyIsEmpty)
    Cslib.Complexity.isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have loop := step.iterate 3 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames x
    unfold spend
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega
  have run (u v : Word) (k : ℕ) (hk : u.length ≤ k) :
      afterFrame (spend^[k] (delimit u ++ v)) = v.drop u.length := by
    induction k generalizing u v with
    | zero => simp [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases u with
      | nil => simpa [spend] using ih [] v (by simp)
      | cons c u =>
        simp only [List.length_cons] at hk
        simp only [spend, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, ih u v.tail (by omega)]
        simp
  convert ((polyPack ha hb).comp loop).comp polyAfterFrame using 2 with x
  exact (run _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

private def emit (f : Word → ℕ → Word) (x : Word) : Word :=
  let s := firstFrame x
  let t := firstFrame (afterFrame x)
  let pad := firstFrame (afterFrame (afterFrame x))
  let out := afterFrame (afterFrame (afterFrame x))
  let block := f s t.tail.length
  if t.isEmpty then x else if decide (block.length ≤ pad.length) then
    delimit s ++ (delimit t.tail ++ (delimit (pad.drop block.length) ++ (block ++ out)))
  else []

private theorem polyEmit {f : Word → ℕ → Word}
    (hf : IsPolyTime fun x => f (firstFrame x) (afterFrame x).length) :
    IsPolyTime (emit f) := by
  have ht := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have block : IsPolyTime (fun x => f (firstFrame x) (firstFrame (afterFrame x)).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (ht.comp polyTail)).comp hf
  exact polyIte (ht.comp polyIsEmpty) Cslib.Complexity.isPolyTime_id
    (polyIte ((polyPair hp block).comp polyLengthLe)
      (polyPack polyFirstFrame (polyPack (ht.comp polyTail)
        (polyPack (polyDrop block hp) (polyAppend block ho)))) (polyConst []))

private theorem emit_length (f : Word → ℕ → Word) (x : Word) :
    (emit f x).length ≤ x.length + 3 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := length_frames (afterFrame (afterFrame x))
  simp only [emit, decide_eq_true_eq, List.length_tail]
  split_ifs
  · omega
  · simp only [List.length_append, length_delimit, List.length_drop, List.length_tail]
    omega
  · exact Nat.zero_le _

private theorem emit_run (f : Word → ℕ → Word) (s t pad out : Word) (k : ℕ)
    (hk : t.length ≤ k) (hpad : ((List.range t.length).flatMap (f s)).length ≤ pad.length) :
    afterFrame (afterFrame (afterFrame ((emit f)^[k]
      (delimit s ++ (delimit t ++ (delimit pad ++ out)))))) =
      (List.range t.length).flatMap (f s) ++ out := by
  induction k generalizing t pad out with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => simpa [emit] using ih [] pad out (by simp) (by simp)
    | cons b t =>
      rw [List.length_cons, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append] at hpad
      have hb : (f s t.length).length ≤ pad.length := by omega
      simp only [emit, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, decide_eq_true_eq, hb]
      rw [ih t _ _ (by simpa using hk) (by rw [List.length_drop]; omega)]
      simp [List.range_succ, List.append_assoc]

private theorem polyRange {t : Word → Word} {f : Word → ℕ → Word}
    (ht : IsPolyTime t) (hf : IsPolyTime fun x => f (firstFrame x) (afterFrame x).length) :
    IsPolyTime (fun x => (List.range (t x).length).flatMap (f x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have hid : IsPolyTime (fun x : Word => x) := Cslib.Complexity.isPolyTime_id
  let pad (x : Word) := List.replicate ((Polynomial.X * q).eval (delimit x ++ t x).length) false
  have hp : IsPolyTime pad := (polyPack hid ht).comp (polySize _)
  have init := polyPack hid (polyPack ht (polyPack hp (polyConst [])))
  have loop := (polyEmit hf).iterate 9 fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := emit_length f x
    omega
  have bound (x : Word) : ((List.range (t x).length).flatMap (f x)).length ≤ (pad x).length := by
    let m := (delimit x ++ t x).length
    have one (i : ℕ) (hi : i ∈ List.range (t x).length) : (f x i).length ≤ q.eval m := by
      have h := hq (delimit x ++ (t x).take i)
      have hlt := List.mem_range.mp hi
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_take, min_eq_left hlt.le] at h
      exact h.trans (TM2Composition.eval_mono q (by simp [m]))
    rw [List.length_flatMap]
    refine (List.sum_le_sum one).trans ?_
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul,
      pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by simp)
  convert (init.comp loop).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with x
  have h := emit_run f x (t x) (pad x) []
    ((bitEncode (delimit x ++ (delimit (t x) ++ (delimit (pad x) ++ [])))).length + 1)
    (by simp [length_bitEncode_bits, length_delimit]; omega) (bound x)
  simpa only [List.append_nil, Function.comp_apply] using h.symm

/-! ### Encoding the matrix -/

open Computability (decodeNat encodeNat)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (gad gad_good reduceCol_range convF_encodeE colorable_target_iff)

-- On an edgeless graph the public unary graph converter just recodes its vertex count
-- in the first field. This also supplies the binary header and budget of the matrix.
private theorem polyLengthCode : IsPolyTime (fun x : Word => bitEncode x.length) := by
  let step (_ : Unit) (_ : Bool) := ((), [true])
  have h (x : Word) : scan step (fun _ => [false]) () x = encodeE x.length [] := by
    induction x with
    | nil => rfl
    | cons b x ih => rw [scan, ih, List.length_cons]; rfl
  convert ((polyScan step (fun _ => [false]) ()).comp isPolyTime_convF).comp polyFirstFrame
    using 2 with x
  rw [Function.comp_apply, Function.comp_apply, h, convF_encodeE]
  change bitEncode x.length = firstFrame (delimit (bitEncode (x.length + 3 * 0)) ++ _)
  rw [firstFrame_delimit, Nat.mul_zero, Nat.add_zero]

-- We read the binary edge list from the graph converter. Using an upper bound for its
-- vertex count may add isolated vertices, which have no effect on proper colorings.
private def vertices (x : Word) := x ++ x ++ x

private def edges (x : Word) := firstFrame (afterFrame (convF x))

private def edgeAt (x : Word) (j : ℕ) : ℕ × ℕ :=
  let p := frameAt (bitEncode j) (edges x)
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def edgeList (x : Word) := (List.range (frameMarks (edges x)).length).map (edgeAt x)

private theorem edgeList_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeList (encodeE n es) = gad n es := by
  let gs := gad n es
  have he : edges (encodeE n es) = ((gs.map bitEncode).map delimit).flatten := by
    rw [edges, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
    rfl
  rw [edgeList, he, frameMarks_frames, List.length_replicate, List.length_map]
  apply List.ext_getElem (by simp [gs])
  intro i hi _
  have h : i < gs.length := by simpa using hi
  rw [List.getElem_map, List.getElem_range, edgeAt, he, frameAt,
    undelimitBlocks_flatten_delimit]
  simp only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  change (decodeNat (firstFrame (delimit (bitEncode gs[i].1) ++ bitEncode gs[i].2)),
    decodeNat (afterFrame (delimit (bitEncode gs[i].1) ++ bitEncode gs[i].2))) = gs[i]
  simp [BinaryNatEncoding.bitEncode_nat]

private def PolyLabel (r : Word → Label) : Prop :=
  ∃ u v : Word → Word, IsPolyTime u ∧ IsPolyTime v ∧ ∀ x, (decodeNat (u x), decodeNat (v x)) = r x

private theorem polyTagged {u : Word → Word} (hu : IsPolyTime u) (c : ℕ) :
    PolyLabel (fun x => (decodeNat (u x), c)) :=
  ⟨u, fun _ => encodeNat c, hu, polyConst _, by simp⟩

private theorem polyIndexed (c : ℕ) : PolyLabel (fun x => ((afterFrame x).length, c)) := by
  simpa [Function.comp_def, BinaryNatEncoding.bitEncode_nat] using
    polyTagged (polyAfterFrame.comp polyLengthCode) c

private theorem polyAnchor : PolyLabel (fun _ => anchor) :=
  ⟨_, _, polyConst (encodeNat 0), polyConst (encodeNat 3), by simp [anchor]⟩

private theorem PolyLabel.comp {r : Word → Label} {g : Word → Word} (hr : PolyLabel r)
    (hg : IsPolyTime g) : PolyLabel (r ∘ g) := by
  obtain ⟨u, v, hu, hv, he⟩ := hr
  exact ⟨_, _, hg.comp hu, hg.comp hv, fun x => he (g x)⟩

private theorem PolyLabel.eq {r s : Word → Label} (hr : PolyLabel r) (hs : PolyLabel s) :
    IsPolyTime (fun x => decide (r x = s x)) := by
  obtain ⟨u, v, hu, hv, he⟩ := hr
  obtain ⟨w, z, hw, hz, he'⟩ := hs
  convert (polyNatEq hu hw).combine Bool.and (polyNatEq hv hz) using 2 with x
  simp [← he x, ← he' x]

private theorem polyEntry {r a b : Word → Label} (hr : PolyLabel r) (ha : PolyLabel a)
    (hb : PolyLabel b) :
    IsPolyTime (fun x => delimit (bitEncode (entry (r x) (a x, b x)))) := by
  convert polyIte (hr.eq ha) (polyConst (delimit (bitEncode (0 : ℕ))))
    (polyIte (hr.eq hb) (polyConst (delimit (bitEncode (1 : ℕ))))
      (polyConst (delimit (bitEncode (2 : ℕ))))) using 2 with x
  simp only [entry, decide_eq_true_eq]
  split_ifs <;> rfl

private def triangleCode (r : Label) (t : Triple) : Word :=
  (triangle t).flatMap fun p => delimit (bitEncode (entry r p))

private theorem polyTriangle {r a b c : Word → Label} (hr : PolyLabel r) (ha : PolyLabel a)
    (hb : PolyLabel b) (hc : PolyLabel c) :
    IsPolyTime (fun x => triangleCode (r x) (a x, b x, c x)) :=
  polyAppend (polyEntry hr ha hb)
    (polyAppend (polyEntry hr hb hc) (polyAppend (polyEntry hr hc ha) (polyConst [])))

private def rowCode (x : Word) (r : Label) : Word :=
  (tests (vertices x).length (edgeList x)).flatMap (triangleCode r)

private theorem polyVertices : IsPolyTime vertices := by
  have h : IsPolyTime (fun x : Word => x) := Cslib.Complexity.isPolyTime_id
  exact polyAppend (polyAppend h h) h

private theorem polyEdges : IsPolyTime edges :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyCount : IsPolyTime (fun x => frameMarks (edges x)) :=
  polyEdges.comp (polyScan _ _ _)

private theorem polyTests {g : Word → Word} (hg : IsPolyTime g) (f : Word → Triple → Word)
    (hf : ∀ {a b c}, PolyLabel a → PolyLabel b → PolyLabel c →
      IsPolyTime fun x => f (firstFrame x) (a x, b x, c x)) :
    IsPolyTime (fun x => (tests (vertices (g x)).length (edgeList (g x))).flatMap (f x)) := by
  have hv : IsPolyTime (fun x => (List.range (vertices (g x)).length).flatMap
      (fun v => f x (vertexTest v))) :=
    polyRange (hg.comp polyVertices) (hf (polyIndexed 0) (polyIndexed 1) (polyIndexed 2))
  have hpair := polyFrameAt (polyAfterFrame.comp polyLengthCode)
    ((polyFirstFrame.comp hg).comp polyEdges)
  have hc (c : ℕ) : IsPolyTime (fun x => f (firstFrame x)
      (edgeTest (edgeAt (g (firstFrame x)) (afterFrame x).length) c)) :=
    hf (polyTagged (hpair.comp polyFirstFrame) c) (polyTagged (hpair.comp polyAfterFrame) c)
      polyAnchor
  have he : IsPolyTime (fun x => (List.range (frameMarks (edges (g x))).length).flatMap
      (fun j => [edgeTest (edgeAt (g x) j) 0, edgeTest (edgeAt (g x) j) 1,
        edgeTest (edgeAt (g x) j) 2].flatMap (f x))) :=
    polyRange (hg.comp polyCount) (polyAppend (hc 0) (polyAppend (hc 1)
      (polyAppend (hc 2) (polyConst []))))
  simpa only [Function.comp_def, tests, edgeList, List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc] using polyAppend hv he

private theorem polyRow {g : Word → Word} {r : Word → Label} (hg : IsPolyTime g)
    (hr : PolyLabel r) : IsPolyTime (fun x => delimit (rowCode (g x) (r x))) :=
  (polyTests hg (fun x => triangleCode (r x)) fun ha hb hc =>
    polyTriangle (hr.comp polyFirstFrame) ha hb hc).comp polyDelimit

private def build (x : Word) : MinimumErrorCorrectionInstance :=
  matrix (labels (vertices x).length) (tests (vertices x).length (edgeList x))

private theorem polyRows : IsPolyTime (fun x => bitEncode (build x).2.1) := by
  have ha := polyRow Cslib.Complexity.isPolyTime_id polyAnchor
  have hc (c : ℕ) := polyRow polyFirstFrame (polyIndexed c)
  have h : IsPolyTime (fun x => (List.range (vertices x).length).flatMap fun v =>
      [(v, 0), (v, 1), (v, 2)].flatMap fun r => delimit (rowCode x r)) :=
    polyRange polyVertices
      (polyAppend (hc 0) (polyAppend (hc 1) (polyAppend (hc 2) (polyConst []))))
  convert polyAppend ha h using 2 with x
  simp only [build, matrix, bitEncode_eq_flatMap, List.flatMap_map, labels, List.flatMap_cons,
    List.flatMap_assoc, rowCode]
  rfl

private theorem polyBuild : IsPolyTime (fun x => bitEncode (build x)) := by
  let k (x : Word) := vertices x ++ frameMarks (edges x) ++ frameMarks (edges x) ++
    frameMarks (edges x)
  have hk : IsPolyTime k := polyAppend (polyAppend (polyAppend polyVertices polyCount)
    polyCount) polyCount
  have hw := polyAppend (polyAppend hk hk) hk
  convert polyPack (hw.comp polyLengthCode) (polyPack polyRows (hk.comp polyLengthCode))
    using 2 with x
  have hlen : (build x).2.2 = (k x).length := by
    simp [build, matrix, tests, edgeList, k, List.length_flatMap, Function.comp_def]
    omega
  have hwid : (build x).1 = (k x ++ k x ++ k x).length := by
    rw [List.length_append, List.length_append, ← hlen]
    simp [build, matrix, List.length_flatMap, triangle]
    omega
  change delimit (bitEncode (build x).1) ++ (delimit (bitEncode (build x).2.1) ++
    bitEncode (build x).2.2) = _
  rw [hlen, hwid]
  rfl

private theorem build_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumErrorCorrectionDec (bitEncode (build (encodeE n es))) ∧
      (col3Dec (encodeE n es) = true ↔ ∃ s, ∀ t ∈ tests (vertices (encodeE n es)).length
        (edgeList (encodeE n es)), splitTriple s t) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hsize : es.length ≤ (edgeBits es).length := by
    clear hb hr
    induction es with
    | nil => simp
    | cons e es ih => simp [edgeBits] at ih ⊢; omega
  have hbound : n + 3 * es.length ≤ (vertices (encodeE n es)).length := by
    simp [vertices, encodeE_eq]
    omega
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hn, _⟩ := (gad_good n es n le_rfl hr).2 e he
    exact ⟨hu, hv, hn⟩
  have hg' : ∀ e ∈ gad n es, e.1 < (vertices (encodeE n es)).length ∧
      e.2 < (vertices (encodeE n es)).length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hu, hv, hn⟩ := hg e he
    exact ⟨hu.trans_le hbound, hv.trans_le hbound, hn⟩
  have hm : col3Dec (encodeE n es) =
      minimumErrorCorrectionDec (bitEncode (build (encodeE n es))) := by
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb]
    change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
    simp only [colorable_iff_exists_colProper hg, minimumErrorCorrectionDec, bitDecode_bitEncode,
      decide_eq_true_eq, build, edgeList_graph, wellFormed_matrix, true_and, coloring_iff hg']
  refine ⟨hm, ?_⟩
  rw [hm]
  simp only [minimumErrorCorrectionDec, bitDecode_bitEncode, decide_eq_true_eq, build,
    edgeList_graph, wellFormed_matrix, true_and, feasible_iff (nodup_labels _) (valid_pairs hg')]

private theorem PolyLabel.encode {r : Word → Label} (hr : PolyLabel r) :
    IsPolyTime fun x => bitEncode (r x) := by
  obtain ⟨u, v, hu, hv, he⟩ := hr
  have h := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  convert polyPack (hu.comp h) (hv.comp h) using 2 with x
  rw [← he x]
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rfl

/-- For each bit string, SAT accepts exactly when the labels in a generated list of triples
can be colored with two colors so that no triple is monochromatic. The list supports
polynomial-time concatenation: given a polynomial-time transformation `g` of the input, emit
one block per triple generated from `g x`. This takes polynomial time if `f` produces a block
in polynomial time whenever its parameter and the encoded triple are polynomial-time computable. -/
public theorem satDec_splitTriples :
    ∃ ts : List Bool → List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)),
      (∀ x, Cslib.CookLevin.satDec x = true ↔ ∃ s : ℕ × ℕ → Bool, ∀ t ∈ ts x,
        ¬(s t.1 = s t.2.1 ∧ s t.2.1 = s t.2.2)) ∧
      ∀ (g : List Bool → List Bool) (f : List Bool → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) → List Bool),
        IsPolyTime g → (∀ (u : List Bool → List Bool) (t : List Bool → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)),
          IsPolyTime u → IsPolyTime (fun x => bitEncode (t x)) →
          IsPolyTime (fun x => f (u x) (t x))) →
        IsPolyTime (fun x => (ts (g x)).flatMap (f x)) := by
  refine ⟨fun x => tests (vertices (reduceCol x)).length (edgeList (reduceCol x)), ?_, ?_⟩
  · intro x
    rw [satDec_eq_col3Dec_reduceCol]
    obtain ⟨n, es, he, hb⟩ := reduceCol_range x
    simp only [he]
    exact (build_correct hb).2
  · intro g f hg hf
    apply polyTests (hg.comp isPolyTime_reduceCol) f
    intro a b c ha hb hc
    exact hf firstFrame (fun x => (a x, b x, c x)) polyFirstFrame
      (polyPack ha.encode (polyPack hb.encode hc.encode))

/-- **SAT reduces to MINIMUM ERROR CORRECTION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Cilibrasi, van Iersel, Kelk and Tromp (2007), Section II.
-/
public theorem satDec_polyManyOneRed_minimumErrorCorrection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumErrorCorrectionDec := by
  refine ⟨_, isPolyTime_reduceCol.comp polyBuild, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [he]
  exact (build_correct hb).1

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
