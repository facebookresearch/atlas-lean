/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.RomanDominationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.MapFirst

/-!
# SAT reduces to Roman domination

Use the loopless graphs produced by the reduction to three-coloring. Each vertex gets a
triangle of choices and three private vertices joined to the triangle. Each edge gets two
copies of a test for each color, adjacent to the other choices at its endpoints. The budget
allows just one `2` per triangle, so each test must see a chosen color different from its own.

The transducer first frames the vertex and edge records, then numbers them in unary and
emits a fixed pattern of edges per record, converting each index to binary before framing it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RomanDomination

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  have h : (firstFrame ∘ delimit) = (fun x : Bits => x) := by
    funext x
    simpa using firstFrame_delimit x []
  exact h ▸ polyDelimit.comp polyFirstFrame

/-! ### Mapping a polynomial-time output function over numbered frames

Reserve a polynomial amount of space at the start. As each output is written, drop that
many bits of the reserve. The guarded step has bounded growth even on malformed states.
-/

private def trim (s : Bits) :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (x y : Bits) (k : ℕ) (hk : x.length ≤ k) :
    afterFrame (trim^[k] (delimit x ++ y)) = y.drop x.length := by
  induction k generalizing x y with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : x.length = 0)]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases x with
    | nil => simp [trim, ih]
    | cons b x =>
      simp only [trim, firstFrame_delimit, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.tail_cons, afterFrame_delimit]
      rw [ih _ _ (by simpa using hk), ← List.drop_one, List.drop_drop, Nat.add_comm]
      rfl

private theorem polyDrop {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => (y s).drop (x s).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := ht.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold trim
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]; omega)
  convert ((polyPack hx hy).comp hi).comp polyAfterFrame using 2 with s
  symm
  apply trim_run
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private def state (i xs pad acc : Bits) := delimit i ++ (delimit xs ++ (delimit pad ++ acc))
private def rest (s : Bits) := firstFrame (afterFrame s)
private def spare (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))
private def chunk (f : Bits → Bits) (s : Bits) := f (delimit (firstFrame s) ++ firstFrame (rest s))

private def step (f : Bits → Bits) (s : Bits) :=
  if (rest s).isEmpty then s else
  if decide ((chunk f s).length ≤ (spare s).length) then
    state (true :: firstFrame s) (afterFrame (rest s))
      ((spare s).drop (chunk f s).length) (output s ++ chunk f s)
  else s

private theorem polySteps {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => (step f)^[(bitEncode s).length + 1] s) := by
  have hr : IsPolyTime rest := polyAfterFrame.comp polyFirstFrame
  have hp : IsPolyTime spare := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hc : IsPolyTime (chunk f) := (polyPack polyFirstFrame (hr.comp polyFirstFrame)).comp hf
  have hs : IsPolyTime (step f) := polyIte (hr.comp polyIsEmpty) polySelf
    (polyIte ((polyPair hp hc).comp polyLengthLe)
      (polyPack (polyAppend (polyConst [true]) polyFirstFrame)
        (polyPack (hr.comp polyAfterFrame)
          (polyPack (polyDrop hc hp) (polyAppend ho hc)))) polySelf)
  apply hs.iterate 15
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_afterFrame_le (rest s)
  unfold step
  split
  · omega
  split
  · rename_i h
    have hle : (chunk f s).length ≤ (spare s).length := of_decide_eq_true h
    unfold spare at hle
    simp only [state, List.length_append, length_delimit, List.length_cons, List.length_drop,
      spare, output, rest] at h₄ ⊢
    omega
  · omega

private def unary (i : ℕ) := List.replicate i true
private def frames (xs : List Bits) := xs.flatMap delimit
private def result (s : Bits) := delimit (firstFrame s) ++ output s

private theorem run_steps (f : Bits → Bits) (p : Polynomial ℕ)
    (hp : ∀ x, (f x).length ≤ p.eval x.length) (L : ℕ) (xs : List Bits) (i k : ℕ)
    (pad acc : Bits) (hk : xs.length ≤ k) (hl : 2 * i + 2 * (frames xs).length ≤ L)
    (hb : xs.length * p.eval (L + 1) ≤ pad.length) :
    result ((step f)^[k] (state (unary i) (frames xs) pad acc)) =
      delimit (unary (i + xs.length)) ++
        (acc ++ (xs.zipIdx i).flatMap fun t => f (delimit (unary t.2) ++ t.1)) := by
  induction xs generalizing i k pad acc with
  | nil =>
    have he : step f (state (unary i) (frames []) pad acc) =
        state (unary i) (frames []) pad acc := by
      simp [step, rest, state, frames]
    rw [Function.iterate_fixed he]
    simp [result, state, output]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hxs : frames (x :: xs) = delimit x ++ frames xs := rfl
      rw [hxs, List.length_append, length_delimit] at hl
      let w := f (delimit (unary i) ++ x)
      have hw : w.length ≤ p.eval (L + 1) := (hp _).trans (TM2Composition.eval_mono p (by
        simp only [List.length_append, length_delimit, unary, List.length_replicate]; omega))
      rw [List.length_cons, Nat.succ_mul] at hb
      have hw' : w.length ≤ pad.length := by omega
      have hn : (delimit x ++ frames xs).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro h
        have := congrArg List.length h
        simp [length_delimit] at this
      have he : step f (state (unary i) (frames (x :: xs)) pad acc) =
          state (unary (i + 1)) (frames xs) (pad.drop w.length) (acc ++ w) := by
        simp only [step, chunk, rest, state, spare, output, hxs, firstFrame_delimit,
          afterFrame_delimit, hn, Bool.false_eq_true, ite_false, decide_eq_true_eq]
        rw [ite_eq_left hw']
        simp only [unary, List.replicate_succ, w]
      rw [Function.iterate_succ_apply, he, ih (i + 1) k _ _ (by simpa using hk)
        (by omega) (by rw [List.length_drop]; omega)]
      rw [List.length_cons, List.zipIdx_cons, List.flatMap_cons, List.append_assoc,
        show i + 1 + xs.length = i + (xs.length + 1) by omega]

private theorem polyNumbered {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ xs : List Bits, g (frames xs) =
      delimit (unary xs.length) ++
        (xs.zipIdx.flatMap fun t => f (delimit (unary t.2) ++ t.1)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let q := Polynomial.X * (p.comp (Polynomial.C 2 * Polynomial.X + 1))
  have hi := polyPack (polyConst []) (polyPack polySelf (polyPack (polySize q) (polyConst [])))
  have ho : IsPolyTime result := polyPack polyFirstFrame
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  refine ⟨_, (hi.comp (polySteps hf)).comp ho, ?_⟩
  intro xs
  have hx : xs.length ≤ (frames xs).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      change (x :: xs).length ≤ (delimit x ++ frames xs).length
      rw [List.length_append, length_delimit, List.length_cons]; omega
  let pad := List.replicate (q.eval (frames xs).length) false
  let s := state (unary 0) (frames xs) pad []
  have h := run_steps f p hp (2 * (frames xs).length) xs 0 ((bitEncode s).length + 1) pad []
    (by simp only [s, state, length_bitEncode_bits, List.length_append, length_delimit]; omega)
    (by omega) (by simp only [pad, List.length_replicate, q, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one]; exact Nat.mul_le_mul_right _ hx)
  simp only [Nat.zero_add, List.nil_append] at h
  exact h

/-! ### The graph on six vertices per record -/

private def choices : List Edge :=
  ((List.range 3).product (List.range 6)).filter fun p => p.1 < p.2

private def tests : List Edge :=
  ((List.range 3).product (List.range 6)).filter fun p => p.1 ≠ p.2 % 3

private def links (ps : List Edge) (u i : ℕ) : List Edge :=
  ps.map fun p => (6 * u + p.1, 6 * i + p.2)

private def gadget (r : Option Edge) (i : ℕ) : List Edge :=
  match r with
  | none => links choices i i
  | some e => links tests e.1 i ++ links tests e.2 i

private def records (n : ℕ) (es : List Edge) : List (Option Edge) :=
  List.replicate n none ++ es.map some

private def edges (n : ℕ) (es : List Edge) :=
  (records n es).zipIdx.flatMap fun p => gadget p.1 p.2

private def target (n : ℕ) (es : List Edge) : RomanDominationInstance :=
  (6 * (n + es.length), edges n es, 2 * n)

private theorem mem_choices {p : Edge} : p ∈ choices ↔ p.1 < 3 ∧ p.2 < 6 ∧ p.1 < p.2 := by
  rcases p with ⟨a,b⟩
  simp [choices, and_assoc]

private theorem mem_tests {p : Edge} : p ∈ tests ↔ p.1 < 3 ∧ p.2 < 6 ∧ p.1 ≠ p.2 % 3 := by
  rcases p with ⟨a,b⟩
  simp [tests, and_assoc]

private theorem mem_records {n i : ℕ} {es : List Edge} {r : Option Edge} :
    (r, i) ∈ (records n es).zipIdx ↔
      (i < n ∧ r = none) ∨ ∃ j, ∃ hj : j < es.length, i = n + j ∧ r = some es[j] := by
  rw [records, List.zipIdx_append, List.length_replicate, Nat.zero_add, List.mem_append]
  simp only [List.mem_iff_getElem, List.length_zipIdx, List.length_replicate, List.length_map,
    List.getElem_zipIdx, List.getElem_replicate, List.getElem_map, Prod.mk.injEq, Nat.zero_add]
  constructor
  · rintro (⟨j, hj, hr, rfl⟩ | ⟨j, hj, hr, he⟩)
    · exact .inl ⟨hj, hr.symm⟩
    · exact .inr ⟨j, hj, by omega, hr.symm⟩
  · rintro (⟨hi, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · exact .inl ⟨i, hi, rfl, rfl⟩
    · exact .inr ⟨j, hj, rfl, by omega⟩

private theorem mem_edges {n : ℕ} {es : List Edge} {a b : ℕ} :
    (a, b) ∈ edges n es ↔
      (∃ i < n, ∃ p ∈ choices, a = 6 * i + p.1 ∧ b = 6 * i + p.2) ∨
      ∃ j, ∃ hj : j < es.length, ∃ p ∈ tests, b = 6 * (n + j) + p.2 ∧
        (a = 6 * es[j].1 + p.1 ∨ a = 6 * es[j].2 + p.1) := by
  rw [edges, List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, i⟩, hi, h⟩
    rcases mem_records.mp hi with ⟨hlt, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact .inl ⟨i, hlt, p, hp, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
    · rcases List.mem_append.mp h with h | h <;> obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      · exact .inr ⟨j, hj, p, hp, (Prod.mk.inj he).2.symm, .inl (Prod.mk.inj he).1.symm⟩
      · exact .inr ⟨j, hj, p, hp, (Prod.mk.inj he).2.symm, .inr (Prod.mk.inj he).1.symm⟩
  · rintro (⟨i, hi, p, hp, rfl, rfl⟩ | ⟨j, hj, p, hp, rfl, ha⟩)
    · exact ⟨(none, i), mem_records.mpr (.inl ⟨hi, rfl⟩), List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    · refine ⟨(some es[j], n + j), mem_records.mpr (.inr ⟨j, hj, rfl, rfl⟩), ?_⟩
      rcases ha with rfl | rfl
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem gadget_range {r : Option Edge} {i : ℕ} {e : Edge} (h : e ∈ gadget r i) :
    6 * i ≤ e.2 ∧ e.2 < 6 * i + 6 := by
  cases r with
  | none =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_choices.mp hp).2.1 _⟩
  | some e =>
    rcases List.mem_append.mp h with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h <;>
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_tests.mp hp).2.1 _⟩

private theorem links_nodup {ps : List Edge} (h : ps.Nodup) (u i : ℕ) : (links ps u i).Nodup := by
  apply h.map
  intro p q he
  exact Prod.ext (Nat.add_left_cancel (Prod.mk.inj he).1) (Nat.add_left_cancel (Prod.mk.inj he).2)

private theorem wellFormed {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (target n es) := by
  have bounds {a b : ℕ} (h : (a,b) ∈ edges n es) : a < b ∧ b < 6 * (n + es.length) := by
    rcases mem_edges.mp h with ⟨i, hi, p, hp, ha, hb'⟩ | ⟨j, hj, p, hp, hb', ha⟩
    · have := mem_choices.mp hp
      omega
    · have := mem_tests.mp hp
      have := hb es[j] (List.getElem_mem hj)
      omega
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · rintro ⟨r, i⟩ hi
      have hd := (List.nodup_range (n := 3)).product (List.nodup_range (n := 6))
      rcases mem_records.mp hi with ⟨_, rfl⟩ | ⟨j, hj, rfl, rfl⟩
      · exact links_nodup (hd.filter _) _ _
      · refine List.nodup_append.mpr ⟨links_nodup (hd.filter _) _ _,
          links_nodup (hd.filter _) _ _, ?_⟩
        intro e h₁ e' h₂ hee
        subst e'
        obtain ⟨p, hp, he⟩ := List.mem_map.mp h₁
        obtain ⟨q, hq, he'⟩ := List.mem_map.mp h₂
        have heq := (Prod.mk.inj (he.trans he'.symm)).1
        have := (mem_tests.mp hp).1
        have := (mem_tests.mp hq).1
        have := (hb es[j] (List.getElem_mem hj)).2.2
        omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij e h₁ h₂
      simp only [List.getElem_zipIdx, Nat.zero_add] at h₁ h₂
      have := gadget_range h₁
      have := gadget_range h₂
      omega
  · rintro ⟨a,b⟩ he
    obtain ⟨hab, hbn⟩ := bounds he
    exact ⟨hab.trans hbn, hbn, hab.ne, fun h => hab.asymm (bounds h).1⟩

/-! ### Weight accounting and correctness -/

private def cost (l : ℕ → ℕ) (i : ℕ) := ∑ a ∈ Finset.range 6, l (6 * i + a)

private theorem blocks_sum (l : ℕ → ℕ) (m : ℕ) :
    ∑ v ∈ Finset.range (6 * m), l v = ∑ i ∈ Finset.range m, cost l i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (cost l) m]
    rfl

private def budget (n i : ℕ) := if i < n then 2 else 0

private theorem budget_sum (n m : ℕ) : ∑ i ∈ Finset.range (n + m), budget n i = 2 * n := by
  rw [Finset.sum_range_add]
  have h : ∑ i ∈ Finset.range n, budget n i = ∑ _i ∈ Finset.range n, 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left (Finset.mem_range.mp hi)
  rw [h]
  simp [budget, Nat.mul_comm]

private def label (n : ℕ) (c : ℕ → Fin 3) (v : ℕ) :=
  if v / 6 < n ∧ (c (v / 6)).val = v % 6 then 2 else 0

private theorem label_at (n : ℕ) (c : ℕ → Fin 3) (i a : ℕ) (ha : a < 6) :
    label n c (6 * i + a) = if i < n ∧ (c i).val = a then 2 else 0 := by
  unfold label
  rw [show (6 * i + a) / 6 = i by omega, show (6 * i + a) % 6 = a by omega]

private theorem cost_label (n : ℕ) (c : ℕ → Fin 3) (i : ℕ) :
    cost (label n c) i = budget n i := by
  unfold cost
  have he : ∑ a ∈ Finset.range 6, label n c (6 * i + a) =
      ∑ a ∈ Finset.range 6, if (c i).val = a then budget n i else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [label_at _ _ _ _ (Finset.mem_range.mp ha)]
    by_cases h : (c i).val = a <;> simp [h, budget]
  rw [he, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]

private theorem feasible_of_color {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (c : ℕ → Fin 3) (hc : ColProper c es) :
    RomanDominationFeasible (target n es) := by
  refine ⟨fun v => label n c v.val, ?_, ?_, ?_⟩
  · intro v
    change label n c v.val ≤ 2
    unfold label
    split <;> omega
  · intro v hv
    change label n c v.val = 0 at hv
    let i := v.val / 6
    let b := v.val % 6
    have hv' : v.val = 6 * i + b := by unfold i b; omega
    have hb' : b < 6 := Nat.mod_lt _ (by decide)
    have hvn : v.val < 6 * (n + es.length) := v.isLt
    suffices h : ∃ u < n, (6 * u + (c u).val, v.val) ∈ edges n es ∨
        (v.val, 6 * u + (c u).val) ∈ edges n es by
      obtain ⟨u, hu, he⟩ := h
      let a : Fin (target n es).1 := ⟨6 * u + (c u).val, by change _ < 6 * (n + es.length); omega⟩
      have ha : label n c a.val = 2 := (label_at n c u (c u).val (by omega)).trans
        (ite_eq_left ⟨hu, rfl⟩)
      refine ⟨a, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, he⟩, ha⟩
      intro heq
      rw [heq, hv] at ha
      contradiction
    rw [hv']
    by_cases hi : i < n
    · rw [hv', label_at n c i b hb'] at hv
      have hne : (c i).val ≠ b := by intro he; simp [hi, he] at hv
      refine ⟨i, hi, ?_⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (mem_edges.mpr (.inl ⟨i, hi, ((c i).val, b),
          mem_choices.mpr ⟨(c i).isLt, hb', h⟩, rfl, rfl⟩))
      · exact .inr (mem_edges.mpr (.inl ⟨i, hi, (b, (c i).val),
          mem_choices.mpr ⟨h.trans (c i).isLt, by change (c i).val < 6; omega, h⟩, rfl, rfl⟩))
    · let j := i - n
      have hj : j < es.length := by unfold j; omega
      have hm := List.getElem_mem (l := es) hj
      obtain ⟨hu, hw, _⟩ := hb es[j] hm
      by_cases h : (c es[j].1).val = b % 3
      · have hne : (c es[j].2).val ≠ b % 3 := fun he => hc _ hm (Fin.ext (h.trans he.symm))
        exact ⟨_, hw, .inl (mem_edges.mpr (.inr ⟨j, hj, ((c es[j].2).val, b),
          mem_tests.mpr ⟨(c _).isLt, hb', hne⟩, by dsimp [j]; omega, .inr rfl⟩))⟩
      · exact ⟨_, hu, .inl (mem_edges.mpr (.inr ⟨j, hj, ((c es[j].1).val, b),
          mem_tests.mpr ⟨(c _).isLt, hb', h⟩, by dsimp [j]; omega, .inl rfl⟩))⟩
  · change ∑ v : Fin (6 * (n + es.length)), label n c v.val ≤ 2 * n
    rw [Fin.sum_univ_eq_sum_range (label n c), blocks_sum]
    simp only [cost_label, budget_sum, le_refl]

private def Defended (n : ℕ) (es : List Edge) (l : ℕ → ℕ) : Prop :=
  ∀ v < 6 * (n + es.length), l v = 0 →
    ∃ u, ((u,v) ∈ edges n es ∨ (v,u) ∈ edges n es) ∧ l u = 2

private theorem has_choice {n : ℕ} {es : List Edge} {l : ℕ → ℕ}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hd : Defended n es l)
    (i : ℕ) (hi : i < n) (h : cost l i ≤ 2) : ∃ a : Fin 3, l (6 * i + a.val) = 2 := by
  have hz : ∃ b, 3 ≤ b ∧ b < 6 ∧ l (6 * i + b) = 0 := by
    simp only [cost, Finset.sum_range_succ, Finset.sum_range_zero] at h
    by_cases h₃ : l (6 * i + 3) = 0
    · exact ⟨3, by decide, by decide, h₃⟩
    by_cases h₄ : l (6 * i + 4) = 0
    · exact ⟨4, by decide, by decide, h₄⟩
    exact ⟨5, by decide, by decide, by omega⟩
  obtain ⟨b, hb₁, hb₂, hz⟩ := hz
  obtain ⟨u, he, hu⟩ := hd (6 * i + b) (by omega) hz
  rcases he with he | he
  · rcases mem_edges.mp he with ⟨k, _, p, hp, rfl, he⟩ | ⟨j, _, p, _, he, _⟩
    · have hp' := mem_choices.mp hp
      have : k = i := by omega
      subst k
      exact ⟨⟨p.1, hp'.1⟩, hu⟩
    · omega
  · rcases mem_edges.mp he with ⟨k, _, p, hp, he, _⟩ | ⟨j, hj, p, hp, _, he⟩
    · have := mem_choices.mp hp
      omega
    · have := mem_tests.mp hp
      have := hb es[j] (List.getElem_mem hj)
      omega

private theorem color_of_feasible {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : RomanDominationFeasible (target n es)) : ∃ c, ColProper c es := by
  obtain ⟨f, _, hd, hw⟩ := hf
  let l (v : ℕ) := if h : v < (target n es).1 then f ⟨v,h⟩ else 0
  have hl (v : Fin (target n es).1) : l v.val = f v := by simp [l, v.isLt]
  have hd' : Defended n es l := by
    intro v hv hz
    let w : Fin (target n es).1 := ⟨v, hv⟩
    obtain ⟨u, he, hu⟩ := hd w ((hl w).symm.trans hz)
    exact ⟨u.val, ((SimpleGraph.fromRel_adj _ _ _).mp he).2, (hl u).trans hu⟩
  have hs : ∑ i ∈ Finset.range (n + es.length), cost l i ≤ 2 * n := by
    rw [← blocks_sum, ← Fin.sum_univ_eq_sum_range]
    change ∑ v : Fin (target n es).1, l v.val ≤ _
    simpa only [hl] using (show ∑ v, f v ≤ 2 * n from hw)
  have hlo (i : ℕ) (_hi : i ∈ Finset.range (n + es.length)) : budget n i ≤ cost l i := by
    unfold budget
    split
    · rename_i hi
      by_contra! h
      obtain ⟨a, ha⟩ := has_choice hb hd' i hi h.le
      have hle : l (6 * i + a.val) ≤ cost l i := Finset.single_le_sum
        (f := fun j => l (6 * i + j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      omega
    · exact Nat.zero_le _
  have heq := (Finset.sum_eq_sum_iff_of_le hlo).mp
    (le_antisymm (Finset.sum_le_sum hlo) (by rw [budget_sum]; exact hs))
  have hc (i : ℕ) (hi : i < n) : cost l i = 2 := by
    rw [← heq i (Finset.mem_range.mpr (by omega)), budget, ite_eq_left hi]
  have hchoose (i : ℕ) : ∃ a : Fin 3, i < n → l (6 * i + a.val) = 2 := by
    by_cases hi : i < n
    · obtain ⟨a, ha⟩ := has_choice hb hd' i hi (hc i hi).le
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose c hcol using hchoose
  have unique (i : ℕ) (hi : i < n) (a : ℕ) (ha : a < 3) (h : l (6 * i + a) = 2) :
      a = (c i).val := by
    have hle (j : ℕ) (_ : j ∈ Finset.range 6) :
        (if (c i).val = j then 2 else 0) ≤ l (6 * i + j) := by
      split
      · subst j; exact (hcol i hi).ge
      · exact Nat.zero_le _
    have h' := (Finset.sum_eq_sum_iff_of_le hle).mp (by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
      exact (hc i hi).symm) a (Finset.mem_range.mpr (by omega))
    split at h' <;> omega
  refine ⟨c, ?_⟩
  intro e he heqcol
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hends := hb es[j] (List.getElem_mem hj)
  let b := (c es[j].1).val
  have hb' : b < 3 := (c _).isLt
  have hz : l (6 * (n + j) + b) = 0 := by
    have hle : l (6 * (n + j) + b) ≤ cost l (n + j) := Finset.single_le_sum
      (f := fun a => l (6 * (n + j) + a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
    rw [← heq _ (Finset.mem_range.mpr (by omega)), budget, ite_eq_right (by omega)] at hle
    exact Nat.eq_zero_of_le_zero hle
  obtain ⟨u, he, hu⟩ := hd' (6 * (n + j) + b) (by omega) hz
  rcases he with he | he
  · rcases mem_edges.mp he with ⟨i, hi, p, hp, _, he⟩ | ⟨k, hk, p, hp, he, hu'⟩
    · have := mem_choices.mp hp
      omega
    · obtain ⟨ha, hb'', hne⟩ := mem_tests.mp hp
      have hkj : k = j := by omega
      subst k
      have hpb : p.2 % 3 = b := by omega
      rw [hpb] at hne
      rcases hu' with rfl | rfl
      · exact hne (unique _ hends.1 _ ha hu)
      · exact hne ((unique _ hends.2.1 _ ha hu).trans (congrArg Fin.val heqcol.symm))
  · rcases mem_edges.mp he with ⟨i, hi, p, hp, he, _⟩ | ⟨k, hk, p, hp, _, he⟩
    · have := mem_choices.mp hp
      omega
    · have := mem_tests.mp hp
      have := hb es[k] (List.getElem_mem hk)
      omega

/-! ### From unary graph records to canonical binary instances -/

private def payload : Option Edge → Bits
  | none => []
  | some (u,v) => delimit (unary u) ++ unary v

-- In the header each `true` emits an empty frame. The first endpoint of an edge is
-- delimited twice, the second only once, since the payload itself is framed.
private def parse : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [false])
  | none, false => (some false, [])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

private def readAt := scan parse (fun _ => [])

private theorem read_second (v : ℕ) (r : Bits) :
    readAt (some true) (unary v ++ false :: r) = delimit (unary v) ++ readAt (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change true :: true :: readAt (some true) (unary v ++ false :: r) = _
    rw [ih]
    rfl

private theorem read_edge (u v : ℕ) (r : Bits) :
    readAt (some false) (unary u ++ false :: (unary v ++ false :: r)) =
      delimit (payload (some (u,v))) ++ readAt (some false) r := by
  induction u with
  | zero =>
    change true :: false :: readAt (some true) (unary v ++ false :: r) = _
    rw [read_second]
    rfl
  | succ u ih =>
    change true :: true :: true :: true ::
      readAt (some false) (unary u ++ false :: (unary v ++ false :: r)) = _
    rw [ih]
    rfl

private theorem read_graph (n : ℕ) (es : List Edge) :
    readAt none (encodeE n es) = frames ((records n es).map payload) := by
  induction n with
  | zero =>
    change readAt (some false) (edgeBits es) = frames ((es.map some).map payload)
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u,v⟩ := e
      have he : edgeBits ((u,v) :: es) = unary u ++ false :: (unary v ++ false :: edgeBits es) := by
        simp [unary, edgeBits, List.append_assoc]
      rw [he, read_edge, ih]
      rfl
  | succ n ih =>
    change false :: readAt none (encodeE n es) = _
    rw [ih]
    rfl

private def headerStep (q b : Bool) : Bool × Bits := (q && b, if q && b then [true] else [])

private theorem read_header (n : ℕ) (es : List Edge) :
    scan headerStep (fun _ => []) true (encodeE n es) = unary n := by
  have stop (r : Bits) : scan headerStep (fun _ => []) false r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => exact ih
  induction n with
  | zero => exact stop (edgeBits es)
  | succ n ih => exact congrArg (List.cons true) ih

private theorem polyIndex {x : Bits → Bits} (hx : IsPolyTime x) (k a : ℕ) :
    IsPolyTime (fun s => bitEncode (k * (x s).length + a)) := by
  let p := Polynomial.C k * Polynomial.X + Polynomial.C a
  have h := ((hx.comp (polySize p)).comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  simp only [Function.comp_apply, List.length_replicate, p, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  symm
  simpa using firstFrame_delimit (bitEncode (k * (x s).length + a)) []

private theorem polyLinks (ps : List Edge) {x y : Bits → Bits}
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime (fun s => bitEncode (links ps (x s).length (y s).length)) := by
  induction ps with
  | nil => exact polyConst []
  | cons p ps ih =>
    exact polyPack (polyPack (polyIndex hx 6 p.1) (polyIndex hy 6 p.2)) ih

private def emit (s : Bits) :=
  let i := (firstFrame s).length
  let r := afterFrame s
  if r.isEmpty then bitEncode (links choices i i) else
    bitEncode (links tests (firstFrame r).length i) ++
      bitEncode (links tests (afterFrame r).length i)

private theorem polyEmit : IsPolyTime emit :=
  polyIte (polyAfterFrame.comp polyIsEmpty) (polyLinks choices polyFirstFrame polyFirstFrame)
    (polyAppend (polyLinks tests (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyLinks tests (polyAfterFrame.comp polyAfterFrame) polyFirstFrame))

private theorem emit_record (i : ℕ) (r : Option Edge) :
    emit (delimit (unary i) ++ payload r) = bitEncode (gadget r i) := by
  cases r with
  | none =>
    simp only [emit, firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate]
    rfl
  | some e =>
    have hn : (payload (some e)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      have := congrArg List.length h
      simp [payload, length_delimit] at this
    simp only [emit, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true, ite_false]
    simp only [payload, firstFrame_delimit, afterFrame_delimit, unary, List.length_replicate,
      gadget]
    simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem emit_all (rs : List (Option Edge)) (i : ℕ) :
    ((rs.map payload).zipIdx i).flatMap (fun t => emit (delimit (unary t.2) ++ t.1)) =
      bitEncode ((rs.zipIdx i).flatMap fun p => gadget p.1 p.2) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.flatMap_cons, emit_record, ih]
    simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem transducer : ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ n es, g (encodeE n es) = bitEncode (target n es) := by
  obtain ⟨f, hf, h⟩ := polyNumbered polyEmit
  have ha := (polyScan parse (fun _ => []) none).comp hf
  have hb := polyScan headerStep (fun _ => []) true
  refine ⟨_, polyPack (polyIndex (ha.comp polyFirstFrame) 6 0)
    (polyPack (ha.comp polyAfterFrame) (polyIndex hb 2 0)), ?_⟩
  intro n es
  have he : f (readAt none (encodeE n es)) =
      delimit (unary (n + es.length)) ++ bitEncode (edges n es) := by
    rw [read_graph, h, List.length_map, emit_all]
    simp only [records, List.length_append, List.length_replicate, List.length_map, edges]
  simp only [Function.comp_apply, ← show readAt = scan parse (fun _ => []) from rfl,
    he, firstFrame_delimit, afterFrame_delimit, read_header, unary, List.length_replicate,
    Nat.add_zero]
  rfl

/-- **SAT reduces to ROMAN DOMINATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi, and S.
T. Hedetniemi, "Roman domination in graphs", Discrete Mathematics 278 (2004), 11-22. -/
public theorem satDec_polyManyOneRed_romanDomination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec romanDominationDec := by
  obtain ⟨g, hg, h⟩ := transducer
  refine ⟨g ∘ reduceCol, isPolyTime_reduceCol.comp hg, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, h, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb, and_iff_right hr]
  simp only [romanDominationDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed hb, true_and]
  exact ⟨fun ⟨c, hc⟩ => feasible_of_color hb c hc, color_of_feasible hb⟩

end MetaMathlibExt.Complexity.NPComplete.RomanDomination
