/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Two-processor multiprocessor-task open shop with maximum lateness

`multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP` proves that `OMPT2||L_max` belongs
to NP. The certificate is a table with one row per job: a label, the completion time `C_j`, the
two sides `C_j + y⁻` and `d_j + y⁺` of the lateness inequality, and a task table that lists, for
each stage, a label, the start time, the finish time and the required processors. The verifier
checks every sum with a subset-sum test, compares the two sides, and checks that tasks of one job,
and tasks of different jobs that share a processor, occupy disjoint intervals. Strictly decreasing
labels tell rows apart even when two rows hold the same numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopTwoMachinesMaximumLateness
  (MultipurposeOpenShopTwoMachinesMaximumLatenessInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- A projection on decoded data can be realized without re-encoding its input. -/
private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

/-- A polynomial test is required to agree on every successfully decoded word. -/
private def Tests (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem readSelf : Reads (fun a : A => a) := by
  refine ⟨id, ?_, fun _ _ h => h⟩
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
    funext x
    induction x <;> simp_all [scan]
  rw [← h]
  exact polyScan _ _ _

private theorem readConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem Reads.snd {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem pairDecode {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some u, some v => some (u, v)
      | _, _ => none) = some (a, b)
  simp [hx, hy]

private theorem Reads.pair {f : A → B} {g : A → C} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => (f a, g a)) := by
  obtain ⟨_, hp, ep⟩ := hf
  obtain ⟨_, hq, eq⟩ := hg
  exact ⟨_, polyPack hp hq, fun x a h => pairDecode (ep x a h) (eq x a h)⟩

private theorem Tests.pre {P : B → Prop} {f : A → B} (h : Tests P) (hf : Reads f) :
    Tests (fun a => P (f a)) := by
  obtain ⟨_, hp, ep⟩ := hf
  obtain ⟨_, hq, eq⟩ := h
  exact ⟨_, hp.comp hq, fun x a hx => eq _ _ (ep x a hx)⟩

variable {P Q : A → Prop}

private theorem Tests.conj (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, combine Bool.and h k, fun x a hx => by simp only [Bool.and_eq_true, e x a hx,
    d x a hx]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, polyNotB h, fun x a hx => by simp [← e x a hx]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  classical
  simpa only [not_and, not_not] using (hp.conj hq.neg).neg

private theorem Tests.disj (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∨ Q a) := by
  classical
  simpa only [not_and_or, not_not] using (hp.neg.conj hq.neg).neg

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

variable {f g k : A → ℕ}

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a = g a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, l, d⟩ := hg
  exact ⟨_, polyNatEq h l, fun x a hx => by simp [natRead (e x a hx), natRead (d x a hx)]⟩

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests (fun a => f a < g a) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, l, d⟩ := hg
  exact ⟨_, polyNatLt h l, fun x a hx => by simp [natRead (e x a hx), natRead (d x a hx)]⟩

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (hg.lt hf).neg

/-- Check a binary addition by selecting both summands in a subset-sum instance. -/
private theorem Reads.add (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests (fun a => f a + g a = k a) := by
  obtain ⟨u, h, e⟩ := hf
  obtain ⟨v, l, d⟩ := hg
  obtain ⟨w, m, r⟩ := hk
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (m.comp hn) (polyPack (h.comp hn) ((l.comp hn).comp polyDelimit))
  refine ⟨_, (polyPair hs (polyConst [true, true])).comp Karp.isPolyTime_ssCheck, ?_⟩
  intro x a hx
  have he : delimit (FramedCNF.normalizeNat (w x)) ++
      (delimit (FramedCNF.normalizeNat (u x)) ++ delimit (FramedCNF.normalizeNat (v x))) =
      Karp.encodeSS [f a, g a] (k a) := by
    simp [Karp.encodeSS, FramedCNF.normalizeNat_eq_encode_decode, natRead (e x a hx),
      natRead (d x a hx), natRead (r x a hx)]
  simp only [Function.comp_apply, he, Karp.SSVerify.ssCheck_encode]
  change [f a, g a].sum = k a ↔ _
  simp

private theorem Tests.every {xs : A → List B} (hx : Reads xs)
    {R : A → B → Prop} (hr : Tests (fun p : A × B => R p.1 p.2)) :
    Tests (fun a => ∀ b ∈ xs a, R a b) := by
  classical
  obtain ⟨u, hu, eu⟩ := hx
  obtain ⟨v, hv, ev⟩ := hr
  obtain ⟨w, hw, ew⟩ := (readSelf (A := A))
  let t := fun c b => v (delimit c ++ b)
  refine ⟨_, polyAllF (P := t) ((polyPack polyFirstFrame polyAfterFrame).comp hv) hw hu, ?_⟩
  intro x a h
  rw [allF_decode (Q := fun b => decide (R a b)) (eu x a h)]
  · simp
  · intro b y hy
    exact Bool.eq_iff_iff.mpr (by simp only [t, ev _ _ (pairDecode (ew x a h) hy),
      decide_eq_true_eq])

private def Align (xs : List A) (ys : List B) (R : A → B → Prop) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

private theorem Tests.align {xs : A → List B} {ys : A → List C} (hx : Reads xs)
    (hy : Reads ys) {R : A → B → C → Prop}
    (hr : Tests (fun p : A × B × C => R p.1 p.2.1 p.2.2)) :
    Tests (fun a => Align (xs a) (ys a) (R a)) := by
  classical
  obtain ⟨u, hu, eu⟩ := hx
  obtain ⟨v, hv, ev⟩ := hy
  obtain ⟨w, hw, ew⟩ := (readSelf (A := A))
  obtain ⟨q, hq, eq⟩ := hr
  let t := fun c b d => q (delimit c ++ (delimit b ++ d))
  have ha := polyAfterFrame
  have ht := (polyPack polyFirstFrame (polyPack (ha.comp polyFirstFrame) (ha.comp ha))).comp hq
  refine ⟨_, polyAll2 (P := t) ht hw hu hv, ?_⟩
  intro x a h
  rw [all2_decode (Q := fun b d => decide (R a b d)) (eu x a h) (ev x a h)]
  · simp [Align]
  · intro b d i j hi hj
    exact Bool.eq_iff_iff.mpr (by simp only [t, eq _ _ (pairDecode (ew x a h)
      (pairDecode hi hj)), decide_eq_true_eq])

private theorem Reads.pos {xs : A → List B} (hx : Reads xs) :
    Tests (fun a => 0 < (xs a).length) := by
  obtain ⟨u, hu, eu⟩ := hx
  refine ⟨_, polyFrameLt (polyConst []) hu, fun x a h => ?_⟩
  rw [frameLt_decode (eu x a h), decide_eq_true_eq]
  rfl

/-- Shift a table by one row, supplying the final value for a recurrence. -/
private theorem Reads.shift {xs : A → List B} (hx : Reads xs) (z : B) :
    Reads (fun a => (xs a ++ [z]).tail) := by
  obtain ⟨u, hu, eu⟩ := hx
  refine ⟨_, (polyAppend hu (polyConst (delimit (bitEncode z)))).comp polyAfterFrame, ?_⟩
  intro x a h
  have hd := eu x a h
  change (undelimitBlocks (u x)).bind (List.mapM bitDecode) = some (xs a) at hd
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
  have he := blocks_decode_sound hb
  change bitDecode (afterFrame (u x ++ delimit (bitEncode z))) = some (xs a ++ [z]).tail
  rw [he]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  generalize xs a = ys at hf ⊢
  cases hf with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    rw [← List.append_nil (delimit _), afterFrame_delimit]
    rfl
  | @cons b y bs ys _ ht =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      List.cons_append, List.tail_cons]
    have hr : List.Forall₂ (fun p a => bitDecode (α := B) p = some a)
        (bs ++ [bitEncode z]) (ys ++ [z]) :=
      by
        clear * - ht z
        induction ht with
        | nil => exact .cons (bitDecode_bitEncode _) .nil
        | cons h _ ih => exact .cons h ih
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    have ht' := undelimitBlocks_flatten_delimit (bs ++ [bitEncode z])
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil] at ht'
    rw [ht']
    exact List.mapM_eq_some_iff_forall₂.mpr hr

private def Links (R : A → A → Prop) (z : A) (xs : List A) : Prop :=
  Align xs (xs ++ [z]).tail R

private theorem Tests.links {xs : A → List B} (hx : Reads xs) (z : B)
    {R : B → B → Prop} (hr : Tests (fun p : B × B => R p.1 p.2)) :
    Tests (fun a => Links R z (xs a)) := by
  exact Tests.align (R := fun _ => R) hx (hx.shift z) (hr.pre readSelf.snd)

private theorem Tests.mem {xs : A → List ℕ} (hf : Reads f) (hx : Reads xs) :
    Tests (fun a => f a ∈ xs a) := by
  have hi := readSelf (A := ℕ × List ℕ)
  have hj := readSelf (A := (ℕ × List ℕ) × ℕ)
  have h := Tests.every (R := fun p b => ¬p.1 = b) hi.snd (hj.fst.fst.eq hj.snd).neg
  simpa [List.mem_iff_get, eq_comm] using h.neg.pre (hf.pair hx)

private theorem Tests.subsets {xs ys : A → List ℕ} (hx : Reads xs) (hy : Reads ys) :
    Tests (fun a => (xs a).toFinset ⊆ (ys a).toFinset) := by
  have hi := readSelf (A := List ℕ × List ℕ)
  have hj := readSelf (A := (List ℕ × List ℕ) × ℕ)
  have h := Tests.every (R := fun p b => b ∈ p.2) hi.fst (Tests.mem hj.snd hj.fst.snd)
  simp only [Finset.subset_iff, List.mem_toFinset]
  exact h.pre (hx.pair hy)

private theorem Tests.setEq {xs ys : A → List ℕ} (hx : Reads xs) (hy : Reads ys) :
    Tests (fun a => (xs a).toFinset = (ys a).toFinset) := by
  simpa only [le_antisymm_iff] using
    (Tests.subsets hx hy).conj (Tests.subsets hy hx)

private theorem Tests.shared {xs ys : A → List ℕ} (hx : Reads xs) (hy : Reads ys) :
    Tests (fun a => ∃ k, k ∈ xs a ∧ k ∈ ys a) := by
  have hi := readSelf (A := List ℕ × List ℕ)
  have hj := readSelf (A := (List ℕ × List ℕ) × ℕ)
  have h := Tests.every (R := fun p b => b ∉ p.2) hi.fst (Tests.mem hj.snd hj.fst.snd).neg
  simpa using h.neg.pre (hx.pair hy)

private abbrev Shop := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance

/-- Stage label, start, finish and required processors. -/
private abbrev Task := ℕ × ℕ × ℕ × List ℕ

/-- Job label, completion time, `C_j + y⁻`, `d_j + y⁺` and task table. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List Task

private abbrev Table := List Row

private def apart (t u : Task) : Prop :=
  t.2.2.1 ≤ t.2.1 ∨ u.2.2.1 ≤ u.2.1 ∨ t.2.2.1 ≤ u.2.1 ∨ u.2.2.1 ≤ t.2.1

private def localRule (t u : Task) : Prop :=
  t.1 ≠ u.1 → t.2.2.2.toFinset ≠ u.2.2.2.toFinset ∧ apart t u

private def remoteRule (t u : Task) : Prop :=
  (∃ k, k ∈ t.2.2.2 ∧ k ∈ u.2.2.2) → apart t u

private def rowRule (μ : List (List ℕ)) (ps : List ℕ) (r : Row) : Prop :=
  Align μ r.2.2.2.2 (fun m t => m.toFinset = t.2.2.2.toFinset) ∧
  Align ps r.2.2.2.2 (fun p t => t.2.1 + p = t.2.2.1) ∧
  Links (fun t u => u.1 < t.1) (0, 0, 0, []) r.2.2.2.2 ∧
  ∀ t ∈ r.2.2.2.2, t.2.2.1 ≤ r.2.1 ∧ ∀ u ∈ r.2.2.2.2, localRule t u

private def dueRule (y : ℕ × ℕ) (d : ℕ) (r : Row) : Prop :=
  r.2.1 + y.2 = r.2.2.1 ∧ d + y.1 = r.2.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2.1

private def accepts (i : Shop) (rs : Table) : Prop :=
  0 < i.1.length ∧ (∀ m ∈ i.1, ∀ k ∈ m, k < 2) ∧ 0 < i.2.1.length ∧
  Align i.2.1 rs (rowRule i.1) ∧ Align i.2.2.1 rs (dueRule i.2.2.2) ∧
  Links (fun r s => s.1 < r.1) (0, 0, 0, 0, []) rs ∧
  ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≠ s.1 → ∀ t ∈ r.2.2.2.2, ∀ u ∈ s.2.2.2.2, remoteRule t u

private theorem testApart : Tests (fun p : Task × Task => apart p.1 p.2) := by
  have t := (readSelf (A := Task × Task)).fst.snd
  have u := (readSelf (A := Task × Task)).snd.snd
  exact (t.snd.fst.le t.fst).disj ((u.snd.fst.le u.fst).disj
    ((t.snd.fst.le u.fst).disj (u.snd.fst.le t.fst)))

private theorem testLocal : Tests (fun p : Task × Task => localRule p.1 p.2) := by
  have t := (readSelf (A := Task × Task)).fst
  have u := (readSelf (A := Task × Task)).snd
  exact (t.fst.eq u.fst).neg.imp
    ((Tests.setEq t.snd.snd.snd u.snd.snd.snd).neg.conj testApart)

private theorem testRemote : Tests (fun p : Task × Task => remoteRule p.1 p.2) := by
  have t := (readSelf (A := Task × Task)).fst
  have u := (readSelf (A := Task × Task)).snd
  exact (Tests.shared t.snd.snd.snd u.snd.snd.snd).imp testApart

private theorem testRow :
    Tests (fun p : List (List ℕ) × List ℕ × Row => rowRule p.1 p.2.1 p.2.2) := by
  let D := List (List ℕ) × List ℕ × Row
  have x := readSelf (A := D)
  have ts := x.snd.snd.snd.snd.snd.snd
  have a := (readSelf (A := D × List ℕ × Task)).snd
  have b := (readSelf (A := D × ℕ × Task)).snd
  have c := readSelf (A := Task × Task)
  have d := readSelf (A := D × Task)
  have e := readSelf (A := (D × Task) × Task)
  unfold rowRule
  refine Tests.conj (Tests.align x.fst ts ?_) (Tests.conj (Tests.align x.snd.fst ts ?_)
    (Tests.conj (Tests.links ts _ ?_) (Tests.every ts ?_)))
  · exact Tests.setEq a.fst a.snd.snd.snd.snd
  · exact b.snd.snd.fst.add b.fst b.snd.snd.snd.fst
  · exact c.snd.fst.lt c.fst.fst
  · refine Tests.conj (d.snd.snd.snd.fst.le d.fst.snd.snd.snd.fst)
      (Tests.every d.fst.snd.snd.snd.snd.snd.snd ?_)
    exact testLocal.pre (e.fst.snd.pair e.snd)

private theorem testDue :
    Tests (fun p : (ℕ × ℕ) × ℕ × Row => dueRule p.1 p.2.1 p.2.2) := by
  have x := readSelf (A := (ℕ × ℕ) × ℕ × Row)
  have r := x.snd.snd
  unfold dueRule
  exact (r.snd.fst.add x.fst.snd r.snd.snd.fst).conj
    ((x.snd.fst.add x.fst.fst r.snd.snd.snd.fst).conj (r.snd.snd.fst.le r.snd.snd.snd.fst))

private theorem testCross : Tests (fun p : Row × Row => p.1.1 ≠ p.2.1 →
    ∀ t ∈ p.1.2.2.2.2, ∀ u ∈ p.2.2.2.2.2, remoteRule t u) := by
  have a := readSelf (A := Row × Row)
  have b := readSelf (A := (Row × Row) × Task)
  have c := readSelf (A := ((Row × Row) × Task) × Task)
  refine Tests.imp (a.fst.fst.eq a.snd.fst).neg (Tests.every a.fst.snd.snd.snd.snd ?_)
  refine Tests.every b.fst.snd.snd.snd.snd.snd ?_
  exact testRemote.pre (c.fst.snd.pair c.snd)

private theorem testAccepts : Tests (fun p : Shop × Table => accepts p.1 p.2) := by
  let D := Shop × Table
  have x := readSelf (A := D)
  have μ := x.fst.fst
  have js := x.fst.snd.fst
  have ds := x.fst.snd.snd.fst
  have a := readSelf (A := D × List ℕ)
  have b := readSelf (A := (D × List ℕ) × ℕ)
  have c := readSelf (A := D × List ℕ × Row)
  have g := readSelf (A := D × ℕ × Row)
  have d := readSelf (A := Row × Row)
  have e := readSelf (A := D × Row)
  have f := readSelf (A := (D × Row) × Row)
  unfold accepts
  refine Tests.conj μ.pos (Tests.conj (Tests.every μ ?_) (Tests.conj js.pos
    (Tests.conj (Tests.align js x.snd ?_) (Tests.conj (Tests.align ds x.snd ?_)
    (Tests.conj (Tests.links x.snd _ ?_) (Tests.every x.snd ?_))))))
  · refine Tests.every a.snd ?_
    exact b.snd.lt (readConst 2)
  · exact testRow.pre (c.fst.fst.fst.pair c.snd)
  · exact testDue.pre (g.fst.fst.snd.snd.snd.pair g.snd)
  · exact d.snd.fst.lt d.fst.fst
  · refine Tests.every e.fst.snd ?_
    exact testCross.pre (f.fst.snd.pair f.snd)

omit [BitstringEncoding A] [BitstringEncoding B] in
private theorem alignOfFn {n : ℕ} {xs : List A} {ys : Fin n → B} {R : A → B → Prop}
    (h : xs.length = n) :
    Align xs (List.ofFn ys) R ↔ ∀ j : Fin n, R (xs.get ⟨j, by omega⟩) (ys j) := by
  simp only [Align, List.length_ofFn, h, true_and]
  constructor
  · intro ha j
    have hj : j.val < (xs.zip (List.ofFn ys)).length := by simp [h]
    have he := ha _ (List.getElem_mem hj)
    simpa [List.getElem_zip] using he
  · intro ha p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp [h] at hj
    simpa [List.getElem_zip]
      using ha ⟨j, hj⟩

omit [BitstringEncoding A] in
private theorem expand {n : ℕ} {xs : List A} (h : xs.length = n) :
    ∃ f : Fin n → A, xs = List.ofFn f := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

omit [BitstringEncoding A] in
private theorem linksCons {R : A → A → Prop} {x z : A} {xs : List A} :
    Links R z (x :: xs) ↔ R x (xs.headD z) ∧ Links R z xs := by
  cases xs <;> simp [Links, Align]

omit [BitstringEncoding A] in
private theorem linksLabels {R : A → A → Prop} {z : A} {xs : List A}
    (label : A → ℕ) (hr : ∀ a b, R a b → label b < label a) (h : Links R z xs) :
    (xs.map label).Nodup ∧ ∀ a ∈ xs, label a < label (xs.headD z) ∨ a = xs.headD z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := linksCons.mp h
    obtain ⟨hd, ha⟩ := ih ht
    have hl (a) (ha' : a ∈ xs) : label a < label x := by
      rcases ha a ha' with hab | rfl
      · exact hab.trans (hr _ _ hx)
      · exact hr _ _ hx
    refine ⟨List.nodup_cons.mpr ⟨?_, hd⟩, ?_⟩
    · intro hm
      obtain ⟨a, ham, he⟩ := List.mem_map.mp hm
      exact (hl a ham).ne he
    · intro a ha'
      rcases List.mem_cons.mp ha' with rfl | hm
      · exact Or.inr rfl
      · exact Or.inl (hl _ hm)

omit [BitstringEncoding A] in
private theorem uniqueLabel {n : ℕ} {f : Fin n → A} {R : A → A → Prop} {z : A}
    (label : A → ℕ) (hr : ∀ a b, R a b → label b < label a) (h : Links R z (List.ofFn f)) :
    Function.Injective (fun i => label (f i)) := by
  have hd := (linksLabels label hr h).1
  rw [List.map_ofFn, List.nodup_ofFn] at hd
  exact hd

private theorem apartIff {a b c d : ℕ} :
    (b ≤ a ∨ d ≤ c ∨ b ≤ c ∨ d ≤ a) ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    have := @h (max a c)
    omega

private theorem stageUnique (μ : List (List ℕ)) :
    (μ.map List.toFinset).Nodup ↔ Function.Injective (fun j => (μ.get j).toFinset) := by
  have he : μ.map List.toFinset = List.ofFn (fun j => (μ.get j).toFinset) := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [he, List.nodup_ofFn]


private theorem jobAlign {i : Shop} {j : Job i} {t : Stage i → Task}
    (hl : (i.2.1.get j).length = i.1.length) :
    Align (i.2.1.get j) (List.ofFn t) (fun p u => u.2.1 + p = u.2.2.1) ↔
      ∀ s, (t s).2.1 + processingTime i j s = (t s).2.2.1 := by
  rw [alignOfFn hl]
  apply forall_congr'
  intro s
  have hs : s.val < i.2.1[j.val].length := by
    rw [← List.get_eq_getElem, hl]
    exact s.isLt
  simp only [processingTime, List.getD_eq_getElem?_getD, List.get_eq_getElem]
  rw [List.getElem?_eq_getElem hs, Option.getD_some]

private theorem getD_get {l : List ℕ} {k : ℕ} (h : k < l.length) :
    l.get ⟨k, h⟩ = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem sound {i : Shop} {rs : Table} (h : accepts i rs) :
    WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i := by
  obtain ⟨hμ, hk, hn, ha, hd, hb, hc⟩ := h
  obtain ⟨r, rfl⟩ := expand ha.1.symm
  have hr : ∀ j : Job i, rowRule i.1 (i.2.1.get j) (r j) := (alignOfFn rfl).mp ha
  have hdl : i.2.2.1.length = i.2.1.length := hd.1.trans (List.length_ofFn)
  have hdue := (alignOfFn hdl).mp hd
  have hlen (j : Job i) : (i.2.1.get j).length = i.1.length :=
    (hr j).2.1.1.trans (hr j).1.1.symm
  choose t ht using fun j : Job i => expand (hr j).1.1.symm
  have rules (j : Job i) := hr j
  unfold rowRule at rules
  have hrow (j : Job i) := rules j
  have rows (j : Job i) :
      (∀ s, (i.1.get s).toFinset = (t j s).2.2.2.toFinset) ∧
      (∀ s, (t j s).2.1 + processingTime i j s = (t j s).2.2.1) ∧
      Function.Injective (fun s => (t j s).1) ∧
      ∀ s, (t j s).2.2.1 ≤ (r j).2.1 ∧ ∀ u, localRule (t j s) (t j u) := by
    have hh := hrow j
    rw [ht j] at hh
    refine ⟨(alignOfFn rfl).mp hh.1, (jobAlign (hlen j)).mp hh.2.1,
      uniqueLabel Prod.fst (fun _ _ h => h) hh.2.2.1, fun s => ?_⟩
    have ht' := hh.2.2.2 _ (List.mem_ofFn.mpr ⟨s, rfl⟩)
    exact ⟨ht'.1, fun u => ht'.2 _ (List.mem_ofFn.mpr ⟨u, rfl⟩)⟩
  have localOk (j : Job i) (s u : Stage i) (hne : s ≠ u) :=
    (rows j).2.2.2 s |>.2 u (mt (fun h => (rows j).2.2.1 h) hne)
  refine ⟨⟨⟨List.ne_nil_of_length_pos hμ, hk, (stageUnique _).mpr ?_⟩,
    List.ne_nil_of_length_pos hn, ?_, hdl⟩, fun j s => (t j s).2.1, ⟨?_, ?_⟩, ?_⟩
  · intro s u he
    by_contra hne
    let j : Job i := ⟨0, hn⟩
    apply (localOk j s u hne).1
    exact ((rows j).1 s).symm.trans (he.trans ((rows j).1 u))
  · intro ps hp
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact hlen j
  · intro j s u hne
    rw [(rows j).2.1 s, (rows j).2.1 u]
    exact apartIff.mp (localOk j s u hne).2
  · rintro j s l u hne ⟨k, hks, hku⟩
    rw [(rows j).2.1 s, (rows l).2.1 u]
    apply apartIff.mp
    by_cases he : j = l
    · subst l
      exact (localOk j s u (fun h => hne (by rw [h]))).2
    have hi := uniqueLabel Prod.fst (fun a b (h : b.1 < a.1) => h) hb
    have hcross := hc _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _
      (List.mem_ofFn.mpr ⟨l, rfl⟩) (mt (fun h => hi h) he)
    rw [ht j, ht l] at hcross
    apply hcross _ (List.mem_ofFn.mpr ⟨s, rfl⟩) _ (List.mem_ofFn.mpr ⟨u, rfl⟩)
    refine ⟨k, ?_, ?_⟩
    · simpa only [← List.mem_toFinset, ← (rows j).1 s] using hks
    · simpa only [← List.mem_toFinset, ← (rows l).1 u] using hku
  · intro j
    have hC : completionTime (processingTime i) (fun j s => (t j s).2.1) j ≤ (r j).2.1 := by
      apply Finset.sup_le
      intro s _
      exact ((rows j).2.1 s).le.trans ((rows j).2.2.2 s).1
    have hj := hdue j
    rw [getD_get] at hj
    obtain ⟨h₁, h₂, h₃⟩ := hj
    have key : (r j).2.1 + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1 := by omega
    exact (Nat.add_le_add_right hC _).trans key

omit [BitstringEncoding A] in
private theorem linksOfFn {n : ℕ} {f : Fin n → A} {R : A → A → Prop} {z : A}
    (hnext : ∀ (j : Fin n) (h : j.val + 1 < n), R (f j) (f ⟨j.val + 1, h⟩))
    (hlast : ∀ j : Fin n, j.val + 1 = n → R (f j) z) : Links R z (List.ofFn f) := by
  induction n with
  | zero => simp [Links, Align]
  | succ n ih =>
    rw [List.ofFn_succ, linksCons]
    refine ⟨?_, ih (fun j h => hnext j.succ (by simp; omega))
      (fun j h => hlast j.succ (by simp; omega))⟩
    cases n with
    | zero => simpa using hlast 0 rfl
    | succ n =>
      rw [List.ofFn_succ]
      exact hnext 0 (by simp)


/-- The task table entry of job `j` in stage `s` under start times `σ`. -/
private def taskOf (i : Shop) (σ : Job i → Stage i → ℕ) (j : Job i) (s : Stage i) : Task :=
  (i.1.length - s.val, σ j s, σ j s + processingTime i j s, i.1.get s)

/-- The certificate of a schedule: labels, completion times, both sides of the lateness
inequality, and task tables. -/
private def cert (i : Shop) (σ : Job i → Stage i → ℕ) : Table :=
  List.ofFn fun j : Job i => (i.2.1.length - j.val, completionTime (processingTime i) σ j,
    completionTime (processingTime i) σ j + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1,
    List.ofFn (taskOf i σ j))

private theorem complete {i : Shop} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    (hσ : IsMPTOpenShopSchedule i.1 (processingTime i) σ)
    (hL : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) : accepts i (cert i σ) := by
  obtain ⟨⟨hne, hk, hnd⟩, hn, hlen, hd⟩ := hw
  have hC (j : Job i) (s : Stage i) :
      σ j s + processingTime i j s ≤ completionTime (processingTime i) σ j :=
    Finset.le_sup (f := fun s => σ j s + processingTime i j s) (Finset.mem_univ s)
  refine ⟨List.length_pos_of_ne_nil hne, hk, List.length_pos_of_ne_nil hn, ?_, ?_, ?_, ?_⟩
  · rw [cert, alignOfFn rfl]
    intro j
    refine ⟨(alignOfFn rfl).mpr fun s => rfl,
      (jobAlign (hlen _ (List.get_mem _ _))).mpr fun s => rfl, ?_, ?_⟩
    · refine linksOfFn (fun s h => ?_) (fun s h => ?_)
      · change i.1.length - (s.val + 1) < i.1.length - s.val
        omega
      · change 0 < i.1.length - s.val
        omega
    · intro t ht
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
      refine ⟨hC j s, fun u hu hl => ?_⟩
      obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hu
      have hs : s ≠ s' := fun h => hl (by rw [h])
      exact ⟨fun he => hs ((stageUnique _).mp hnd he), apartIff.mpr (hσ.1 j s s' hs)⟩
  · rw [cert, alignOfFn hd]
    intro j
    refine ⟨rfl, ?_, hL j⟩
    rw [getD_get]
  · refine linksOfFn (fun j h => ?_) (fun j h => ?_)
    · change i.2.1.length - (j.val + 1) < i.2.1.length - j.val
      omega
    · change 0 < i.2.1.length - j.val
      omega
  · intro r hr s hs hl t ht u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨s', rfl⟩ := List.mem_ofFn.mp hu
    rintro ⟨k, hk₁, hk₂⟩
    refine apartIff.mpr (hσ.2 j s l s' (fun h => hl ?_) ⟨k, hk₁, hk₂⟩)
    rw [(Prod.mk.inj h).1]

omit [BitstringEncoding A] [BitstringEncoding B] in
private theorem lenPair [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [length_delimit]

private theorem lenList {xs : List A} {c : ℕ} (h : ∀ a ∈ xs, (bitEncode a).length ≤ c) :
    (bitEncode xs).length ≤ xs.length * (2 * c + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sizeLe {v N : ℕ} (h : v ≤ N) : v.size ≤ N :=
  Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)

private theorem sizeDecode (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p


private theorem certLen {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ)
    (hL : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    (bitEncode (cert i σ)).length ≤ 120 * (x.length + 1) ^ 3 := by
  obtain ⟨Mp, r₁, hx₁, hM, hr₁⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨Up, r₂, hx₂, hU, hr₂⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hr₁
  obtain ⟨Dp, Yp, hx₃, hD, hY⟩ := decoded_pair_parts (a := i.2.2.1) (b := i.2.2.2) hr₂
  obtain ⟨Ap, Bp, hx₄, hA, hB⟩ := decoded_pair_parts (a := i.2.2.2.1) (b := i.2.2.2.2) hY
  have hx' : x.length = 2 * Mp.length + 1 + (2 * Up.length + 1 + (2 * Dp.length + 1 +
      (2 * Ap.length + 1 + Bp.length))) := by
    rw [hx₁, hx₂, hx₃, hx₄]
    simp [length_delimit]
  set N := x.length with hN
  have hn : i.2.1.length ≤ N := (decoded_list_length_le hU).trans (by omega)
  have hr : i.1.length ≤ N := (decoded_list_length_le hM).trans (by omega)
  have hμ (s : Stage i) : (bitEncode (i.1.get s)).length ≤ 3 * N + 2 := by
    have hsum := sum_le_of_decode (fun l : List ℕ => (bitEncode l).length / 3)
      (fun b a hb => Nat.div_le_of_le_mul (decoded_list_nat_encode_length_le hb)) hM
    have h := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun l : List ℕ => (bitEncode l).length / 3) (List.get_mem i.1 s))
    omega
  have hds : ∀ d ∈ i.2.2.1, d.size ≤ N := by
    have hsum := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun b a hb => by
      have h := sizeDecode b
      rw [natRead hb] at h
      omega) hD
    intro d hd
    have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) hd)
    omega
  have hdj (k : ℕ) : (i.2.2.1.getD k 0).size ≤ N := by
    rw [List.getD_eq_getElem?_getD]
    cases h : i.2.2.1[k]? with
    | none => simp
    | some d => simpa using hds d (List.mem_of_getElem? h)
  have hy₁ : i.2.2.2.1.size ≤ N := by
    have h := sizeDecode Ap
    rw [natRead hA] at h
    omega
  have hy₂ : i.2.2.2.2.size ≤ N := by
    have h := sizeDecode Bp
    rw [natRead hB] at h
    omega
  have hbig (j : Job i) {v : ℕ} (h : v ≤ i.2.2.1.getD j 0 + i.2.2.2.1 + i.2.2.2.2) :
      v.size ≤ N + 2 := by
    apply Nat.size_le.mpr
    have h₁ := Nat.size_le.mp (hdj j)
    have h₂ := Nat.size_le.mp hy₁
    have h₃ := Nat.size_le.mp hy₂
    rw [pow_succ, pow_succ]
    omega
  have hCj (j : Job i) : completionTime (processingTime i) σ j ≤ i.2.2.1.getD j 0 + i.2.2.2.1 :=
    by have := hL j; omega
  have htask (j : Job i) (s : Stage i) : (bitEncode (taskOf i σ j s)).length ≤ 9 * N + 13 := by
    have h₀ : σ j s + processingTime i j s ≤ completionTime (processingTime i) σ j :=
      Finset.le_sup (f := fun s => σ j s + processingTime i j s) (Finset.mem_univ s)
    have hc := hCj j
    have h₁ := sizeLe (v := i.1.length - s.val) (N := N) (by omega)
    have h₂ := hbig j (v := σ j s) (by omega)
    have h₃ := hbig j (v := σ j s + processingTime i j s) (by omega)
    have h₄ := hμ s
    simp only [taskOf, lenPair, BinaryNatEncoding.length_bitEncode]
    omega
  have hrow (j : Job i) : (bitEncode ((i.2.1.length - j.val,
      completionTime (processingTime i) σ j,
      completionTime (processingTime i) σ j + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1,
      List.ofFn (taskOf i σ j)) : Row)).length ≤ 8 * N + 16 + N * (18 * N + 27) := by
    have hl := lenList (xs := List.ofFn (taskOf i σ j)) (c := 9 * N + 13) (by
      intro t ht
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
      exact htask j s)
    rw [List.length_ofFn] at hl
    have hm : i.1.length * (2 * (9 * N + 13) + 1) ≤ N * (18 * N + 27) :=
      Nat.mul_le_mul hr (by omega)
    have hc := hL j
    have h₁ := sizeLe (v := i.2.1.length - j.val) (N := N) (by omega)
    have h₂ := hbig j (v := completionTime (processingTime i) σ j) (by omega)
    have h₃ := hbig j (v := completionTime (processingTime i) σ j + i.2.2.2.2) (by omega)
    have h₄ := hbig j (v := i.2.2.1.getD j 0 + i.2.2.2.1) (by omega)
    simp only [lenPair, BinaryNatEncoding.length_bitEncode]
    omega
  have ht := lenList (xs := cert i σ) (c := 8 * N + 16 + N * (18 * N + 27)) (by
    intro r hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
    exact hrow j)
  simp only [cert, List.length_ofFn] at ht
  have hm : i.2.1.length * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) ≤
      N * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) := Nat.mul_le_mul_right _ hn
  have hp : N * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) ≤ 120 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le N, Nat.zero_le (N * N), Nat.zero_le (N * N * N)]
  exact ht.trans (hm.trans hp)

private theorem polyIdBits : IsPolyTime (fun x : Bits => x) := by
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
    funext x
    induction x <;> simp_all [scan]
  rw [show (fun x : Bits => x) = id from rfl, ← h]
  exact polyScan _ _ _


/-- The raw test: the input decodes as an instance and a table, and the table is accepted. -/
private theorem rawVerifier : ∃ V : Bits → Bool, IsPolyTime V ∧ ∀ y,
    V y = true ↔ ∃ a : Shop × Table, bitDecode y = some a ∧ accepts a.1 a.2 := by
  obtain ⟨g, hg, eg⟩ := testAccepts
  have hl := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hd := polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod
    (polyDecodable_list polyDecodable_nat) (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)))
  have hd' := polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list polyDecodable_nat)))))))))
  have hp := polyDecodable_prod hd hd' _ polyIdBits
  refine ⟨_, combine Bool.and hg hp, fun y => ?_⟩
  cases hy : bitDecode (α := Shop × Table) y with
  | none => simp
  | some a => simp [eg y a hy]

private theorem polyVerifier {V : Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (fun q : Bits × Bits => V (delimit q.1 ++ q.2)) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hf := (polyPack ((polyField true false).comp hu) ((polyField false true).comp hu)).comp hV
  refine polyFromRaw hf fun q => ?_
  rcases q with ⟨x, w⟩
  change V (delimit (unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w))) = _
  simp [field_delimit, unframeBits_encode]


private theorem memNP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hV, eV⟩ := rawVerifier
  refine ⟨Polynomial.C 120 * (Polynomial.X + 1) ^ 3, _, polyVerifier hV, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) x with
  | none =>
    simp only [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, hx, Bool.false_eq_true,
      false_iff, not_exists, not_and]
    intro w _ hw
    obtain ⟨a, ha, -⟩ := (eV _).mp hw
    have h := (decode_pair_fields (a := a.1) (b := a.2) ha).1
    rw [firstFrame_delimit, hx] at h
    cases h
  | some i =>
    simp only [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, hL⟩
      refine ⟨bitEncode (cert i σ), certLen hx σ hL, (eV _).mpr ⟨(i, cert i σ), ?_, ?_⟩⟩
      · exact pairDecode hx (bitDecode_bitEncode _)
      · exact complete hw hσ hL
    · rintro ⟨w, -, hw⟩
      obtain ⟨a, ha, hacc⟩ := (eV _).mp hw
      have h := (decode_pair_fields (a := a.1) (b := a.2) ha).1
      rw [firstFrame_delimit, hx] at h
      cases Option.some.inj h
      exact sound hacc

end Helpers

/-- **`OMPT2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
