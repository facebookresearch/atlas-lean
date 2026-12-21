/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two processors, unit jobs in chains and weighted completion time

The witness gives start times and individual weighted costs in job order. Checking products
locally lets us sum the costs with the target field of the PARTITION reduction. Each cost in a
yes-witness fits in the bit budget of the threshold, up to one bit for normalisation.

A third list supplies the indices for loops over jobs. It includes zero and, below the job
count, is closed under successor. No loop runs for a number of steps given in binary.
-/

noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TwoProcessorTreePrecedenceCompletionTime (TwoProcessorTreePrecedenceCompletionTimeInstance
  TwoProcessorTreePrecedenceCompletionTimeFeasible Task toParent Prec ImmediatePredecessor
  IsInTree IsOutTree)
open SchedulingToMinimizeWeightedCompletionTime (running taskLength weight weightedCompletionTime)

private abbrev Bits := List Bool
private abbrev Input := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Witness := List ℕ × List ℕ × List ℕ

/-! ### Polynomial-time expressions on raw frames -/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- A field need not be canonical: only its decoded value matters. -/
private structure Field (f : A → B) where
  run : Bits → Bits
  time : IsPolyTime run
  spec : ∀ {w a}, bitDecode w = some a → bitDecode (run w) = some (f a)

private structure Gate (P : A → Prop) where
  run : Bits → Bool
  time : IsPolyTime run
  spec : ∀ {w a}, bitDecode w = some a → (run w = true ↔ P a)

private def inputField : Field (fun x : A => x) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun h => h⟩

private def number (n : ℕ) : Field (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode n⟩

private def Field.pre {f : B → C} {g : A → B} (v : Field f) (u : Field g) :
    Field (fun a => f (g a)) :=
  ⟨_, u.time.comp v.time, fun h => v.spec (u.spec h)⟩

private def Field.l {f : A → B × C} (u : Field f) : Field (fun a => (f a).1) :=
  ⟨_, u.time.comp polyFirstFrame, fun h => (decode_pair_fields (u.spec h)).1⟩

private def Field.r {f : A → B × C} (u : Field f) : Field (fun a => (f a).2) :=
  ⟨_, u.time.comp polyAfterFrame, fun h => (decode_pair_fields (u.spec h)).2⟩

private def Field.outer {f : A → B} (u : Field f) : Field (fun z : A × C => f z.1) :=
  u.pre inputField.l

private theorem Field.val {f : A → ℕ} (u : Field f) {w : Bits} {a : A}
    (h : bitDecode w = some a) : decodeNat (u.run w) = f a := Option.some.inj (u.spec h)

variable {f g : A → ℕ} {xs : A → List B} {P Q : A → Prop}

private def Field.next (u : Field f) : Field (fun a => f a + 1) := by
  let one : Field (fun _ : A => 1) := number 1
  refine ⟨_, polyEncodeAdd u.time one.time, fun {w a} h => ?_⟩
  rw [u.val h, one.val h]
  exact bitDecode_bitEncode _

private def Field.times (u : Field f) (v : Field g) : Field (fun a => f a * g a) := by
  refine ⟨_, polyEncodeMul u.time v.time, fun {w a} h => ?_⟩
  rw [u.val h, v.val h]
  exact bitDecode_bitEncode _

private def Field.same (u : Field f) (v : Field g) : Gate (fun a => f a = g a) :=
  ⟨_, polyNatEq u.time v.time, fun h => by rw [decide_eq_true_eq, u.val h, v.val h]⟩

private def Field.before (u : Field f) (v : Field g) : Gate (fun a => f a < g a) :=
  ⟨_, polyNatLt u.time v.time, fun h => by rw [decide_eq_true_eq, u.val h, v.val h]⟩

private def Field.inBounds (u : Field f) (v : Field xs) : Gate (fun a => f a < (xs a).length) :=
  ⟨_, polyFrameLt u.time v.time, fun h => by
    rw [frameLt_decode (v.spec h), decide_eq_true_eq, u.val h]⟩

private def Field.count (v : Field xs) (u : Field f) : Gate (fun a => (xs a).length = f a) :=
  ⟨_, polyFrameCountEq u.time v.time, fun h => by
    rw [frameCountEq_decode (v.spec h), decide_eq_true_eq, u.val h]⟩

private def Field.entry (v : Field xs) (u : Field f) (d : B) :
    Field (fun a => (xs a).getD (f a) d) := by
  refine ⟨_, polyIte (u.inBounds v).time (polyFrameAt u.time v.time) (polyConst (bitEncode d)),
    fun {w a} h => ?_⟩
  split
  · next hlt =>
      have hj := (u.inBounds v).spec h |>.mp hlt
      rw [← u.val h] at hj ⊢
      rw [List.getD_eq_getElem _ _ hj]
      exact frameAt_decode (v.spec h) hj
  · next hn =>
      rw [List.getD_eq_default _ _ (le_of_not_gt (mt ((u.inBounds v).spec h).mpr hn))]
      exact bitDecode_bitEncode _

private def Field.bill {costs : A → List ℕ} (v : Field costs) : Field (fun a => (costs a).sum) := by
  refine ⟨_, v.time.comp (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    polyFirstFrame), fun {w a} h => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Partition.reduceToSubsetSum, v.spec h]
  simp only [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private def Gate.conj (p : Gate P) (q : Gate Q) : Gate (fun a => P a ∧ Q a) :=
  ⟨_, combine Bool.and p.time q.time, fun h => by rw [Bool.and_eq_true, p.spec h, q.spec h]⟩

private def Gate.deny (p : Gate P) : Gate (fun a => ¬P a) :=
  ⟨_, polyNotB p.time, fun h => by simp [← p.spec h]⟩

private def Gate.ifThen (p : Gate P) (q : Gate Q) : Gate (fun a => P a → Q a) :=
  ⟨_, combine Bool.or p.deny.time q.time, fun h => by
    rw [Bool.or_eq_true, p.deny.spec h, q.spec h, imp_iff_not_or]⟩

private theorem packed {w b : Bits} {a : A} {y : B} (ha : bitDecode w = some a)
    (hy : bitDecode b = some y) : bitDecode (delimit w ++ b) = some (a, y) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, ha, hy]

private def Field.every (v : Field xs) {R : A → B → Prop}
    (p : Gate (fun z : A × B => R z.1 z.2)) : Gate (fun a => ∀ y ∈ xs a, R a y) := by
  classical
  let body := fun w b => p.run (delimit w ++ b)
  refine ⟨_, polyAllF (P := body) ((polyPack polyFirstFrame polyAfterFrame).comp p.time)
    Cslib.Complexity.isPolyTime_id v.time, fun {w a} h => ?_⟩
  have e (b y) (hb : bitDecode b = some y) : body w b = decide (R a y) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact p.spec (packed h hb)
  rw [id_eq, allF_decode (v.spec h) e, List.all_eq_true]
  simp only [decide_eq_true_eq]

private def Field.someEntry (v : Field xs) {R : A → B → Prop}
    (p : Gate (fun z : A × B => R z.1 z.2)) : Gate (fun a => ∃ y ∈ xs a, R a y) := by
  let bad := (v.every (R := fun a y => ¬R a y) p.deny).deny
  exact ⟨_, bad.time, fun h => by rw [bad.spec h]; simp⟩

end

/-! ### Local checks -/

private def sweep (i : Input) (w : Witness) (P : ℕ → Prop) : Prop :=
  ∀ a ∈ w.1, a < i.2.1.length → P a

private def direct (i : Input) (w : Witness) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2.2.2 ∧ sweep i w fun j => ¬((a, j) ∈ i.2.2.2 ∧ (j, b) ∈ i.2.2.2)

private def constraints (i : Input) (w : Witness) (a b c : ℕ) : Prop :=
  let t := fun j => w.2.1.getD j 0
  ((a, b) ∈ i.2.2.2 → (b, c) ∈ i.2.2.2 → (a, c) ∈ i.2.2.2) ∧
    (direct i w a b → direct i w a c → b = c) ∧
    (direct i w b a → direct i w c a → b = c) ∧
    (t a = t b → t a = t c → a ≠ b → a ≠ c → b = c)

private def admissible (i : Input) (w : Witness) : Prop :=
  i.1 = 2 ∧ (∀ p ∈ i.2.1, p.1 = 1) ∧
    (∀ e ∈ i.2.2.2, e.1 < i.2.1.length ∧ e.2 < i.2.1.length) ∧
    (∃ j ∈ w.1, j = 0) ∧
    (∃ j ∈ w.1, i.2.1.length = j ∧ w.2.2.length = j) ∧
    ¬i.2.2.1 < w.2.2.sum ∧
    sweep i w fun a =>
      (∃ j ∈ w.1, j = a + 1) ∧
      w.2.2.getD a 0 = (w.2.1.getD a 0 + 1) * (i.2.1.getD a (0, 0)).2 ∧
      sweep i w fun b =>
        ((a, b) ∈ i.2.2.2 → w.2.1.getD a 0 < w.2.1.getD b 0) ∧
        sweep i w fun c => constraints i w a b c

section

variable {A : Type} [BitstringEncoding A] {i : A → Input} {w : A → Witness} {a b c : A → ℕ}

private def sweepGate (u : Field i) (v : Field w) {P : A → ℕ → Prop}
    (body : Gate (fun z : A × ℕ => P z.1 z.2)) : Gate (fun x => sweep (i x) (w x) (P x)) :=
  v.l.every (R := fun x j => j < (i x).2.1.length → P x j)
    ((inputField.r.inBounds u.r.l.outer).ifThen body)

private def linked (u : Field i) (s : Field a) (t : Field b) :
    Gate (fun x => (a x, b x) ∈ (i x).2.2.2) := by
  let hit := u.r.r.r.someEntry (R := fun x e => a x = e.1 ∧ b x = e.2)
    ((s.outer.same inputField.r.l).conj (t.outer.same inputField.r.r))
  refine ⟨_, hit.time, fun {r x} h => ?_⟩
  rw [hit.spec h]
  exact ⟨fun ⟨⟨_, _⟩, he, rfl, rfl⟩ => he, fun he => ⟨_, he, rfl, rfl⟩⟩

private def directGate (u : Field i) (v : Field w) (s : Field a) (t : Field b) :
    Gate (fun x => direct (i x) (w x) (a x) (b x)) := by
  unfold direct
  refine (linked u s t).conj (sweepGate u v ?_)
  exact ((linked u.outer s.outer inputField.r).conj (linked u.outer inputField.r t.outer)).deny

private def constraintsGate (u : Field i) (v : Field w) (s : Field a) (t : Field b) (r : Field c) :
    Gate (fun x => constraints (i x) (w x) (a x) (b x) (c x)) := by
  let start := v.r.l
  let sa := start.entry s 0
  unfold constraints
  refine ((linked u s t).ifThen ((linked u t r).ifThen (linked u s r))).conj ?_
  refine ((directGate u v s t).ifThen ((directGate u v s r).ifThen (t.same r))).conj ?_
  refine ((directGate u v t s).ifThen ((directGate u v r s).ifThen (t.same r))).conj ?_
  exact (sa.same (start.entry t 0)).ifThen ((sa.same (start.entry r 0)).ifThen
    ((s.same t).deny.ifThen ((s.same r).deny.ifThen (t.same r))))

private def circuit : Gate (fun x : Input × Witness => admissible x.1 x.2) := by
  let u : Field (fun x : Input × Witness => x.1) := inputField.l
  let v : Field (fun x : Input × Witness => x.2) := inputField.r
  unfold admissible
  refine (u.l.same (number 2)).conj ((u.r.l.every ?_).conj ((u.r.r.r.every ?_).conj ?_))
  · exact inputField.r.l.same (number 1)
  · exact (inputField.r.l.inBounds u.r.l.outer).conj (inputField.r.r.inBounds u.r.l.outer)
  refine (v.l.someEntry ?_).conj ((v.l.someEntry ?_).conj
    ((u.r.r.l.before v.r.r.bill).deny.conj (sweepGate u v ?_)))
  · exact inputField.r.same (number 0)
  · exact (u.r.l.outer.count inputField.r).conj (v.r.r.outer.count inputField.r)
  refine (v.l.outer.someEntry ?_).conj (Gate.conj ?_ (sweepGate u.outer v.outer ?_))
  · exact inputField.r.same inputField.l.r.next
  · exact (v.r.r.outer.entry inputField.r 0).same
      ((v.r.l.outer.entry inputField.r 0).next.times (u.r.l.outer.entry inputField.r (0, 0)).r)
  · refine ((linked u.outer.outer inputField.l.r inputField.r).ifThen ?_).conj
      (sweepGate u.outer.outer v.outer.outer ?_)
    · exact (v.r.l.outer.outer.entry inputField.l.r 0).before
        (v.r.l.outer.outer.entry inputField.r 0)
    · exact constraintsGate u.outer.outer.outer v.outer.outer.outer inputField.l.l.r
        inputField.l.r inputField.r

end

/-! ### Relating the checks to schedules -/

private def seats {i : Input} (s : Task i → ℕ) : Prop :=
  ∀ a b c, s a = s b → s a = s c → a ≠ b → a ≠ c → b = c

private theorem unitLength {i : Input} (h : ∀ p ∈ i.2.1, p.1 = 1) (a : Task i) :
    taskLength (toParent i) a = 1 := h _ (List.get_mem _ a)

private theorem seats_iff {i : Input} (h : ∀ p ∈ i.2.1, p.1 = 1) (s : Task i → ℕ) :
    seats (i := i) s ↔ ∀ u, (running (toParent i) s u).card ≤ 2 := by
  have run (u : ℕ) (a : Task i) : a ∈ running (toParent i) s u ↔ s a = u := by
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unitLength h]
    omega
  constructor
  · intro hs u
    by_contra! hf
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hf
    rw [run] at ha hb hc
    exact hbc (hs a b c (ha.trans hb.symm) (ha.trans hc.symm) hab hac)
  · intro hr a b c hab hac nab nac
    by_contra nbc
    exact (hr (s a)).not_gt (Finset.two_lt_card_iff.mpr ⟨a, b, c, (run _ _).mpr rfl,
      (run _ _).mpr hab.symm, (run _ _).mpr hac.symm, nab, nac, nbc⟩)

private theorem direct_iff {i : Input} {w : Witness} (cover : ∀ x : Task i, x.val ∈ w.1)
    (a b : Task i) : direct i w a.val b.val ↔ ImmediatePredecessor i a b := by
  apply and_congr_right
  intro _
  exact ⟨fun h c => h _ (cover c) c.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

private def charge (i : Input) (s : Task i → ℕ) (a : Task i) : ℕ :=
  (s a + 1) * weight (toParent i) a

private theorem enough {i : Input} {w : Witness} (h : admissible i w) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨hm, hp, he, ⟨_, hz, rfl⟩, ⟨_, _, hn, hd⟩, hk, jobs⟩ := h
  have cover (x : Task i) : x.val ∈ w.1 := by
    obtain ⟨x, hx⟩ := x
    change x ∈ w.1
    induction x with
    | zero => exact hz
    | succ x ih =>
      have hx' : x < i.2.1.length := Nat.lt_of_succ_lt hx
      obtain ⟨_, hj, rfl⟩ := (jobs x (ih hx') hx').1
      exact hj
  let s := fun a : Task i => w.2.1.getD a.val 0
  have row (a : Task i) := jobs _ (cover a) a.isLt
  have pair (a b : Task i) := (row a).2.2 _ (cover b) b.isLt
  have prec (a b : Task i) (h : Prec i a b) : s a < s b := (pair a b).1 h
  have three (a b c : Task i) := (pair a b).2 _ (cover c) c.isLt
  have strict : IsStrictOrder (Task i) (Prec i) := {
    irrefl a e := lt_irrefl _ (prec a a e)
    trans a b c := (three a b c).1 }
  have left : IsInTree i := fun a b c ab ac => Fin.ext ((three a b c).2.1
    ((direct_iff cover a b).mpr ab) ((direct_iff cover a c).mpr ac))
  have right : IsOutTree i := fun a b c ba ca => Fin.ext ((three a b c).2.2.1
    ((direct_iff cover b a).mpr ba) ((direct_iff cover c a).mpr ca))
  have capacity : seats (i := i) s := fun a b c h₁ h₂ h₃ h₄ =>
    Fin.ext ((three a b c).2.2.2 h₁ h₂ (mt Fin.ext h₃) (mt Fin.ext h₄))
  refine ⟨⟨hm, hp, he, strict, left, right⟩, s, ?_, ?_, ?_⟩
  · rw [hm]
    exact (seats_iff hp s).mp capacity
  · intro a b e
    rw [unitLength hp]
    exact prec a b e
  · have costs : List.ofFn (charge i s) = w.2.2 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hn, hd]
      intro j hj _
      rw [List.length_ofFn] at hj
      have eq := (row ⟨j, hj⟩).2.1
      dsimp only at eq
      rw [List.getD_eq_getElem _ _ (by rwa [hd, ← hn]), List.getD_eq_getElem i.2.1 _ hj] at eq
      rw [List.getElem_ofFn]
      exact eq.symm
    rw [← costs, Fin.sum_ofFn] at hk
    simpa only [weightedCompletionTime, unitLength hp, charge] using le_of_not_gt hk

/-- Rank the distinct occupied slots, not the jobs: simultaneous starts stay simultaneous. -/
private theorem compact {i : Input} (wf : WellFormed i)
    (feas : TwoProcessorTreePrecedenceCompletionTimeFeasible i) :
    ∃ s : Task i → ℕ, (∀ a, s a < i.2.1.length) ∧ seats (i := i) s ∧
      (∀ a b, Prec i a b → s a < s b) ∧ ∑ a, charge i s a ≤ i.2.2.1 := by
  obtain ⟨t, hr, ht, hk⟩ := feas
  rw [wf.1] at hr
  have cap := (seats_iff wf.2.1 t).mpr hr
  let occupied := Finset.univ.image t
  let prior := fun a => occupied.filter (· < t a)
  let s := fun a => (prior a).card
  have self (a) : t a ∈ occupied := Finset.mem_image_of_mem t (Finset.mem_univ a)
  have smaller (a b) (h : t a < t b) : s a < s b := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp_right fun k => k.trans h)
    · have := sub (Finset.mem_filter.mpr ⟨self a, h⟩)
      exact (lt_irrefl _ (Finset.mem_filter.mp this).2)
  have reflect (a b) (h : s a = s b) : t a = t b :=
    le_antisymm (le_of_not_gt fun k => h.symm.not_lt (smaller b a k))
      (le_of_not_gt fun k => h.not_lt (smaller a b k))
  refine ⟨s, ?_, fun a b c ab ac => cap a b c (reflect a b ab) (reflect a c ac), ?_, ?_⟩
  · intro a
    have hs : prior a ⊂ occupied := by
      refine ⟨Finset.filter_subset _ _, fun sub => ?_⟩
      exact (lt_irrefl _ (Finset.mem_filter.mp (sub (self a))).2)
    simpa [TwoProcessorTreePrecedenceCompletionTime.Task, s] using
      (Finset.card_lt_card hs).trans_le Finset.card_image_le
  · intro a b e
    apply smaller
    simpa only [unitLength wf.2.1, Nat.succ_le_iff] using ht a b e
  · apply le_trans _ hk
    refine Finset.sum_le_sum fun a _ => ?_
    have sub : prior a ⊆ Finset.range (t a) := fun x h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    have hs : s a ≤ t a := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
    rw [unitLength wf.2.1]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hs 1)

private def table (i : Input) (s : Task i → ℕ) : Witness :=
  (List.range (i.2.1.length + 1), List.ofFn s, List.ofFn (charge i s))

private theorem table_ok {i : Input} (wf : WellFormed i) {s : Task i → ℕ}
    (cap : seats (i := i) s) (order : ∀ a b, Prec i a b → s a < s b)
    (budget : ∑ a, charge i s a ≤ i.2.2.1) : admissible i (table i s) := by
  obtain ⟨hm, hp, he, rel, hin, hout⟩ := wf
  have cover (x : Task i) : x.val ∈ (table i s).1 := List.mem_range.mpr (by omega)
  have lookup (a : Task i) : (table i s).2.1.getD a.val 0 = s a := by
    simp [table]
  refine ⟨hm, hp, he, ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩,
    ⟨_, List.mem_range.mpr (Nat.lt_succ_self _), rfl, List.length_ofFn⟩, ?_, ?_⟩
  · simpa only [table, Fin.sum_ofFn] using budget.not_gt
  intro j _ hj
  let a : Task i := ⟨j, hj⟩
  refine ⟨⟨j + 1, List.mem_range.mpr (Nat.succ_lt_succ hj), rfl⟩, ?_, ?_⟩
  · change (List.ofFn (charge i s)).getD j 0 = ((table i s).2.1.getD a.val 0 + 1) * _
    rw [lookup a, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ hj]
    rfl
  intro k _ hk
  let b : Task i := ⟨k, hk⟩
  refine ⟨fun e => ?_, ?_⟩
  · exact (lookup a).trans_lt ((order a b e).trans_eq (lookup b).symm)
  intro l _ hl
  let c : Task i := ⟨l, hl⟩
  refine ⟨rel.trans a b c, fun ab ac => ?_, fun ba ca => ?_, ?_⟩
  · exact congrArg Fin.val
      (hin a b c ((direct_iff cover a b).mp ab) ((direct_iff cover a c).mp ac))
  · exact congrArg Fin.val
      (hout a b c ((direct_iff cover b a).mp ba) ((direct_iff cover c a).mp ca))
  · intro ab ac nab nac
    exact congrArg Fin.val (cap a b c ((lookup a).symm.trans (ab.trans (lookup b)))
      ((lookup a).symm.trans (ac.trans (lookup c))) (fun h => nab (congrArg Fin.val h))
      (fun h => nac (congrArg Fin.val h)))

private theorem table_size {i : Input} {x : Bits} (hx : bitDecode x = some i) {s : Task i → ℕ}
    (hs : ∀ a, s a < i.2.1.length) (budget : ∑ a, charge i s a ≤ i.2.2.1) :
    (bitEncode (table i s)).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hn := decoded_middle_list_length_le hx
  have hk : i.2.2.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
    obtain ⟨q, t, rfl, _, ht⟩ := decoded_pair_parts hr
    obtain ⟨b, u, rfl, hb, _⟩ := decoded_pair_parts ht
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hb] at h
    refine h.trans ?_
    simp only [List.length_append, length_delimit]
    omega
  have ids := bounded_nat_list_encode_length_le (List.range (i.2.1.length + 1))
    (x.length + 1) (by simp [hn]) fun _ h => (List.mem_range.mp h).trans_le (Nat.succ_le_succ hn)
  have starts := bounded_nat_list_encode_length_le (List.ofFn s) x.length (by simpa using hn)
    fun _ h => by obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h; exact (hs a).trans_le hn
  have costs := list_nat_encode_length_le (List.ofFn (charge i s)) (x.length + 1) fun _ h => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    have single : charge i s a ≤ ∑ j, charge i s j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (charge i s j)) (Finset.mem_univ a)
    exact (Nat.size_le_size (single.trans budget)).trans hk
  change (delimit (bitEncode (List.range (i.2.1.length + 1))) ++
    (delimit (bitEncode (List.ofFn s)) ++ bitEncode (List.ofFn (charge i s)))).length ≤ _
  rw [List.length_ofFn] at costs
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### Guard both decoders before testing the instance and certificate -/

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := Input) z.1).isSome && (bitDecode (α := Witness) z.2).isSome &&
    circuit.run (delimit z.1 ++ z.2)

private theorem polynomial : IsPolyTime verify := by
  have n := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod n n)
  have vals := polyDecodable_list n
  have di : PolyDecodable Input := polyDecodable_prod n
    (polyDecodable_prod pairs (polyDecodable_prod n pairs))
  have dw : PolyDecodable Witness := polyDecodable_prod vals (polyDecodable_prod vals vals)
  have decode : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp decode
  have right := polyAfterFrame.comp decode
  refine polyFromRaw (combine Bool.and (combine Bool.and (di _ left) (dw _ right))
    ((polyPack left right).comp circuit.time)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1;
chains|∑wᵢCᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem twoProcessorUnitChainsWeightedCompletion_mem_NP :
    twoProcessorUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polynomial, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorUnitChainsWeightedCompletionDec, hx, verify]
  | some i =>
    simp only [twoProcessorUnitChainsWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨wf, feas⟩
      obtain ⟨s, hs, cap, order, budget⟩ := compact wf feas
      refine ⟨bitEncode (table i s), ?_, ?_⟩
      · simpa using table_size hx hs budget
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (circuit.spec (packed hx (bitDecode_bitEncode _))).mpr (table_ok wf cap order budget)
    · rintro ⟨w, _, accept⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verify, hw] at accept
      | some cert =>
        have test := (Bool.and_eq_true_iff.mp accept).2
        exact enough (w := cert) ((circuit.spec (packed hx hw)).mp test)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion
