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

import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Two-processor multiprocessor-task open shop with maximum lateness

`multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP` proves that `OMPT2||L_max` belongs
to NP. The certificate is a table with one row per job: a label, the completion time `C_j`, the
two sides `C_j + y⁻` and `d_j + y⁺` of the lateness inequality, and a task table that lists, for
each stage, a label, the start time, the finish time and the required processors. The verifier
checks every sum in binary, compares the two sides, and checks that tasks of one job,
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

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem pre {P : B → Prop} {f : A → B} (h : Test P) (hf : Readable f) :
    Test (fun a => P (f a)) := by
  obtain ⟨_, hp, ep⟩ := hf
  obtain ⟨_, hq, eq⟩ := h
  exact ⟨_, hp.comp hq, fun x a hx => eq _ _ (ep x a hx)⟩

private def Align (xs : List A) (ys : List B) (R : A → B → Prop) : Prop :=
  xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, R p.1 p.2

private theorem testAlign {xs : A → List B} {ys : A → List C} (hx : Readable xs)
    (hy : Readable ys) {R : A → B → C → Prop}
    (hr : Test (fun p : A × B × C => R p.1 p.2.1 p.2.2)) :
    Test (fun a => Align (xs a) (ys a) (R a)) := by
  have h : Test (fun a => List.Forall₂ (R a) (xs a) (ys a)) :=
    BusRouting.Reads.zip (p := R) hx hy hr
  simpa only [Align, List.forall₂_iff_zip, Prod.forall] using h

private def Links (R : A → A → Prop) (z : A) (xs : List A) : Prop :=
  Align xs (xs ++ [z]).tail R

private theorem testLinks {xs : A → List B} (hx : Readable xs) (z : B)
    {R : B → B → Prop} (hr : Test (fun p : B × B => R p.1 p.2)) :
    Test (fun a => Links R z (xs a)) := by
  -- Append the sentinel before dropping the first frame, also for an empty table.
  have hs : Readable (fun a => xs a ++ [z]) := BusRouting.Reads.snoc hx (BusRouting.fixed z)
  refine testAlign (R := fun _ => R) hx ?_ (pre hr Readable.input.snd)
  obtain ⟨g, hg, eg⟩ := hs
  refine ⟨_, hg.comp polyAfterFrame, fun w a hw => ?_⟩
  obtain ⟨bs, he, hd⟩ := MaximumWeightConnectedSubgraph.frames_of_decode
    (C := xs a ++ [z]) (eg w a hw)
  simp only [Function.comp_apply, he]
  generalize xs a ++ [z] = l at hd ⊢
  cases hd with
  | nil => rfl
  | cons _ ht =>
    rw [List.map_cons, List.flatten_cons, afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem testSetEq {xs ys : A → List ℕ} (hx : Readable xs) (hy : Readable ys) :
    Test (fun a => (xs a).toFinset = (ys a).toFinset) := by
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  exact (Test.all hx (Test.mem Readable.input.snd hy.lift)).and
    (Test.all hy (Test.mem Readable.input.snd hx.lift))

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

private theorem testApart : Test (fun p : Task × Task => apart p.1 p.2) := by
  have t := (Readable.input (Γ := Task × Task)).fst.snd
  have u := (Readable.input (Γ := Task × Task)).snd.snd
  exact (Test.le t.snd.fst t.fst).or ((Test.le u.snd.fst u.fst).or
    ((Test.le t.snd.fst u.fst).or (Test.le u.snd.fst t.fst)))

private theorem testLocal : Test (fun p : Task × Task => localRule p.1 p.2) := by
  have t := (Readable.input (Γ := Task × Task)).fst
  have u := (Readable.input (Γ := Task × Task)).snd
  exact (Test.eq t.fst u.fst).not.imp
    ((testSetEq t.snd.snd.snd u.snd.snd.snd).not.and testApart)

private theorem testRemote : Test (fun p : Task × Task => remoteRule p.1 p.2) := by
  have t := (Readable.input (Γ := Task × Task)).fst
  have u := (Readable.input (Γ := Task × Task)).snd
  unfold remoteRule
  refine Test.imp (Test.ex t.snd.snd.snd ?_) testApart
  exact Test.mem Readable.input.snd u.snd.snd.snd.lift

private theorem testRow :
    Test (fun p : List (List ℕ) × List ℕ × Row => rowRule p.1 p.2.1 p.2.2) := by
  let D := List (List ℕ) × List ℕ × Row
  have x := Readable.input (Γ := D)
  have ts := x.snd.snd.snd.snd.snd.snd
  have a := (Readable.input (Γ := D × List ℕ × Task)).snd
  have b := (Readable.input (Γ := D × ℕ × Task)).snd
  have c := Readable.input (Γ := Task × Task)
  have d := Readable.input (Γ := D × Task)
  have e := Readable.input (Γ := (D × Task) × Task)
  unfold rowRule
  refine Test.and (testAlign x.fst ts ?_) (Test.and (testAlign x.snd.fst ts ?_)
    (Test.and (testLinks ts _ ?_) (Test.all ts ?_)))
  · exact testSetEq a.fst a.snd.snd.snd.snd
  · exact Test.eq (b.snd.snd.fst.add b.fst) b.snd.snd.snd.fst
  · exact Test.lt c.snd.fst c.fst.fst
  · refine Test.and (Test.le d.snd.snd.snd.fst d.fst.snd.snd.snd.fst)
      (Test.all d.fst.snd.snd.snd.snd.snd.snd ?_)
    exact pre testLocal (e.fst.snd.pair e.snd)

private theorem testDue :
    Test (fun p : (ℕ × ℕ) × ℕ × Row => dueRule p.1 p.2.1 p.2.2) := by
  have x := Readable.input (Γ := (ℕ × ℕ) × ℕ × Row)
  have r := x.snd.snd
  unfold dueRule
  exact (Test.eq (r.snd.fst.add x.fst.snd) r.snd.snd.fst).and
    ((Test.eq (x.snd.fst.add x.fst.fst) r.snd.snd.snd.fst).and
      (Test.le r.snd.snd.fst r.snd.snd.snd.fst))

private theorem testCross : Test (fun p : Row × Row => p.1.1 ≠ p.2.1 →
    ∀ t ∈ p.1.2.2.2.2, ∀ u ∈ p.2.2.2.2.2, remoteRule t u) := by
  have a := Readable.input (Γ := Row × Row)
  have b := Readable.input (Γ := (Row × Row) × Task)
  have c := Readable.input (Γ := ((Row × Row) × Task) × Task)
  refine Test.imp (Test.eq a.fst.fst a.snd.fst).not (Test.all a.fst.snd.snd.snd.snd ?_)
  refine Test.all b.fst.snd.snd.snd.snd.snd ?_
  exact pre testRemote (c.fst.snd.pair c.snd)

private theorem testAccepts : Test (fun p : Shop × Table => accepts p.1 p.2) := by
  let D := Shop × Table
  have x := Readable.input (Γ := D)
  have μ := x.fst.fst
  have js := x.fst.snd.fst
  have ds := x.fst.snd.snd.fst
  have a := Readable.input (Γ := D × List ℕ)
  have b := Readable.input (Γ := (D × List ℕ) × ℕ)
  have c := Readable.input (Γ := D × List ℕ × Row)
  have g := Readable.input (Γ := D × ℕ × Row)
  have d := Readable.input (Γ := Row × Row)
  have e := Readable.input (Γ := D × Row)
  have f := Readable.input (Γ := (D × Row) × Row)
  unfold accepts
  refine Test.and (Test.lt (.const 0) μ.len) (Test.and (Test.all μ ?_)
    (Test.and (Test.lt (.const 0) js.len)
    (Test.and (testAlign js x.snd ?_) (Test.and (testAlign ds x.snd ?_)
    (Test.and (testLinks x.snd _ ?_) (Test.all x.snd ?_))))))
  · refine Test.all a.snd ?_
    exact Test.lt b.snd (.const 2)
  · exact pre testRow (c.fst.fst.fst.pair c.snd)
  · exact pre testDue (g.fst.fst.snd.snd.snd.pair g.snd)
  · exact Test.lt d.snd.fst d.fst.fst
  · refine Test.all e.fst.snd ?_
    exact pre testCross (f.fst.snd.pair f.snd)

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
      have h := size_decodeNat_le b
      rw [Option.some.inj hb] at h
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
    have h := size_decodeNat_le Ap
    rw [Option.some.inj hA] at h
    omega
  have hy₂ : i.2.2.2.2.size ≤ N := by
    have h := size_decodeNat_le Bp
    rw [Option.some.inj hB] at h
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
    have h₁ := (size_le_self (i.1.length - s.val)).trans ((Nat.sub_le _ _).trans hr)
    have h₂ := hbig j (v := σ j s) (by omega)
    have h₃ := hbig j (v := σ j s + processingTime i j s) (by omega)
    have h₄ := hμ s
    simp only [taskOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrow (j : Job i) : (bitEncode ((i.2.1.length - j.val,
      completionTime (processingTime i) σ j,
      completionTime (processingTime i) σ j + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1,
      List.ofFn (taskOf i σ j)) : Row)).length ≤ 8 * N + 16 + N * (18 * N + 27) := by
    have hl := length_bitEncode_list_le (l := List.ofFn (taskOf i σ j)) (m := 9 * N + 13) (by
      intro t ht
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
      exact htask j s)
    rw [List.length_ofFn] at hl
    have hm : i.1.length * (2 * (9 * N + 13) + 1) ≤ N * (18 * N + 27) :=
      Nat.mul_le_mul hr (by omega)
    have hc := hL j
    have h₁ := (size_le_self (i.2.1.length - j.val)).trans ((Nat.sub_le _ _).trans hn)
    have h₂ := hbig j (v := completionTime (processingTime i) σ j) (by omega)
    have h₃ := hbig j (v := completionTime (processingTime i) σ j + i.2.2.2.2) (by omega)
    have h₄ := hbig j (v := i.2.2.1.getD j 0 + i.2.2.2.1) (by omega)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have ht := length_bitEncode_list_le (l := cert i σ)
    (m := 8 * N + 16 + N * (18 * N + 27)) (by
      intro r hr'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
      exact hrow j)
  simp only [cert, List.length_ofFn] at ht
  have hm : i.2.1.length * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) ≤
      N * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) := Nat.mul_le_mul_right _ hn
  have hp : N * (2 * (8 * N + 16 + N * (18 * N + 27)) + 1) ≤ 120 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le N, Nat.zero_le (N * N), Nat.zero_le (N * N * N)]
  exact ht.trans (hm.trans hp)

private theorem memNP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hi : PolyDecodable Shop := polyDecodable_prod hm (polyDecodable_prod hm
    (polyDecodable_prod hl (polyDecodable_prod hn hn)))
  have ht : PolyDecodable Task := polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn hl))
  have hc : PolyDecodable Table := polyDecodable_list (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list ht)))))
  refine DecodedInputTests.mem_NP_of_checks (check := accepts)
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i)
    hi hc (Polynomial.C 120 * (Polynomial.X + 1) ^ 3) (fun x => ?_) testAccepts
    (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := Shop) x <;>
      simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, hx]
  · rintro x i hx ⟨hw, σ, hσ, hL⟩
    exact ⟨cert i σ, complete hw hσ hL, by simpa using certLen hx σ hL⟩

end Helpers

/-- **`OMPT2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
