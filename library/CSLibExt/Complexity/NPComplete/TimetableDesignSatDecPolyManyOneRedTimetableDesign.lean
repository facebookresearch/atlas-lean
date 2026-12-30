/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TimetableDesignDefs

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to TIMETABLE DESIGN

`satDec_polyManyOneRed_timetableDesign` composes the reduction to 3-colorability with a
polynomial-time construction of a timetable. Each vertex has a cycle of tasks for each of its
three possible colors. The available periods propagate each choice around its cycle. A
vertex worker forces at least one color to be chosen, and an edge worker for each color
prevents adjacent vertices from both choosing it. The reduction tabulates the availability
lists and the requirement matrix in their canonical bit encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Var (m : ℕ) := Fin m × Fin 3
private abbrev Occ (m : ℕ) := Var m × Fin (m + 1)
private abbrev Task (m : ℕ) := Occ m × Fin 2
private abbrev Period (m : ℕ) := Fin 2 ⊕ Task m
private abbrev Clause (m : ℕ) := Fin m ⊕ (Fin m × Fin m × Fin 3)
private abbrev Worker (m : ℕ) := Var m ⊕ Clause m

private def next {m : ℕ} (j : Fin (m + 1)) : Fin (m + 1) :=
  if h : j.val + 1 < m + 1 then ⟨j.val + 1, h⟩ else 0

private def advance {m : ℕ} (i : Occ m) : Occ m := (i.1, next i.2)

private def positive {m : ℕ} (u : Fin m) (k : Fin 3) : Task m := (((u, k), 0), 0)

private def negative {m : ℕ} (u : Fin m) (k : Fin 3) (v : Fin m) : Task m :=
  (((u, k), v.succ), 1)

private def literals {m : ℕ} (A : Fin m → Fin m → Bool) : Clause m → List (Task m)
  | .inl u => [positive u 0, positive u 1, positive u 2]
  | .inr (u, v, k) => if A u v then [negative u k v, negative v k u] else []

private def fallback {m : ℕ} : Clause m → List (Fin 2)
  | .inl _ => [0, 1]
  | .inr _ => [0]

private def workerPeriods {m : ℕ} (A : Fin m → Fin m → Bool) :
    Worker m → List (Period m)
  | .inl a => (List.finRange (m + 1)).flatMap fun j =>
      [.inr ((a, j), 0), .inr ((a, j), 1)]
  | .inr q => (fallback q).map Sum.inl ++ (literals A q).map Sum.inr

private def taskPeriods {m : ℕ} (t : Task m) : List (Period m) :=
  if t.2 = 0 then [.inl 0, .inl 1, .inr (t.1, 0), .inr (t.1, 1)]
  else [.inr (t.1, 1), .inr (advance t.1, 0)]

private def demand {m : ℕ} (A : Fin m → Fin m → Bool) : Worker m → Task m → Prop
  | .inl a, t => a = t.1.1
  | .inr q, t => t.2 = 0 ∧ ∃ b : Fin 2, (t.1, b) ∈ literals A q

private structure Schedule {m : ℕ} (A : Fin m → Fin m → Bool) where
  time : Worker m → Task m → Period m
  available : ∀ {c t}, demand A c t →
    time c t ∈ workerPeriods A c ∧ time c t ∈ taskPeriods t
  worker : ∀ {c t t'}, demand A c t → demand A c t' → time c t = time c t' → t = t'
  task : ∀ {c c' t}, demand A c t → demand A c' t → time c t = time c' t → c = c'

private def owner {m : ℕ} (i : Occ m) : Clause m :=
  if i.2.val = 0 then .inl i.1.1 else
    let v : Fin m := ⟨i.2.val - 1, by have := i.1.1.isLt; have := i.2.isLt; omega⟩
    if i.1.1 < v then .inr (i.1.1, v, i.1.2) else .inr (v, i.1.1, i.1.2)

private theorem clause_owner {m : ℕ} {A : Fin m → Fin m → Bool}
    (hA : ∀ u v, A u v → u < v) {l : Task m} {q : Clause m}
    (h : l ∈ literals A q) : owner l.1 = q := by
  rcases q with u | ⟨u, v, k⟩
  · simp only [literals, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · by_cases ha : A u v
    · have huv := hA u v ha
      simp only [literals, ha, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp [owner, negative, huv]
      · simp [owner, negative, not_lt_of_gt huv]
    · simp [literals, ha] at h

private theorem clause_unique {m : ℕ} {A : Fin m → Fin m → Bool}
    (hA : ∀ u v, A u v → u < v) {i : Occ m} {b b' : Fin 2} {q q' : Clause m}
    (h : (i, b) ∈ literals A q) (h' : (i, b') ∈ literals A q') : q = q' :=
  (clause_owner hA (l := (i, b)) h).symm.trans (clause_owner hA (l := (i, b')) h')

private theorem literal_occ_unique {m : ℕ} {A : Fin m → Fin m → Bool}
    {q : Clause m} {l l' : Task m}
    (h : l ∈ literals A q) (h' : l' ∈ literals A q) (he : l.1 = l'.1) : l = l' := by
  suffices l.2 = l'.2 from Prod.ext he this
  cases q with
  | inl u =>
    simp only [literals, List.mem_cons, List.not_mem_nil, or_false] at h h'
    rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> rfl
  | inr e =>
    rcases e with ⟨u, v, k⟩
    by_cases ha : A u v
    · simp only [literals, ha, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h h'
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> rfl
    · simp [literals, ha] at h

private theorem occurrence_time {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    (i : Occ m) :
    s.time (.inl i.1) (i, 0) = .inr (i, 0) ∨ s.time (.inl i.1) (i, 0) = .inr (i, 1) := by
  have h := s.available (c := .inl i.1) (t := (i, 0)) rfl
  have hd : ∀ z : Fin 2, s.time (.inl i.1) (i, 0) ≠ .inl z := by
    intro z hz
    simpa [workerPeriods, hz] using h.1
  simpa [taskPeriods, hd, eq_comm (a := Sum.inl _)] using h.2

private theorem propagates {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    (i : Occ m) (h : s.time (.inl i.1) (i, 0) = .inr (i, 1)) :
    s.time (.inl i.1) (advance i, 0) = .inr (advance i, 1) := by
  have hp := (s.available (c := .inl i.1) (t := (i, 1)) rfl).2
  simp only [taskPeriods, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  have hn : s.time (.inl i.1) (i, 1) = .inr (advance i, 0) := by
    rcases hp with hp | hp
    · have he := s.worker (c := .inl i.1) (t := (i, 0)) (t' := (i, 1)) rfl rfl
          (h.trans hp.symm)
      exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd he) |>.elim
    · exact hp
  rcases occurrence_time s (advance i) with h' | h'
  · have he := s.worker (c := .inl i.1) (t := (i, 1)) (t' := (advance i, 0)) rfl rfl
        (hn.trans h'.symm)
    exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg Prod.snd he) |>.elim
  · exact h'

private theorem propagates_from_zero {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    (a : Var m) (h : s.time (.inl a) ((a, 0), 0) = .inr ((a, 0), 1)) (j : Fin (m + 1)) :
    s.time (.inl a) ((a, j), 0) = .inr ((a, j), 1) := by
  refine Fin.induction h (fun k ih => ?_) j
  have he : next k.castSucc = k.succ := by
    simp [next, Nat.succ_lt_succ k.isLt, Fin.ext_iff]
  simpa only [advance, he] using propagates s (a, k.castSucc) ih

private theorem clause_time {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    {q : Clause m} {l : Task m} (h : l ∈ literals A q) :
    s.time (.inr q) (l.1, 0) = .inr l ∨
      ∃ d ∈ fallback q, s.time (.inr q) (l.1, 0) = .inl d := by
  have hd : demand A (.inr q) (l.1, 0) := ⟨rfl, l.2, by simpa using h⟩
  obtain ⟨hc, ht⟩ := s.available hd
  rw [workerPeriods, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inr (by simpa [eq_comm] using hc)
  · obtain ⟨l', hl', he⟩ := List.mem_map.mp hc
    left
    rw [← he] at ht ⊢
    have hf : l'.1 = l.1 := by
      simp [taskPeriods] at ht
      exact ht.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact congrArg Sum.inr (literal_occ_unique (A := A) (q := q)
      hl' h hf)

private theorem some_literal_time {m k d : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    (q : Clause m) (p : Fin k → Task m) (hp : ∀ j, p j ∈ literals A q)
    (hi : Function.Injective fun j => (p j).1)
    (hd : ∀ b ∈ fallback q, (b : ℕ) < d) (hlt : d < k) :
    ∃ j, s.time (.inr q) ((p j).1, 0) = .inr (p j) := by
  by_contra! hn
  have he (j : Fin k) : ∃ b ∈ fallback q, s.time (.inr q) ((p j).1, 0) = .inl b :=
    (clause_time s (hp j)).resolve_left (hn j)
  let g (j : Fin k) : Fin d := ⟨(he j).choose, hd _ (he j).choose_spec.1⟩
  have hg : Function.Injective g := by
    intro i j hij
    have hv : (he i).choose = (he j).choose := Fin.ext (congrArg (fun i : Fin d => i.val) hij)
    have ht := s.worker
      (c := .inr q) (t := ((p i).1, 0)) (t' := ((p j).1, 0))
      ⟨rfl, (p i).2, by simpa using hp i⟩ ⟨rfl, (p j).2, by simpa using hp j⟩
      ((he i).choose_spec.2.trans ((congrArg Sum.inl hv).trans (he j).choose_spec.2.symm))
    have hfst := congrArg (fun t : Task m => t.1) ht
    exact hi hfst
  exact (not_le_of_gt hlt) (by simpa using Fintype.card_le_of_injective g hg)

private def Chosen {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    (u : Fin m) (k : Fin 3) : Prop :=
  s.time (.inl (u, k)) (((u, k), 0), 0) = .inr (positive u k |>.1, 1)

private theorem check_literal {m : ℕ} {A : Fin m → Fin m → Bool} (s : Schedule A)
    {q : Clause m} {l : Task m} (hl : l ∈ literals A q)
    (h : s.time (.inr q) (l.1, 0) = .inr l) :
    s.time (.inl l.1.1) (l.1, 0) ≠ .inr l := by
  intro h'
  have he := s.task (c := .inl l.1.1) (c' := .inr q) (t := (l.1, 0)) rfl
    ⟨rfl, l.2, by simpa using hl⟩ (h'.trans h.symm)
  cases he

private theorem coloring_of_schedule {m : ℕ} {A : Fin m → Fin m → Bool} (hA : ∀ u v, A u v → u < v)
    (s : Schedule A) :
    ∃ f : Fin m → Fin 3, ∀ u v, A u v → f u ≠ f v := by
  have hp (u : Fin m) : ∃ k, Chosen s u k := by
    have hm (k : Fin 3) : positive u k ∈ literals A (.inl u) := by
      fin_cases k <;> simp [literals]
    obtain ⟨k, hk⟩ := some_literal_time s (.inl u) (positive u) hm
      (fun _ _ h => congrArg (fun i : Occ m => i.1.2) h)
      (fun b _ => b.isLt) (by decide : 2 < 3)
    exact ⟨k, (occurrence_time s ((u, k), 0)).resolve_left (check_literal s (hm k) hk)⟩
  refine ⟨fun u => (hp u).choose, fun u v ha he => ?_⟩
  let k := (hp u).choose
  have hu : Chosen s u k := (hp u).choose_spec
  have he' : k = (hp v).choose := he
  have hv : Chosen s v k := by
    rw [he']
    exact (hp v).choose_spec
  let p : Fin 2 → Task m := fun j => if j = 0 then negative u k v else negative v k u
  have hm (j : Fin 2) : p j ∈ literals A (.inr (u, v, k)) := by
    fin_cases j <;> simp [p, literals, ha]
  have hun : u ≠ v := (hA u v ha).ne
  have hi : Function.Injective fun j => (p j).1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hun (congrArg (fun o : Occ m => o.1.1) hij)).elim
    · exact (hun (congrArg (fun o : Occ m => o.1.1) hij).symm).elim
    · rfl
  obtain ⟨j, hj⟩ := some_literal_time s (.inr (u, v, k)) p hm hi
    (fun b hb => by
      have hb' : b = 0 := List.mem_singleton.mp hb
      simp [hb']) (by decide : 1 < 2)
  have hn := check_literal s (hm j) hj
  fin_cases j
  · exact hn (propagates_from_zero s (u, k) hu v.succ)
  · exact hn (propagates_from_zero s (v, k) hv u.succ)

private theorem next_injective {m : ℕ} : Function.Injective (@next m) := by
  intro i j h
  have hv := congrArg Fin.val h
  unfold next at hv
  split at hv <;> split at hv <;> simp only [Fin.val_zero] at hv <;>
    apply Fin.ext <;> have := i.isLt <;> have := j.isLt <;> omega

private def reserve (k z : Fin 3) : Fin 2 :=
  Fin.ofNat 2 (if k < z then k.val else k.val - 1)

private theorem reserve_injective :
    ∀ k k' z : Fin 3, k ≠ z → k' ≠ z → reserve k z = reserve k' z → k = k' := by decide

private def clausePlan {m : ℕ} (f : Fin m → Fin 3) : Clause m → Task m → Period m
  | .inl u, l =>
    if l.1.1.2 = f u then .inr l else .inl (reserve l.1.1.2 (f u))
  | .inr (u, v, k), l =>
    if l = negative u k v ↔ f u ≠ k then .inr l else .inl 0

private theorem negative_ne {m : ℕ} {u v : Fin m} (h : u ≠ v) (k : Fin 3) :
    negative u k v ≠ negative v k u :=
  fun he => h (congrArg (fun l : Task m => l.1.1.1) he)

private theorem clausePlan_available {m : ℕ} {A : Fin m → Fin m → Bool}
    (f : Fin m → Fin 3) {q : Clause m} {l : Task m} (hl : l ∈ literals A q) :
    clausePlan f q l ∈ workerPeriods A (.inr q) ∧
      clausePlan f q l ∈ taskPeriods (l.1, 0) := by
  have ha : Sum.inr l ∈ workerPeriods A (.inr q) := by simp [workerPeriods, hl]
  have ht : Sum.inr l ∈ taskPeriods (l.1, 0) := by
    obtain ⟨i, b⟩ := l
    fin_cases b <;> simp [taskPeriods]
  cases q with
  | inl u =>
    by_cases hp : l.1.1.2 = f u
    · simpa [clausePlan, hp] using And.intro ha ht
    · have hz : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      simpa [clausePlan, hp, workerPeriods, fallback, taskPeriods] using
        And.intro (hz (reserve l.1.1.2 (f u))) (hz (reserve l.1.1.2 (f u)))
  | inr e =>
    rcases e with ⟨u, v, k⟩
    by_cases he : l = negative u k v ↔ f u ≠ k
    · simpa only [clausePlan, ite_eq_left he] using And.intro ha ht
    · simp [clausePlan, he, workerPeriods, fallback, taskPeriods]

private theorem positive_color_eq {m : ℕ} {A : Fin m → Fin m → Bool}
    {u : Fin m} {l : Task m} (hl : l ∈ literals A (.inl u)) :
    l = positive u l.1.1.2 := by
  simp only [literals, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

private theorem clausePlan_injective {m : ℕ} {A : Fin m → Fin m → Bool}
    (hA : ∀ u v, A u v → u < v) (f : Fin m → Fin 3)
    {q : Clause m} {l l' : Task m} (hl : l ∈ literals A q) (hl' : l' ∈ literals A q)
    (he : clausePlan f q l = clausePlan f q l') : l = l' := by
  cases q with
  | inl u =>
    by_cases h : l.1.1.2 = f u <;> by_cases h' : l'.1.1.2 = f u <;>
      simp only [clausePlan, h, h', ite_true, ite_false, reduceCtorEq, Sum.inr.injEq,
        Sum.inl.injEq] at he
    · exact he
    · rw [positive_color_eq hl, positive_color_eq hl', reserve_injective _ _ _ h h' he]
  | inr e =>
    rcases e with ⟨u, v, k⟩
    by_cases ha : A u v
    · have hn := negative_ne (hA u v ha).ne k
      simp only [literals, ha, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hl hl'
      rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl
      · rfl
      · by_cases h : f u = k <;> simp [clausePlan, h, hn.symm] at he
      · by_cases h : f u = k <;> simp [clausePlan, h, hn.symm] at he
      · rfl
    · simp [literals, ha] at hl

private theorem clausePlan_real {m : ℕ} {A : Fin m → Fin m → Bool}
    (hA : ∀ u v, A u v → u < v) (f : Fin m → Fin 3) (hf : ∀ u v, A u v → f u ≠ f v)
    {q : Clause m} {l : Task m} (hl : l ∈ literals A q)
    (h : clausePlan f q l = .inr l) :
    (l.2 = 0 ∧ f l.1.1.1 = l.1.1.2) ∨ (l.2 = 1 ∧ f l.1.1.1 ≠ l.1.1.2) := by
  cases q with
  | inl u =>
    have he := positive_color_eq hl
    have hf' : l.1.1.2 = f u := by
      by_contra hn
      simp [clausePlan, hn] at h
    rw [he]
    exact Or.inl ⟨rfl, hf'.symm⟩
  | inr e =>
    rcases e with ⟨u, v, k⟩
    by_cases ha : A u v
    · have hn := negative_ne (hA u v ha).ne k
      simp only [literals, ha, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hu : f u ≠ k := by
          intro hu
          simp [clausePlan, hu] at h
        exact Or.inr ⟨rfl, hu⟩
      · have hu : f u = k := by
          by_contra hu
          simp [clausePlan, hu, hn.symm] at h
        exact Or.inr ⟨rfl, hu ▸ (hf u v ha).symm⟩
    · simp [literals, ha] at hl

private def variablePlan {m : ℕ} (f : Fin m → Fin 3) (t : Task m) : Task m :=
  if f t.1.1.1 = t.1.1.2 then
    if t.2 = 0 then (t.1, 1) else (advance t.1, 0)
  else if t.2 = 0 then (t.1, 0) else (t.1, 1)

private theorem variablePlan_available {m : ℕ} {A : Fin m → Fin m → Bool}
    (f : Fin m → Fin 3) (t : Task m) :
    Sum.inr (variablePlan f t) ∈ workerPeriods A (.inl t.1.1) ∧
      Sum.inr (variablePlan f t) ∈ taskPeriods t := by
  obtain ⟨⟨a, j⟩, b⟩ := t
  unfold variablePlan
  by_cases h : f a.1 = a.2 <;> by_cases ht : b = 0 <;>
    simp [h, ht, workerPeriods, taskPeriods, advance, List.mem_flatMap]

private theorem variablePlan_injective {m : ℕ} (f : Fin m → Fin 3)
    {t t' : Task m} (hh : t.1.1 = t'.1.1) (he : variablePlan f t = variablePlan f t') :
    t = t' := by
  rcases t with ⟨⟨a, j⟩, b⟩
  rcases t' with ⟨⟨a', j'⟩, b'⟩
  change a = a' at hh
  subst a'
  fin_cases b <;> fin_cases b' <;> by_cases h : f a.1 = a.2 <;>
    simp only [variablePlan, h, advance, next_injective.eq_iff, ite_true, ite_false,
      Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, true_and, and_true,
      show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm, Fin.zero_ne_one, and_false] at he ⊢ <;>
    assumption

open Classical in
private noncomputable def schedule_of_coloring {m : ℕ} {A : Fin m → Fin m → Bool}
    (hA : ∀ u v, A u v → u < v) (f : Fin m → Fin 3) (hf : ∀ u v, A u v → f u ≠ f v) :
    Schedule A := by
  let time : Worker m → Task m → Period m
    | .inl _, t => .inr (variablePlan f t)
    | .inr q, t => if h : ∃ b : Fin 2, (t.1, b) ∈ literals A q then
        clausePlan f q (t.1, h.choose) else .inl 0
  have ht (q : Clause m) (t : Task m) {b : Fin 2} (h : (t.1, b) ∈ literals A q) :
      time (.inr q) t = clausePlan f q (t.1, b) := by
    let he : ∃ b : Fin 2, (t.1, b) ∈ literals A q := ⟨b, h⟩
    simp only [time, dite_eq_left he]
    rw [literal_occ_unique he.choose_spec h rfl]
  refine ⟨time, ?_, ?_, ?_⟩
  · rintro (a | q) t h
    · change a = t.1.1 at h
      subst a
      exact variablePlan_available f t
    · obtain ⟨h0, b, hb⟩ := h
      rw [ht q t hb]
      have hpair : (t.1, 0) = t := Prod.ext rfl h0.symm
      simpa only [hpair] using clausePlan_available f hb
  · rintro (a | q) t t' h h' he
    · exact variablePlan_injective f (h.symm.trans h') (Sum.inr.inj he)
    · obtain ⟨h0, b, hb⟩ := h
      obtain ⟨h0', b', hb'⟩ := h'
      rw [ht q t hb, ht q t' hb'] at he
      have hh := clausePlan_injective hA f hb hb' he
      have hfst := congrArg (fun t : Task m => t.1) hh
      exact Prod.ext hfst (h0.trans h0'.symm)
  · rintro (a | q) (a' | q') t h h' he
    · exact congrArg Sum.inl (h.trans h'.symm)
    · obtain ⟨h0, b, hb⟩ := h'
      rw [ht q' t hb] at he
      have hp := clausePlan_available f hb
      rw [← he] at hp
      have hr : variablePlan f t = (t.1, b) := by
        have hh : variablePlan f t ∈ literals A q' := by simpa [time, workerPeriods] using hp.1
        apply literal_occ_unique hh hb
        by_cases hc : f t.1.1.1 = t.1.1.2 <;> simp [variablePlan, h0, hc]
      have hreal := clausePlan_real hA f hf hb (he.symm.trans (congrArg Sum.inr hr))
      rcases hreal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        change b = _ at h1 <;> simp [variablePlan, h0, h1, h2] at hr
    · obtain ⟨h0, b, hb⟩ := h
      rw [ht q t hb] at he
      have hp := clausePlan_available f hb
      rw [he] at hp
      have hr : variablePlan f t = (t.1, b) := by
        have hh : variablePlan f t ∈ literals A q := by simpa [time, workerPeriods] using hp.1
        apply literal_occ_unique hh hb
        by_cases hc : f t.1.1.1 = t.1.1.2 <;> simp [variablePlan, h0, hc]
      have hreal := clausePlan_real hA f hf hb (he.trans (congrArg Sum.inr hr))
      rcases hreal with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        change b = _ at h1 <;> simp [variablePlan, h0, h1, h2] at hr
    · obtain ⟨_, b, hb⟩ := h
      obtain ⟨_, b', hb'⟩ := h'
      exact congrArg Sum.inr (clause_unique hA hb hb')

private abbrev varCount (m : ℕ) := m * 3
private abbrev taskCount (m : ℕ) := (varCount m * (m + 1)) * 2
private abbrev periodCount (m : ℕ) := 2 + taskCount m
private abbrev workerCount (m : ℕ) := varCount m + (m + m * (m * 3))

private def varCode (m : ℕ) : Var m ≃ Fin (varCount m) := finProdFinEquiv

private def taskCode (m : ℕ) : Task m ≃ Fin (taskCount m) :=
  ((varCode m).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _) |>.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

private def periodCode (m : ℕ) : Period m ≃ Fin (periodCount m) :=
  ((Equiv.refl _).sumCongr (taskCode m)).trans finSumFinEquiv

private def clauseCode (m : ℕ) : Clause m ≃ Fin (m + m * (m * 3)) :=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).prodCongr (varCode m)).trans
    finProdFinEquiv)).trans finSumFinEquiv

private def workerCode (m : ℕ) : Worker m ≃ Fin (workerCount m) :=
  ((varCode m).sumCongr (clauseCode m)).trans finSumFinEquiv

open Classical in
private noncomputable abbrev instanceOf {m : ℕ} (A : Fin m → Fin m → Bool) :
    TimetableDesignInstance :=
  (periodCount m, workerCount m, taskCount m,
    List.ofFn fun c => (workerPeriods A ((workerCode m).symm c)).map fun h => (periodCode m h).val,
    List.ofFn fun t => (taskPeriods ((taskCode m).symm t)).map fun h => (periodCode m h).val,
    List.ofFn fun c => List.ofFn fun t =>
      if demand A ((workerCode m).symm c) ((taskCode m).symm t) then 1 else 0)

private theorem wellFormed_instanceOf {m : ℕ} (A : Fin m → Fin m → Bool) :
    WellFormed (instanceOf A) := by
  unfold WellFormed instanceOf
  simp only [List.length_ofFn, true_and]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha h hh
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hh
    exact (periodCode m b).isLt
  · intro a ha h hh
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hh
    exact (periodCode m b).isLt
  · rintro row h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    simp

open Classical in
private theorem feasible_instanceOf {m : ℕ} (A : Fin m → Fin m → Bool) :
    TimetableDesignFeasible (instanceOf A) ↔ Nonempty (Schedule A) := by
  let ec := workerCode m
  let et := taskCode m
  let eh := periodCode m
  have wc (c : Worker m) (h : Period m) :
      (eh h).val ∈ (instanceOf A).2.2.2.1.getD (ec c) [] ↔ h ∈ workerPeriods A c := by
    change _ ∈ (List.ofFn _).getD (ec c) [] ↔ _
    simp [ec, eh, List.mem_map, Fin.val_inj]
  have wt (c : Task m) (h) :
      (eh h).val ∈ (instanceOf A).2.2.2.2.1.getD (et c) [] ↔ h ∈ taskPeriods c := by
    change _ ∈ (List.ofFn _).getD (et c) [] ↔ _
    simp [et, eh, List.mem_map, Fin.val_inj]
  have nr (c t) : ((instanceOf A).2.2.2.2.2.getD (ec c) []).getD (et t) 0 =
      if demand A c t then 1 else 0 := by
    change ((List.ofFn _).getD (ec c) []).getD (et t) 0 = _
    simp [ec, et]
  constructor
  · rintro ⟨f, ha, hc, ht, hn⟩
    have h (c t) (hd : demand A c t) : ∃ p, f (ec c) (et t) p = true := by
      have hc := hn (ec c) (et t)
      rw [nr, ite_eq_left hd, Finset.card_eq_one] at hc
      obtain ⟨p, hp⟩ := hc
      have hp' : p ∈ Finset.univ.filter (fun s => f (ec c) (et t) s = true) := by
        rw [hp]
        exact Finset.mem_singleton_self p
      exact ⟨p, (Finset.mem_filter.mp hp').2⟩
    let time (c t) := if hd : demand A c t then eh.symm (h c t hd).choose else .inl 0
    have hs {c t} (hd : demand A c t) : f (ec c) (et t) (eh (time c t)) = true := by
      simpa only [time, dite_eq_left hd, Equiv.apply_symm_apply] using (h c t hd).choose_spec
    refine ⟨⟨time, ?_, ?_, ?_⟩⟩
    · intro c t hd
      obtain ⟨h₁, h₂⟩ := ha (ec c) (et t) (eh (time c t)) (hs hd)
      exact ⟨(wc c _).mp h₁, (wt t _).mp h₂⟩
    · intro c t t' hd hd' he
      exact et.injective (hc _ _ _ _ (hs hd) (he ▸ hs hd'))
    · intro c c' t hd hd' he
      exact ec.injective (ht _ _ _ _ (hs hd) (he ▸ hs hd'))
  · rintro ⟨s⟩
    let f (c : Fin (workerCount m)) (t : Fin (taskCount m)) (p : Fin (periodCount m)) :=
      decide (demand A (ec.symm c) (et.symm t) ∧ p = eh (s.time (ec.symm c) (et.symm t)))
    have hs (c t p) : f (ec c) (et t) (eh p) = true ↔ demand A c t ∧ p = s.time c t := by
      simp [f]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · rintro c t p
      obtain ⟨c, rfl⟩ := ec.surjective c
      obtain ⟨t, rfl⟩ := et.surjective t
      obtain ⟨p, rfl⟩ := eh.surjective p
      intro h
      rcases (hs c t p).mp h with ⟨hd, rfl⟩
      exact ⟨(wc c _).mpr (s.available hd).1, (wt t _).mpr (s.available hd).2⟩
    · rintro p c t t'
      obtain ⟨c, rfl⟩ := ec.surjective c
      obtain ⟨t, rfl⟩ := et.surjective t
      obtain ⟨t', rfl⟩ := et.surjective t'
      obtain ⟨p, rfl⟩ := eh.surjective p
      intro h h'
      obtain ⟨hd, he⟩ := (hs c t p).mp h
      obtain ⟨hd', he'⟩ := (hs c t' p).mp h'
      exact congrArg et (s.worker hd hd' (he.symm.trans he'))
    · rintro p t c c'
      obtain ⟨c, rfl⟩ := ec.surjective c
      obtain ⟨c', rfl⟩ := ec.surjective c'
      obtain ⟨t, rfl⟩ := et.surjective t
      obtain ⟨p, rfl⟩ := eh.surjective p
      intro h h'
      obtain ⟨hd, he⟩ := (hs c t p).mp h
      obtain ⟨hd', he'⟩ := (hs c' t p).mp h'
      exact congrArg ec (s.task hd hd' (he.symm.trans he'))
    · rintro c t
      obtain ⟨c, rfl⟩ := ec.surjective c
      obtain ⟨t, rfl⟩ := et.surjective t
      rw [nr]
      by_cases hd : demand A c t
      · rw [ite_eq_left hd, Finset.card_eq_one]
        refine ⟨eh (s.time c t), Finset.ext fun p => ?_⟩
        obtain ⟨p, rfl⟩ := eh.surjective p
        simp [hs, hd]
      · rw [ite_eq_right hd, Finset.card_eq_zero]
        refine Finset.ext fun p => ?_
        obtain ⟨p, rfl⟩ := eh.surjective p
        simp [hs, hd]

open Computability
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

-- While the counter shrinks, the reserve releases space for framing the new output.
private def tableState (q : Polynomial ℕ) (x clock out : Bits) : Bits :=
  let k := (delimit clock ++ x).length
  delimit clock ++ (delimit x ++ (delimit out ++ List.replicate (k * q.eval k) false))

private theorem polyTableState (q : Polynomial ℕ) {x clock out : Bits → Bits}
    (hx : IsPolyTime x) (hc : IsPolyTime clock) (ho : IsPolyTime out) :
    IsPolyTime fun s => tableState q (x s) (clock s) (out s) := by
  have hr := (polyPack hc hx).comp (polySize (Polynomial.X * q))
  simpa [tableState, Function.comp_def, Polynomial.eval_mul] using
    polyPack hc (polyPack hx (polyPack ho hr))

private def writeRow (q : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  let clock := firstFrame s
  if clock.isEmpty then s else
    let input := firstFrame (afterFrame s)
    let row := f (delimit clock.tail ++ input)
    let output := firstFrame (afterFrame (afterFrame s))
    tableState q input clock.tail (row ++ output)

-- The iterator also needs a length bound on strings that do not encode a table state.
private def capLength (write : Bits → Bits) (s : Bits) : Bits :=
  if decide ((write s).length ≤ s.length) then write s else s

private theorem polyTableStep (q : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (capLength (writeRow q f)) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hc := polyFirstFrame.comp polyTail
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hw : IsPolyTime (writeRow q f) := polyIte (polyFirstFrame.comp polyIsEmpty)
    isPolyTime_id (polyTableState q hx hc (polyAppend ((polyPack hc hx).comp hf) ho))
  exact polyIte ((polyPair isPolyTime_id hw).comp polyLengthLe) hw isPolyTime_id

private def tabulate (f : Bits → Bits) (x clock : Bits) : Bits :=
  (List.range clock.length).flatMap fun j => f (delimit (List.replicate j false) ++ x)

private theorem tableStep_iterate {q : Polynomial ℕ} {f : Bits → Bits}
    (hq : ∀ s, (f s).length ≤ q.eval s.length) (x out : Bits) (n steps : ℕ) (h : n ≤ steps) :
    (capLength (writeRow q f))^[steps] (tableState q x (List.replicate n false) out) =
      tableState q x [] (tabulate f x (List.replicate n false) ++ out) := by
  induction n generalizing steps out with
  | zero =>
    simpa [tabulate] using Function.iterate_fixed
      (f := capLength (writeRow q f)) (x := tableState q x [] out)
      (by simp [capLength, writeRow, tableState]) steps
  | succ n ih =>
    obtain _ | steps := steps
    · omega
    let c := List.replicate n false
    let k := (delimit c ++ x).length
    let y := f (delimit c ++ x)
    have hy : y.length ≤ q.eval k := hq _
    have hk : (delimit (false :: c) ++ x).length = k + 2 := by
      simp [k, length_delimit]; omega
    have hp : k * q.eval k + 2 * y.length ≤ (k + 2) * q.eval (k + 2) := by
      calc
        _ ≤ (k + 2) * q.eval k := by rw [Nat.add_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (by omega))
    have hle : (tableState q x c (y ++ out)).length ≤
        (tableState q x (false :: c) out).length := by
      change (delimit c ++ (delimit x ++ (delimit (y ++ out) ++
        List.replicate (k * q.eval k) false))).length ≤ _
      unfold tableState
      rw [hk]
      simp only [List.length_append, length_delimit, List.length_cons, List.length_replicate]
      omega
    have hn : writeRow q f (tableState q x (false :: c) out) =
        tableState q x c (y ++ out) := by
      simp [writeRow, tableState, y]
    have hs : capLength (writeRow q f) (tableState q x (false :: c) out) =
        tableState q x c (y ++ out) := by
      simp only [capLength, hn, decide_eq_true_eq, ite_eq_left hle]
    rw [List.replicate_succ, Function.iterate_succ_apply, hs, ih (y ++ out) steps (by omega)]
    simp [tabulate, List.range_succ, y, c, List.append_assoc]

private theorem polyTabulate {clock : Bits → Bits} {f : Bits → Bits}
    (hc : IsPolyTime clock) (hf : IsPolyTime f) :
    IsPolyTime fun x => tabulate f x (clock x) := by
  obtain ⟨q, hq⟩ := MetaMathlibExt.ComplexityTheory.IsPolyTime.length_bound hf
  have hcl : IsPolyTime fun x => List.replicate (clock x).length false := by
    simpa [Function.comp_def] using hc.comp (polySize Polynomial.X)
  have hi := polyTableState q isPolyTime_id hcl (polyConst [])
  have hs := (polyTableStep q hf).iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [capLength, decide_eq_true_eq]
    split <;> omega
  have hr := (hi.comp hs).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert hr using 2 with x
  simp only [Function.comp_apply]
  rw [tableStep_iterate hq _ _ _ _ (by
    simp [length_bitEncode_bits, tableState, length_delimit]; omega)]
  simp [tabulate, tableState]

-- With an empty edge list the graph transducer converts just the unary vertex count.
open GraphColoring.Transducer GraphColoring.Hardness in
private theorem polyBinaryLength : IsPolyTime fun x : Bits => encodeNat x.length := by
  let header := scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) ()
  have emptyGraph (s : Bits) : header s = encodeE s.length [] := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      simpa [header, scan, encodeE, List.replicate_succ] using congrArg (true :: ·) ih
  have project : (fun s : Bits => encodeNat s.length) = firstFrame ∘ convF ∘ header := by
    funext s
    rw [Function.comp_apply, Function.comp_apply, emptyGraph, convF_encodeE]
    exact (firstFrame_delimit (encodeNat s.length) _).symm
  rw [project]
  exact (polyScan _ _ ()).comp (isPolyTime_convF.comp polyFirstFrame)

-- Programs use canonical binary natural numbers, frames and Boolean branches.
private structure Program (α : Type) [BitstringEncoding α] where
  run : Bits → α
  time : IsPolyTime run

namespace Program

private def input : Program Bits := ⟨id, isPolyTime_id⟩
private def const (x : Bits) : Program Bits := ⟨fun _ => x, polyConst x⟩

private def comp (p q : Program Bits) : Program Bits :=
  ⟨p.run ∘ q.run, q.time.comp p.time⟩

private def first (p : Program Bits) := (⟨firstFrame, polyFirstFrame⟩ : Program Bits).comp p
private def rest (p : Program Bits) := (⟨afterFrame, polyAfterFrame⟩ : Program Bits).comp p
private def tail (p : Program Bits) := (⟨List.tail, polyTail⟩ : Program Bits).comp p

private def pack (p q : Program Bits) : Program Bits :=
  ⟨fun s => delimit (p.run s) ++ q.run s, polyPack p.time q.time⟩

private theorem run_comp (p q : Program Bits) (s : Bits) :
    (p.comp q).run s = p.run (q.run s) := rfl

private theorem run_pack (p q : Program Bits) (s : Bits) :
    (p.pack q).run s = delimit (p.run s) ++ q.run s := rfl

private def append (p q : Program Bits) : Program Bits :=
  ⟨fun s => p.run s ++ q.run s, polyAppend p.time q.time⟩

private def frame (p : Program Bits) := p.pack (const [])
private def num (n : ℕ) := const (encodeNat n)

private def size (q : Polynomial ℕ) (p : Program Bits) :
    Program Bits := (⟨_, polySize q⟩ : Program Bits).comp p

private def count (p : Program Bits) : Program Bits :=
  (⟨_, polyBinaryLength⟩ : Program Bits).comp p

private def add (p q : Program Bits) : Program Bits :=
  ⟨fun s => encodeNat (decodeNat (p.run s) + decodeNat (q.run s)), polyEncodeAdd p.time q.time⟩

private def mul (p q : Program Bits) : Program Bits :=
  ⟨fun s => encodeNat (decodeNat (p.run s) * decodeNat (q.run s)), polyEncodeMul p.time q.time⟩

private def eq (p q : Program Bits) : Program Bool :=
  ⟨fun s => decide (decodeNat (p.run s) = decodeNat (q.run s)), polyNatEq p.time q.time⟩

private def lt (p q : Program Bits) : Program Bool :=
  ⟨fun s => decide (decodeNat (p.run s) < decodeNat (q.run s)), polyNatLt p.time q.time⟩

private def and (p q : Program Bool) : Program Bool :=
  ⟨fun s => p.run s && q.run s, IsPolyTime.combine Bool.and p.time q.time⟩

private def or (p q : Program Bool) : Program Bool :=
  ⟨fun s => p.run s || q.run s, IsPolyTime.combine Bool.or p.time q.time⟩

private def head (p : Program Bits) : Program Bool :=
  ⟨fun s => (p.run s).headD false, polyHead p.time⟩

private def branch (p : Program Bool) (q r : Program Bits) : Program Bits :=
  ⟨fun s => if p.run s then q.run s else r.run s, polyIte p.time q.time r.time⟩

private def any (p q : Program Bits) (test : Program Bool) : Program Bool :=
  ⟨fun s => anyF (fun a b => test.run (delimit a ++ b)) (p.run s) (q.run s),
    polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp test.time) p.time q.time⟩

end Program

private inductive Shape where
  | width | succWidth | fixed (n : ℕ)
  | prod (a b : Shape) | sum (a b : Shape)

private def Shape.count : Shape → ℕ → ℕ
  | .width, m => m
  | .succWidth, m => m + 1
  | .fixed k, _ => k
  | .prod a b, m => a.count m * b.count m
  | .sum a b, m => a.count m + b.count m

private def Shape.type : Shape → ℕ → Type
  | .width, m => Fin m
  | .succWidth, m => Fin (m + 1)
  | .fixed k, _ => Fin k
  | .prod a b, m => a.type m × b.type m
  | .sum a b, m => a.type m ⊕ b.type m

private def Shape.index (m : ℕ) : (d : Shape) → d.type m ≃ Fin (d.count m)
  | .width | .succWidth | .fixed _ => Equiv.refl _
  | .prod a b => ((a.index m).prodCongr (b.index m)).trans finProdFinEquiv
  | .sum a b => ((a.index m).sumCongr (b.index m)).trans finSumFinEquiv

private def Shape.encode (m : ℕ) : (d : Shape) → d.type m → Bits
  | .width, j => encodeNat j.val
  | .succWidth, j => encodeNat j.val
  | .fixed _, j => encodeNat j.val
  | .prod a b, (i, j) => delimit (a.encode m i) ++ b.encode m j
  | .sum a _, .inl i => false :: a.encode m i
  | .sum _ b, .inr j => true :: b.encode m j

private def Shape.bound (d : Shape) (w : Program Bits) : Program Bits := match d with
  | .width => w.count
  | .succWidth => w.count.add (.num 1)
  | .fixed k => .num k
  | .prod a b => (a.bound w).mul (b.bound w)
  | .sum a b => (a.bound w).add (b.bound w)

private theorem Shape.bound_run (d : Shape) (w : Program Bits) (s : Bits) :
    (d.bound w).run s = encodeNat (d.count (w.run s).length) := by
  induction d <;> simp [Shape.bound, Shape.count, Program.count, Program.num, Program.const,
    Program.comp, Program.add, Program.mul, *]

private def firstInput : Program Bits := Program.input.first
private def restInput : Program Bits := Program.input.rest

private def emitRange (w body : Program Bits) : Program Bits :=
  let runBody := body.comp (firstInput.count.pack restInput)
  ⟨fun s => tabulate runBody.run s (w.run s), polyTabulate w.time runBody.time⟩

private def Shape.emit : Shape → Program Bits → Program Bits → Program Bits
  | .width, w, f => emitRange w f
  | .succWidth, w, f => emitRange (w.append (.const [false])) f
  | .fixed n, _, f => emitRange (.const (List.replicate n false)) f
  | .prod a b, w, f =>
    a.emit w (b.emit (w.comp restInput)
      (f.comp ((restInput.first.pack firstInput).pack restInput.rest)))
  | .sum a b, w, f =>
    (a.emit w (f.comp (((.const [false] : Program Bits).append firstInput).pack restInput))).append
      (b.emit w (f.comp (((.const [true] : Program Bits).append firstInput).pack restInput)))

private theorem emitRange_run (w f : Program Bits) (s : Bits) :
    (emitRange w f).run s =
      (List.ofFn fun i : Fin (w.run s).length =>
        f.run (delimit (encodeNat i.val) ++ s)).flatten := by
  simp only [emitRange, tabulate, firstInput, restInput, Program.count, Program.first,
    Program.rest, Program.input, Program.pack, Program.comp, Function.comp_apply, id_eq,
    firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_def]

private theorem Shape.emit_run (d : Shape) (w f : Program Bits) (s : Bits) :
    (d.emit w f).run s =
      (List.ofFn fun i : Fin (d.count (w.run s).length) =>
        f.run (delimit (d.encode _ ((d.index _).symm i)) ++ s)).flatten := by
  induction d generalizing w f s with
  | width => exact emitRange_run _ _ _
  | succWidth =>
    change (emitRange (w.append (.const [false])) f).run s =
      (List.ofFn fun i : Fin ((w.run s).length + 1) =>
        f.run (delimit (encodeNat i.val) ++ s)).flatten
    have hw : ((w.append (.const [false])).run s).length = (w.run s).length + 1 := by
      simp only [Program.append, Program.const, List.length_append, List.length_singleton]
    rw [emitRange_run, hw]
  | fixed k =>
    change (emitRange (.const (List.replicate k false)) f).run s =
      (List.ofFn fun i : Fin k => f.run (delimit (encodeNat i.val) ++ s)).flatten
    have hw : ((Program.const (List.replicate k false)).run s).length = k :=
      List.length_replicate
    rw [emitRange_run, hw]
  | prod a b ha hb =>
    rw [Shape.emit, ha]
    let m := (w.run s).length
    let g (i : Fin (a.count m * b.count m)) :=
      f.run (delimit ((a.prod b).encode m (((a.prod b).index m).symm i)) ++ s)
    change _ = (List.ofFn g).flatten
    conv_rhs => rw [List.ofFn_mul]
    rw [List.flatten_flatten, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext i
    let x := a.encode m ((a.index m).symm i)
    have hw : ((w.comp restInput).run (delimit x ++ s)).length = m := by
      simp only [Program.comp, restInput, Program.rest, Program.input, Function.comp_apply,
        id_eq, afterFrame_delimit, m]
    change (b.emit (w.comp restInput)
      (f.comp ((restInput.first.pack firstInput).pack restInput.rest))).run (delimit x ++ s) = _
    rw [hb, hw]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    have hv : (finProdFinEquiv (i, j) : Fin (a.count m * b.count m)).val =
        i.val * b.count m + j.val := by
      rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    simp only [← hv]
    change _ = g (finProdFinEquiv (i, j))
    have h : (a.prod b).index m ((a.index m).symm i, (b.index m).symm j) =
        finProdFinEquiv (i, j) := by
      have hpair : ((a.index m).prodCongr (b.index m)) ((a.index m).symm i, (b.index m).symm j) =
          (i, j) :=
        Prod.ext ((a.index m).apply_symm_apply i) ((b.index m).apply_symm_apply j)
      exact congrArg finProdFinEquiv hpair
    simp only [g, ← h, x, firstInput, restInput, Program.comp, Program.input,
      Program.first, Program.rest, Program.pack, Function.comp_apply, id_eq,
      firstFrame_delimit, afterFrame_delimit]
    exact congrArg (fun v => f.run (delimit ((a.prod b).encode m v) ++ s))
      (((a.prod b).index m).symm_apply_apply ((a.index m).symm i, (b.index m).symm j)).symm
  | sum a b ha hb =>
    let m := (w.run s).length
    let g (i : Fin (a.count m + b.count m)) :=
      f.run (delimit ((a.sum b).encode m (((a.sum b).index m).symm i)) ++ s)
    change _ = (List.ofFn g).flatten
    conv_rhs => rw [List.ofFn_add]
    have hLeft (i : Fin (a.count m)) :
        ((a.sum b).index m).symm (Fin.castLE (Nat.le_add_right _ _) i) =
          Sum.inl ((a.index m).symm i) := by
      change (((a.index m).sumCongr (b.index m)).trans finSumFinEquiv).symm
        (Fin.castAdd (b.count m) i) = _
      rw [Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd]
      rfl
    have hRight (i : Fin (b.count m)) :
        ((a.sum b).index m).symm (Fin.natAdd (a.count m) i) =
          Sum.inr ((b.index m).symm i) := by
      change (((a.index m).sumCongr (b.index m)).trans finSumFinEquiv).symm
        (Fin.natAdd (a.count m) i) = _
      rw [Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    simp only [Shape.emit, Program.append, ha, hb, Program.comp, Program.pack, Program.const,
      firstInput, restInput, Program.first, Program.rest, Program.input,
      Function.comp_apply, id_eq, firstFrame_delimit, afterFrame_delimit, List.cons_append,
      List.nil_append, List.flatten_append, g, hRight, Shape.encode]
    congr 1
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun v => f.run (delimit ((a.sum b).encode m v) ++ s)) (hLeft i).symm

private theorem Shape.emit_run_at (d : Shape) (w f : Program Bits) (s : Bits) (n : ℕ)
    (hw : (w.run s).length = n) :
    (d.emit w f).run s =
      (List.ofFn fun i : Fin (d.count n) =>
        f.run (delimit (d.encode n ((d.index n).symm i)) ++ s)).flatten := by
  rw [Shape.emit_run, hw]

private abbrev varShape : Shape := .prod .width (.fixed 3)
private abbrev occShape : Shape := .prod varShape .succWidth
private abbrev taskShape : Shape := .prod occShape (.fixed 2)
private abbrev periodShape : Shape := .sum (.fixed 2) taskShape
private abbrev clauseShape : Shape := .sum .width (.prod .width varShape)
private abbrev workerShape : Shape := .sum varShape clauseShape

private theorem taskShape_index (m : ℕ) : taskShape.index m = taskCode m := by
  apply Equiv.ext
  rintro ⟨⟨⟨u, k⟩, j⟩, b⟩
  rfl

private theorem workerShape_index (m : ℕ) : workerShape.index m = workerCode m := by
  apply Equiv.ext
  rintro (a | q)
  · rfl
  · cases q <;> rfl

private theorem periodCode_val {m : ℕ} (u : Fin m) (k : Fin 3) (j : Fin (m + 1)) (b : Fin 2) :
    (periodCode m (.inr (((u, k), j), b))).val =
      2 + (b.val + 2 * (j.val + (m + 1) * (k.val + 3 * u.val))) := rfl

open Program
open Cslib.Complexity.FramedCNF

private def canonical (p : Program Bits) : Program Bits :=
  (⟨normalizeNat, NormalizeMachine.isPolyTime_normalizeNat⟩ : Program Bits).comp p

private def emitPeriod (m u k j b : Program Bits) : Program Bits :=
  (.num 2 : Program Bits).add (b.add ((.num 2 : Program Bits).mul
    (j.add ((m.add (.num 1)).mul (k.add ((.num 3 : Program Bits).mul u))))))

private def pairEqual : Program Bool :=
  (firstInput.first.eq restInput.first).and (firstInput.rest.eq restInput.rest)

private def adjacent (edges p q : Program Bits) : Program Bool :=
  let u := canonical p
  let v := canonical q
  (u.lt v).and (((u.pack v).any edges pairEqual).or ((v.pack u).any edges pairEqual))

private def adjacency (edges : Bits) (u v : ℕ) : Bool :=
  decide (u < v) &&
    ((((Program.num u).pack (.num v)).any (.const edges) pairEqual).run [] ||
      (((Program.num v).pack (.num u)).any (.const edges) pairEqual).run [])

private theorem adjacent_run (edges u v : Program Bits) (s : Bits) :
    (adjacent edges u v).run s =
      adjacency (edges.run s) (decodeNat (u.run s)) (decodeNat (v.run s)) := by
  simp only [adjacent, adjacency, canonical, Program.comp, Function.comp_apply,
    normalizeNat_eq_encode_decode, Program.lt, Program.and, Program.or, Program.any,
    Program.pack, Program.const, Program.num, decode_encodeNat]

private theorem adjacency_oriented (edges : Bits) {u v : ℕ} (h : adjacency edges u v) :
    u < v := by
  simp only [adjacency, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem adjacency_encode (es : List (ℕ × ℕ)) (u v : ℕ) :
    adjacency (bitEncode es) u v ↔ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  have h (a b : ℕ) : ((Program.num a |>.pack (.num b)).any (.const (bitEncode es))
      pairEqual).run [] ↔ (a, b) ∈ es := by
    change anyF (fun p q => pairEqual.run (delimit p ++ q))
      (delimit (encodeNat a) ++ encodeNat b) (bitEncode es) = true ↔ _
    rw [anyF_decode (bitDecode_bitEncode es)
      (Q := fun e : ℕ × ℕ => decide (e = (a, b))) (fun p e hp => ?_)]
    · simp
    · obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hp
      change some (decodeNat (firstFrame p)) = some e.1 at hd₁
      change some (decodeNat (afterFrame p)) = some e.2 at hd₂
      simp only [pairEqual, firstInput, restInput, Program.and, Program.eq, Program.first,
        Program.rest, Program.input, Program.comp, Function.comp_apply, id_eq,
        firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        Option.some.inj hd₁, Option.some.inj hd₂]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  simp only [adjacency, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h]

private def emitVariablePeriods (ctx a : Program Bits) : Program Bits :=
  let body (c var j : Program Bits) :=
    let m := c.first.count
    let u := var.first
    let k := var.rest
    (emitPeriod m u k j (.num 0)).pack ((emitPeriod m u k j (.num 1)).frame)
  (Shape.succWidth.emit restInput.first
    (body restInput.rest restInput.first firstInput)).comp (a.pack ctx)

private def emitPositivePeriods (ctx u : Program Bits) : Program Bits :=
  let m := ctx.first.count
  (.num 0 : Program Bits).pack ((.num 1 : Program Bits).pack
    ((emitPeriod m u (.num 0) (.num 0) (.num 0)).pack
      ((emitPeriod m u (.num 1) (.num 0) (.num 0)).pack
        (emitPeriod m u (.num 2) (.num 0) (.num 0)).frame)))

private def emitNegativePeriods (ctx e : Program Bits) : Program Bits :=
  let m := ctx.first.count
  let u := e.first
  let v := e.rest.first
  let k := e.rest.rest
  (.num 0 : Program Bits).pack ((adjacent ctx.rest u v).branch
    ((emitPeriod m u k (v.add (.num 1)) (.num 1)).pack
      (emitPeriod m v k (u.add (.num 1)) (.num 1)).frame) (.const []))

private def emitWorkerPeriods : Program Bits :=
  firstInput.head.branch (firstInput.tail.head.branch
    (emitNegativePeriods restInput firstInput.tail.tail)
    (emitPositivePeriods restInput firstInput.tail.tail))
    (emitVariablePeriods restInput firstInput.tail) |>.frame

private def emitTaskPeriods : Program Bits :=
  let m := restInput.first.count
  let t := firstInput
  let u := t.first.first.first
  let k := t.first.first.rest
  let j := t.first.rest
  let j' := j.add (.num 1)
  let next := (j'.lt (m.add (.num 1))).branch j' (.num 0)
  let b := t.rest
  let left := emitPeriod m u k j (.num 0)
  let right := emitPeriod m u k j (.num 1)
  let follow := emitPeriod m u k next (.num 0)
  ((b.eq (.num 0)).branch
    ((.num 0 : Program Bits).pack ((.num 1 : Program Bits).pack (left.pack right.frame)))
    (right.pack follow.frame)).frame

private def emitDemand : Program Bits :=
  let t := firstInput
  let u := t.first.first.first
  let k := t.first.first.rest
  let j := t.first.rest
  let occ := t.rest.eq (.num 0)
  let c := restInput.first
  let q := c.tail.tail
  let v₁ := q.first
  let v₂ := q.rest.first
  let k' := q.rest.rest
  let pos := (u.eq q).and (j.eq (.num 0))
  let neg := ((adjacent restInput.rest.rest v₁ v₂).and (k.eq k')).and
    (((u.eq v₁).and (j.eq (v₂.add (.num 1)))).or
      ((u.eq v₂).and (j.eq (v₁.add (.num 1)))))
  let one := (.num 1 : Program Bits).frame
  let zero := (.num 0 : Program Bits).frame
  c.head.branch (occ.branch (c.tail.head.branch (neg.branch one zero) (pos.branch one zero))
    zero) (((u.eq c.tail.first).and (k.eq c.tail.rest)).branch one zero)

private def emitInstance : Program Bits :=
  periodShape.bound firstInput |>.pack (workerShape.bound firstInput |>.pack
    (taskShape.bound firstInput |>.pack ((workerShape.emit firstInput emitWorkerPeriods).pack
      ((taskShape.emit firstInput emitTaskPeriods).pack
        (workerShape.emit firstInput ((taskShape.emit restInput.first emitDemand).frame))))))

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)

private theorem firstInput_delimit (w e : Bits) :
    firstInput.run (delimit w ++ e) = w :=
  firstFrame_delimit w e

private theorem restInput_delimit (w e : Bits) :
    restInput.run (delimit w ++ e) = e :=
  afterFrame_delimit w e

private theorem firstInput_length (w e : Bits) :
    (firstInput.run (delimit w ++ e)).length = w.length :=
  congrArg List.length (firstInput_delimit w e)

private theorem restInput_first_length (a w e : Bits) :
    (restInput.first.run (delimit a ++ (delimit w ++ e))).length = w.length := by
  simp only [restInput, Program.first, Program.rest, Program.comp, Program.input,
    Function.comp_apply, id_eq, afterFrame_delimit, firstFrame_delimit]

private theorem list_encoding {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α) :
    bitEncode (List.ofFn f) = (List.ofFn fun j => delimit (bitEncode (f j))).flatten := by
  simp only [bitEncode_eq_flatMap, List.flatMap_def, List.map_ofFn, Function.comp_def]

section
attribute [local simp] Program.comp Program.input Program.count Program.head Program.tail
  Program.first Program.rest Program.frame Program.add Program.mul Program.eq Program.lt
  Program.and Program.or Program.branch Program.pack Program.num Program.const Program.append
  firstInput restInput Shape.encode BinaryNatEncoding.bitEncode_nat

@[local simp] private theorem periodCode_left_val {m : ℕ} (b : Fin 2) :
    (periodCode m (.inl b)).val = b.val := rfl

attribute [local simp] periodCode_val

private theorem variable_periods_run (w e : Bits) (a : Var w.length) :
    (emitVariablePeriods restInput firstInput).run
        (delimit (varShape.encode w.length a) ++ (delimit w ++ e)) =
      bitEncode ((workerPeriods (fun u v => adjacency e u.val v.val) (.inl a)).map
        fun h => (periodCode w.length h).val) := by
  rcases a with ⟨u, k⟩
  rw [emitVariablePeriods, Program.run_comp, Program.run_pack, firstInput_delimit,
    restInput_delimit]
  rw [Shape.emit_run_at _ _ _ _ _ (restInput_first_length _ w e),
    workerPeriods, bitEncode_eq_flatMap,
    List.map_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_def, ← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (Shape.succWidth.index w.length).symm j = j := rfl
  simp [hj, emitPeriod]
  simpa only [Fin.val_zero, Fin.val_one, Nat.zero_add] using
    congrArg₂ (fun a b => delimit (encodeNat a) ++ delimit (encodeNat b))
      (periodCode_val u k j 0).symm (periodCode_val u k j 1).symm

private theorem worker_periods_run (w e : Bits) (c : Worker w.length) :
    emitWorkerPeriods.run (delimit (workerShape.encode w.length c) ++ (delimit w ++ e)) =
      delimit (bitEncode ((workerPeriods (fun u v => adjacency e u.val v.val) c).map
        fun h => (periodCode w.length h).val)) := by
  rcases c with a | (u | ⟨u, v, k⟩)
  · simp only [emitWorkerPeriods, Program.frame, Program.pack, Program.const,
      List.append_nil, Program.branch, Program.head, firstInput, Program.first,
      Program.input, Program.comp, Function.comp_apply, id_eq, firstFrame_delimit,
      Shape.encode, List.headD_cons, Bool.false_eq_true, ite_false]
    apply congrArg delimit
    unfold emitVariablePeriods
    simpa [emitVariablePeriods] using variable_periods_run w e a
  · simp [emitWorkerPeriods, emitPositivePeriods, emitPeriod, workerPeriods, fallback,
      literals, positive,
      bitEncode_cons, bitEncode_eq_flatMap ([] : List ℕ)]
  · by_cases he : adjacency e u.val v.val <;>
      simp [emitWorkerPeriods, emitNegativePeriods, emitPeriod, workerPeriods, fallback,
        literals, negative, adjacent_run,
        bitEncode_cons, bitEncode_eq_flatMap ([] : List ℕ), he]

private theorem task_periods_run (w e : Bits) (t : Task w.length) :
    emitTaskPeriods.run (delimit (taskShape.encode w.length t) ++ (delimit w ++ e)) =
      delimit (bitEncode ((taskPeriods t).map fun h => (periodCode w.length h).val)) := by
  rcases t with ⟨⟨⟨u, k⟩, j⟩, b⟩
  by_cases hn : j.val < w.length <;> fin_cases b <;>
    simp [emitTaskPeriods, emitPeriod, taskPeriods, advance, next,
      bitEncode_cons, bitEncode_eq_flatMap ([] : List ℕ), hn]

private theorem frameNat_ite (p : Prop) [Decidable p] (a b : ℕ) :
    delimit (encodeNat (if p then a else b)) =
      (if p then delimit (encodeNat a) else delimit (encodeNat b)) := by
  split <;> rfl

open Classical in
private theorem demand_run (w e : Bits) (c : Worker w.length) (t : Task w.length) :
    emitDemand.run (delimit (taskShape.encode w.length t) ++
        (delimit (workerShape.encode w.length c) ++ (delimit w ++ e))) =
      delimit (encodeNat (if demand (fun u v => adjacency e u.val v.val) c t then 1 else 0)) := by
  rcases t with ⟨⟨⟨u, k⟩, j⟩, b⟩
  rcases c with a | (v | ⟨v₁, v₂, k'⟩)
  · rcases a with ⟨v, k'⟩
    simp [emitDemand, demand, Fin.ext_iff, and_comm]; grind
  · have hp :
        (∃ r : Fin 2, (((u, k), j), r) ∈ literals (fun x y => adjacency e x.val y.val)
          (.inl v)) ↔ u = v ∧ j = 0 := by
      constructor
      · rintro ⟨r, hr⟩
        simp only [literals, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | hr | hr <;>
          exact ⟨congrArg (fun t : Task w.length => t.1.1.1) hr,
            congrArg (fun t : Task w.length => t.1.2) hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨0, ?_⟩
        fin_cases k <;> simp [literals, positive]
    by_cases hu : u.val = v.val <;> by_cases hj : j.val = 0 <;> fin_cases b <;>
      simp [emitDemand, demand, hp, hu, hj, ← Fin.val_inj]
  · have hn :
        (∃ r : Fin 2, (((u, k), j), r) ∈ literals (fun x y => adjacency e x.val y.val)
          (.inr (v₁, v₂, k'))) ↔ adjacency e v₁.val v₂.val ∧ k = k' ∧
            (u = v₁ ∧ j = v₂.succ ∨ u = v₂ ∧ j = v₁.succ) := by
      by_cases he : adjacency e v₁.val v₂.val
      · simp only [literals, he, ite_true, List.mem_cons, List.not_mem_nil, or_false, negative,
          Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨r, hr | hr⟩
          · exact ⟨hr.1.1.2, Or.inl ⟨hr.1.1.1, hr.1.2⟩⟩
          · exact ⟨hr.1.1.2, Or.inr ⟨hr.1.1.1, hr.1.2⟩⟩
        · rintro ⟨hk, h | h⟩
          · exact ⟨1, Or.inl ⟨⟨⟨h.1, hk⟩, h.2⟩, rfl⟩⟩
          · exact ⟨1, Or.inr ⟨⟨⟨h.1, hk⟩, h.2⟩, rfl⟩⟩
      · simp [literals, he]
    fin_cases b <;>
      simp [emitDemand, demand, hn, adjacent_run, ← Fin.val_inj, Fin.val_succ]
    simp only [frameNat_ite, and_assoc]

private theorem emitTable_run {α : Type} [BitstringEncoding α] (d : Shape)
    (clock body : Program Bits) (s : Bits) (m : ℕ) (hw : (clock.run s).length = m)
    (row : Fin (d.count m) → α)
    (hrow : ∀ i, body.run (delimit (d.encode m ((d.index m).symm i)) ++ s) =
      delimit (bitEncode (row i))) :
    (d.emit clock body).run s = bitEncode (List.ofFn row) := by
  rw [Shape.emit_run_at _ _ _ _ _ hw, list_encoding]
  exact congrArg List.flatten (congrArg List.ofFn (funext hrow))

open Classical in
private theorem emitRequirements_run (w e : Bits) (c : Worker w.length) :
    (taskShape.emit restInput.first emitDemand).run
      (delimit (workerShape.encode w.length c) ++ (delimit w ++ e)) =
      bitEncode (List.ofFn fun t : Fin (taskCount w.length) =>
        if demand (fun u v => adjacency e u.val v.val) c ((taskCode w.length).symm t)
          then 1 else (0 : ℕ)) := by
  apply emitTable_run taskShape restInput.first emitDemand _ _ (restInput_first_length _ w e)
  intro i
  rw [taskShape_index, BinaryNatEncoding.bitEncode_nat]
  exact demand_run w e c ((taskCode w.length).symm i)

open Classical in
private theorem emitInstance_run (w e : Bits) :
    emitInstance.run (delimit w ++ e) =
      bitEncode (instanceOf (fun u v : Fin w.length => adjacency e u.val v.val)) := by
  have hc : (workerShape.emit firstInput emitWorkerPeriods).run (delimit w ++ e) =
      bitEncode (List.ofFn fun c : Fin (workerCount w.length) =>
        (workerPeriods (fun u v => adjacency e u.val v.val) ((workerCode w.length).symm c)).map
          fun h => (periodCode w.length h).val) := by
    apply emitTable_run workerShape firstInput emitWorkerPeriods _ _ (firstInput_length w e)
    intro i
    rw [workerShape_index]
    exact worker_periods_run w e ((workerCode w.length).symm i)
  have ht : (taskShape.emit firstInput emitTaskPeriods).run (delimit w ++ e) =
      bitEncode (List.ofFn fun t : Fin (taskCount w.length) =>
        (taskPeriods ((taskCode w.length).symm t)).map fun h => (periodCode w.length h).val) := by
    apply emitTable_run taskShape firstInput emitTaskPeriods _ _ (firstInput_length w e)
    intro i
    rw [taskShape_index]
    exact task_periods_run w e ((taskCode w.length).symm i)
  have hm : (workerShape.emit firstInput ((taskShape.emit restInput.first emitDemand).frame)).run
        (delimit w ++ e) =
      bitEncode (List.ofFn fun c : Fin (workerCount w.length) =>
        List.ofFn fun t : Fin (taskCount w.length) =>
          if demand (fun u v => adjacency e u.val v.val)
            ((workerCode w.length).symm c) ((taskCode w.length).symm t) then 1 else (0 : ℕ)) := by
    apply emitTable_run workerShape firstInput _ _ _ (firstInput_length w e)
    intro i
    rw [workerShape_index]
    simp only [Program.frame, Program.pack, Program.const, List.append_nil]
    exact congrArg delimit (emitRequirements_run w e ((workerCode w.length).symm i))
  simp only [emitInstance, Program.pack, Shape.bound_run, firstInput_length, hc, ht, hm]
  rfl
end

open GraphColoring.Hardness (gad gad_good convF_encodeE colorable_target_iff reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)

private noncomputable def prepare : Program Bits :=
  (Program.input.size (Polynomial.C 4 * Polynomial.X)).pack
    ((⟨convF, isPolyTime_convF⟩ : Program Bits).rest.first)

private theorem prepare_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    prepare.run (encodeE n es) =
      delimit (List.replicate (4 * (encodeE n es).length) false) ++ bitEncode (gad n es) := by
  simp only [prepare, Program.pack, Program.size, Program.comp, Program.input, Function.comp_apply,
    id_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Program.rest, Program.first,
    convF_encodeE]
  congr 1
  change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
  rw [afterFrame_delimit, firstFrame_delimit]

private theorem bounded_by_encoding (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ 4 * (encodeE n es).length := by
  have h : es.length ≤
      (es.flatMap fun e => List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append,
        List.length_replicate] at *
      omega
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem schedule_iff_colProper {m : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    Nonempty (Schedule (fun u v : Fin m => adjacency (bitEncode es) u.val v.val)) ↔
      ∃ f, ColProper f es := by
  have ho (u v : Fin m) : adjacency (bitEncode es) u.val v.val → u < v :=
    adjacency_oriented _
  constructor
  · rintro ⟨s⟩
    obtain ⟨f, hf⟩ := coloring_of_schedule ho s
    refine ⟨fun u => if h : u < m then f ⟨u, h⟩ else 0, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv⟩ := hb (u, v) he
    simp only [hu, hv, dite_true]
    rcases lt_or_gt_of_ne huv with h | h
    · exact hf ⟨u, hu⟩ ⟨v, hv⟩ ((adjacency_encode _ _ _).2 ⟨h, Or.inl he⟩)
    · exact (hf ⟨v, hv⟩ ⟨u, hu⟩ ((adjacency_encode _ _ _).2 ⟨h, Or.inr he⟩)).symm
  · rintro ⟨f, hf⟩
    refine ⟨schedule_of_coloring ho (fun u => f u.val) (fun u v h => ?_)⟩
    rcases ((adjacency_encode _ _ _).1 h).2 with h | h
    · exact hf _ h
    · exact (hf _ h).symm

private noncomputable def convertGraph := emitInstance.comp prepare

private theorem convertGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = timetableDesignDec (convertGraph.run (encodeE n es)) := by
  have hbounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := (gad_good n es n le_rfl hbounds).2 e he
    exact ⟨hu, hv, hne⟩
  have hr := bounded_by_encoding n es
  have hg' : ∀ e ∈ gad n es, e.1 < 4 * (encodeE n es).length ∧
      e.2 < 4 * (encodeE n es).length ∧ e.1 ≠ e.2 :=
    fun e h => ⟨(hg e h).1.trans_le hr, (hg e h).2.1.trans_le hr, (hg e h).2.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  change _ ↔ timetableDesignDec (emitInstance.run (prepare.run (encodeE n es))) = true
  rw [prepare_encode, emitInstance_run]
  simp only [timetableDesignDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_instanceOf,
    true_and, feasible_instanceOf]
  rw [List.length_replicate, schedule_iff_colProper hg', ← colorable_iff_exists_colProper hg]
  exact ⟨fun h => (colorable_target_iff hb).2 h.2,
    fun h => ⟨hbounds, (colorable_target_iff hb).1 h⟩⟩

/-- **SAT reduces to TIMETABLE DESIGN.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS19]; Even, Itai, and Shamir
(1976). -/
public theorem satDec_polyManyOneRed_timetableDesign :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec timetableDesignDec
    := by
  refine ⟨convertGraph.run ∘ reduceCol, isPolyTime_reduceCol.comp convertGraph.time, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
