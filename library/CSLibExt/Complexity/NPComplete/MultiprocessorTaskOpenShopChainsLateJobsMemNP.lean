/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import Mathlib.Data.List.Nodup

/-!
# Unit-time multiprocessor-task open shop with chains and a bound on late jobs

Rank the occupied time slots to obtain a small table of start times. Two unit operations
conflict exactly when their starts agree, and a job meets its due date exactly when every
start precedes that date. A list covering the late jobs lets the verifier compare their
number with the binary bound by counting frames. The schedule itself rules out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

open MultiprocessorTaskOpenShopChainsTardiness (MultiprocessorTaskOpenShopChainsTardinessInstance
  dueDate)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule
  IsMPTOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open F3UnitChainsLateJobs (ChainsWellFormed)
open BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Decoded.Reads (getD ltLen)

private abbrev Bits := List Bool

/-! ### Binary indices for the bounded loops

Each auxiliary row pairs a binary index with padding. To check that the indices cover a
list, start at its length and require a predecessor for each positive index. The predecessor
is verified by counting the same padding with and without one extra frame. This does not
need a counter running up to the value of an arbitrary binary input.
-/

private abbrev Indices := List (ℕ × List ℕ)

private def Closed (r : Indices) : Prop :=
  ∀ e ∈ r, 0 < e.1 → ∃ p ∈ r, p.2.length = p.1 ∧ (0 :: p.2).length = e.1

private def Covers (r : Indices) (n : ℕ) : Prop := ∃ e ∈ r, n = e.1

private def over (r : Indices) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ r, e.1 < n → P e.1

private theorem over_iff {r : Indices} {n : ℕ} (hr : Closed r) (hn : Covers r n)
    {P : ℕ → Prop} : over r n P ↔ ∀ i : Fin n, P i := by
  refine ⟨fun h i => ?_, fun h e _ he => h ⟨_, he⟩⟩
  have aux : ∀ m, i.val ≤ m → Covers r m → Covers r i.val := by
    intro m him
    induction him with
    | refl => exact id
    | step h ih =>
      rintro ⟨e, he, eq⟩
      obtain ⟨p, hp, hl, hs⟩ := hr e he (by omega)
      exact ih ⟨p, hp, by rw [List.length_cons] at hs; omega⟩
  obtain ⟨e, he, hi⟩ := aux n i.isLt.le hn
  rw [hi]
  exact h e he (hi ▸ i.isLt)

private abbrev Inst := MultiprocessorTaskOpenShopChainsTardinessInstance
private abbrev Cert := Indices × List (List ℕ) × List ℕ
private abbrev Data := Inst × Cert

private def indexCheck (i : Inst) (r : Indices) : Prop :=
  Closed r ∧ Covers r i.2.1.length ∧ Covers r i.2.2.1.length ∧ Covers r i.2.2.2.1.length

private def uniqueKeys {B C : Type} (r : Indices) (l : List B) (d : B) (key : B → C) : Prop :=
  over r l.length fun j => over r l.length fun k => key (l.getD j d) = key (l.getD k d) → j = k

private theorem uniqueKeys_iff {B C : Type} {r : Indices} {l : List B} {d : B} {key : B → C}
    (hr : Closed r) (hl : Covers r l.length) : uniqueKeys r l d key ↔ (l.map key).Nodup := by
  simp only [uniqueKeys, over_iff hr hl, List.nodup_iff_injective_getElem, Function.Injective,
    List.getD_eq_getElem _ _ (Fin.isLt _), List.getElem_map, Fin.ext_iff]
  simp only [Fin.forall_iff, List.length_map]

private def stageCheck (i : Inst) (r : Indices) : Prop :=
  0 < i.2.1.length ∧ (∀ m ∈ i.2.1, ∀ a ∈ m, a < i.1) ∧ uniqueKeys r i.2.1 [] List.toFinset

private def jobCheck (i : Inst) (r : Indices) : Prop :=
  0 < i.2.2.1.length ∧ ∀ j ∈ i.2.2.1,
    (∃ e ∈ r, j.1.length = e.1 ∧ i.2.1.length = e.1) ∧ ∀ p ∈ j.1, p = 1

private def arcCheck (i : Inst) (r : Indices) : Prop :=
  uniqueKeys r i.2.2.2.1 (0, 0) id ∧
    (∀ a ∈ i.2.2.2.1, a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) ∧
    (∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.1 = b.1 → a.2 = b.2) ∧
    (∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.2 = b.2 → a.1 = b.1)

-- A short table still determines a total schedule: missing entries start at zero.
private def start (w : Cert) (j s : ℕ) := (w.2.1.getD j []).getD s 0

private def pairCheck (i : Inst) (w : Cert) (j s k t : ℕ) : Prop :=
  (start w j s = start w k t → (j = k → s = t) ∧
    ((∃ a ∈ i.2.1.getD s [], a ∈ i.2.1.getD t []) → j = k ∧ s = t)) ∧
  ((∃ a ∈ i.2.2.2.1, a.1 = j ∧ a.2 = k) → start w j s < start w k t)

private def operationCheck (i : Inst) (w : Cert) : Prop :=
  over w.1 i.2.2.1.length fun j => over w.1 i.2.1.length fun s =>
    (¬ start w j s < (i.2.2.1.getD j ([], 0)).2 → j ∈ w.2.2) ∧
    over w.1 i.2.2.1.length fun k => over w.1 i.2.1.length fun t => pairCheck i w j s k t

private def check (q : Data) : Prop :=
  indexCheck q.1 q.2.1 ∧ q.1.1 = 2 ∧ stageCheck q.1 q.2.1 ∧ jobCheck q.1 q.2.1 ∧
    arcCheck q.1 q.2.1 ∧ operationCheck q.1 q.2 ∧ ¬q.1.2.2.2.2 < q.2.2.2.length

/-! ### Polynomial running time of the checks -/

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem Checks.covers {f : A → List B} {r : A → Indices} (h : Reads r) (l : Reads f) :
    Checks (fun a => Covers (r a) (f a).length) := by
  unfold Covers
  apply Checks.any h
  exact Checks.lengthEq l.lift Reads.self.snd.fst

private theorem Checks.over {f : A → List B} {r : A → Indices} {P : A → ℕ → Prop}
    (h : Reads r) (l : Reads f) (k : Checks (fun p : A × (ℕ × List ℕ) => P p.1 p.2.1)) :
    Checks (fun a => over (r a) (f a).length (P a)) := by
  unfold MultiprocessorTaskOpenShopChainsLateJobs.over
  apply Checks.all h
  exact Checks.imp (ltLen Reads.self.snd.fst l.lift) k

private theorem Checks.sameSet {f g : A → List ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => (f a).toFinset = (g a).toFinset) := by
  have sub {u v : A → List ℕ} (hu : Reads u) (hv : Reads v) :
      Checks (fun a => (u a).toFinset ⊆ (v a).toFinset) := by
    simp only [Finset.subset_iff, List.mem_toFinset]
    apply Checks.all hu
    exact Checks.mem Reads.self.snd hv.lift
  simpa only [le_antisymm_iff] using (sub h k).and (sub k h)

private theorem Reads.start {w : A → Cert} {j s : A → ℕ} (h : Reads w) (hj : Reads j)
    (hs : Reads s) : Reads (fun a => start (w a) (j a) (s a)) :=
  getD (getD h.snd.fst hj []) hs 0

end

private theorem testsIndex : Checks (fun q : Data => indexCheck q.1 q.2.1) := by
  have i := (Reads.self (α := Data)).fst
  have r := (Reads.self (α := Data)).snd.fst
  refine Checks.and ?_ ((Checks.covers r i.snd.fst).and ((Checks.covers r i.snd.snd.fst).and
    (Checks.covers r i.snd.snd.snd.fst)))
  unfold Closed
  apply Checks.all r
  apply Checks.imp (Checks.lt (.const 0) Reads.self.snd.fst)
  apply Checks.any r.lift
  exact (Checks.lengthEq Reads.self.snd.snd Reads.self.snd.fst).and
    (Checks.lengthEq (Decoded.Reads.cons (Reads.const 0) Reads.self.snd.snd) Reads.self.fst.snd.fst)

private theorem testsStage : Checks (fun q : Data => stageCheck q.1 q.2.1) := by
  have i := (Reads.self (α := Data)).fst
  have r := (Reads.self (α := Data)).snd.fst
  have m := i.snd.fst
  unfold stageCheck uniqueKeys
  refine Checks.and (ltLen (Reads.const 0) m) (Checks.and ?_ ?_)
  · apply Checks.all m
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd i.fst.lift.lift
  · apply Checks.over r m
    apply Checks.over r.lift m.lift
    exact (Checks.sameSet (getD m.lift.lift Reads.self.fst.snd.fst [])
      (getD m.lift.lift Reads.self.snd.fst [])).imp
        (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem testsJob : Checks (fun q : Data => jobCheck q.1 q.2.1) := by
  have i := (Reads.self (α := Data)).fst
  have r := (Reads.self (α := Data)).snd.fst
  have j := i.snd.snd.fst
  unfold jobCheck
  apply Checks.and (ltLen (Reads.const 0) j)
  apply Checks.all j
  apply Checks.and
  · apply Checks.any r.lift
    exact (Checks.lengthEq Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (Checks.lengthEq i.snd.fst.lift.lift Reads.self.snd.fst)
  · apply Checks.all Reads.self.snd.fst
    exact Checks.eq Reads.self.snd (.const 1)

private theorem testsArc : Checks (fun q : Data => arcCheck q.1 q.2.1) := by
  have i := (Reads.self (α := Data)).fst
  have r := (Reads.self (α := Data)).snd.fst
  have a := i.snd.snd.snd.fst
  have j := i.snd.snd.fst
  unfold arcCheck uniqueKeys
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_))
  · apply Checks.over r a
    apply Checks.over r.lift a.lift
    have q := Reads.self (α := (Data × (ℕ × List ℕ)) × (ℕ × List ℕ))
    refine Checks.imp ?_ (Checks.eq q.fst.snd.fst q.snd.fst)
    simp only [id_eq, Prod.ext_iff]
    have x := getD a.lift.lift q.fst.snd.fst (0, 0)
    have y := getD a.lift.lift q.snd.fst (0, 0)
    exact (Checks.eq (Reads.fst x) (Reads.fst y)).and (Checks.eq (Reads.snd x) (Reads.snd y))
  · apply Checks.all a
    exact Checks.and (ltLen Reads.self.snd.fst j.lift) (ltLen Reads.self.snd.snd j.lift)
  · apply Checks.all a
    apply Checks.all a.lift
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).imp
      (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)
  · apply Checks.all a
    apply Checks.all a.lift
    exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd).imp
      (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem testsPair {A : Type} [BitstringEncoding A] {i : A → Inst} {w : A → Cert}
    {j s k t : A → ℕ} (hi : Reads i) (hw : Reads w) (hj : Reads j) (hs : Reads s)
    (hk : Reads k) (ht : Reads t) :
    Checks (fun a => pairCheck (i a) (w a) (j a) (s a) (k a) (t a)) := by
  have x := Reads.start hw hj hs
  have y := Reads.start hw hk ht
  have m := hi.snd.fst
  unfold pairCheck
  have jobs := Checks.eq hj hk
  have stages := Checks.eq hs ht
  apply Checks.and
  · apply (Checks.eq x y).imp
    apply Checks.and (jobs.imp stages)
    refine Checks.imp ?_ (jobs.and stages)
    apply Checks.any (getD m hs [])
    exact Checks.mem Reads.self.snd (Reads.lift (getD m ht []))
  · refine Checks.imp ?_ (Checks.lt x y)
    apply Checks.any hi.snd.snd.snd.fst
    exact (Checks.eq Reads.self.snd.fst hj.lift).and (Checks.eq Reads.self.snd.snd hk.lift)

private theorem testsOperations : Checks (fun q : Data => operationCheck q.1 q.2) := by
  have i := (Reads.self (α := Data)).fst
  have w := (Reads.self (α := Data)).snd
  have j := i.snd.snd.fst
  have m := i.snd.fst
  unfold operationCheck
  apply Checks.over w.fst j
  apply Checks.over w.fst.lift m.lift
  apply Checks.and
  · exact (Checks.lt (Reads.start w.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst)
      (Reads.snd (getD j.lift.lift Reads.self.fst.snd.fst ([], 0)))).not.imp
        (Checks.mem Reads.self.fst.snd.fst w.snd.snd.lift.lift)
  · apply Checks.over w.fst.lift.lift j.lift.lift
    apply Checks.over w.fst.lift.lift.lift m.lift.lift.lift
    exact testsPair i.lift.lift.lift.lift w.lift.lift.lift.lift Reads.self.fst.fst.fst.snd.fst
      Reads.self.fst.fst.snd.fst Reads.self.fst.snd.fst Reads.self.snd.fst

private theorem testsCheck : Checks check := by
  have q := Reads.self (α := Data)
  have limit := Checks.not (ltLen q.fst.snd.snd.snd.snd q.snd.snd.snd)
  exact testsIndex.and ((Checks.eq q.fst.fst (.const 2)).and (testsStage.and
    (testsJob.and (testsArc.and (testsOperations.and limit)))))

/-! ### Correctness on decoded inputs -/

private abbrev Job (i : Inst) := Fin i.2.2.1.length
private abbrev Stage (i : Inst) := Fin i.2.1.length
private abbrev Schedule (i : Inst) := Job i → Stage i → ℕ

private def valid (i : Inst) (σ : Schedule i) :=
  IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ

private def late (i : Inst) (σ : Schedule i) :=
  Finset.univ.filter fun j => dueDate i j < completionTime (fun _ _ => 1) σ j

private theorem mem_late {i : Inst} {σ : Schedule i} {j : Job i} :
    j ∈ late i σ ↔ ∃ s, ¬ σ j s < dueDate i j := by
  simp only [late, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_le, completionTime, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const, Nat.succ_le_iff, not_forall]

private theorem valid_iff {i : Inst} {σ : Schedule i} : valid i σ ↔
    ∀ j s k t, (σ j s = σ k t → (j = k → s = t) ∧
      ((∃ a ∈ i.2.1.get s, a ∈ i.2.1.get t) → j = k ∧ s = t)) ∧
      (Prec i.2.2.2.1 j k → σ j s < σ k t) := by
  simp only [valid, IsMPTOpenShopPrecedenceSchedule, IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_const, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨hjob, hmach⟩, hp⟩ j s k t
    refine ⟨fun he => ⟨?_, ?_⟩, fun h => hp j k h t s⟩
    · rintro rfl
      exact of_not_not fun hn => hjob j s t hn he
    · intro ha
      exact Prod.mk.inj (of_not_not fun hn => hmach j s k t hn ha he)
  · intro h
    refine ⟨⟨?_, ?_⟩, fun j k hp t s => (h j s k t).2 hp⟩
    · exact fun j s t hn he => hn (((h j s j t).1 he).1 rfl)
    · exact fun j s k t hn ha he => hn (Prod.ext (((h j s k t).1 he).2 ha).1
        (((h j s k t).1 he).2 ha).2)

private theorem operationCheck_iff {i : Inst} {w : Cert} (hr : indexCheck i w.1)
    {σ : Schedule i} (hσ : ∀ (j : Job i) (s : Stage i), start w j s = σ j s) :
    operationCheck i w ↔ valid i σ ∧ ∀ j ∈ late i σ, j.val ∈ w.2.2 := by
  have arc (j k : Job i) : (∃ a ∈ i.2.2.2.1, a.1 = j.val ∧ a.2 = k.val) ↔
      Prec i.2.2.2.1 j k := by simp [Prec, Prod.exists]
  simp only [operationCheck, over_iff hr.1 hr.2.1, over_iff hr.1 hr.2.2.1, pairCheck,
    List.getD_eq_getElem _ _ (Fin.isLt _), hσ, valid_iff, arc, mem_late, dueDate,
    List.get_eq_getElem, Fin.val_inj]
  constructor
  · intro h
    exact ⟨fun j s => (h j s).2, fun j ⟨s, hs⟩ => (h j s).1 hs⟩
  · rintro ⟨hp, hl⟩ j s
    exact ⟨fun hs => hl j ⟨s, hs⟩, hp j s⟩

-- Every chain arc strictly increases the time at the first stage. There is a first
-- stage, and the endpoints are checked before using the resulting ranking.
private theorem acyclic {i : Inst} {σ : Schedule i} (hs : 0 < i.2.1.length)
    (ha : ∀ a ∈ i.2.2.2.1, a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) (hv : valid i σ) :
    ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.2.1) j j := by
  let rank (j : ℕ) := if hj : j < i.2.2.1.length then σ ⟨j, hj⟩ ⟨0, hs⟩ else 0
  have step (j k : ℕ) (h : (j, k) ∈ i.2.2.2.1) : rank j < rank k := by
    obtain ⟨hj, hk⟩ := ha (j, k) h
    change j < _ at hj
    change k < _ at hk
    simp only [rank, dite_eq_left hj, dite_eq_left hk]
    exact (valid_iff.mp hv _ _ _ _).2 h
  have path {j k : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.2.1) j k) :
      rank j < rank k := by
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact ih.trans (step _ _ h)
  exact fun j h => (lt_irrefl (rank j)) (path h)

private theorem formation_iff {i : Inst} {r : Indices} {σ : Schedule i} (hr : indexCheck i r)
    (hv : valid i σ) :
    (i.1 = 2 ∧ stageCheck i r ∧ jobCheck i r ∧ arcCheck i r) ↔ WellFormed i := by
  have unit (j : List ℕ × ℕ) : (∃ e ∈ r, j.1.length = e.1 ∧ i.2.1.length = e.1) ↔
      j.1.length = i.2.1.length := by
    obtain ⟨e, he, h⟩ := hr.2.1
    exact ⟨fun ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm, fun h' => ⟨e, he, h'.trans h, h⟩⟩
  simp only [stageCheck, jobCheck, arcCheck, unit, uniqueKeys_iff hr.1 hr.2.1,
    uniqueKeys_iff hr.1 hr.2.2.2, List.map_id, WellFormed,
    MultiprocessorTaskOpenShopChainsTardiness.WellFormed, StagesWellFormed,
    UnitJobs, List.forall_mem_map, ChainsWellFormed, ← List.length_pos_iff]
  constructor
  · rintro ⟨h₂, ⟨hs, hm⟩, ⟨hj, hu⟩, hn, ha, hf, hg⟩
    exact ⟨⟨h₂, ⟨hs, hm⟩, hu, hn, ha, fun a h b k e => Prod.ext e (hf a h b k e),
      fun a h b k e => Prod.ext (hg a h b k e) e, acyclic hs ha hv⟩, hj⟩
  · rintro ⟨⟨h₂, hs, hu, hn, ha, hf, hg, -⟩, hj⟩
    exact ⟨h₂, hs, ⟨hj, hu⟩, hn, ha, fun a h b k e => congrArg Prod.snd (hf a h b k e),
      fun a h b k e => congrArg Prod.fst (hg a h b k e)⟩

private theorem sound {i : Inst} {w : Cert} (h : check (i, w)) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsLateJobsFeasible i := by
  obtain ⟨hr, h₂, hs, hj, ha, ho, hk⟩ := h
  let σ : Schedule i := fun j s => start w j s
  obtain ⟨hv, hl⟩ := (operationCheck_iff (σ := σ) hr (fun _ _ => rfl)).mp ho
  refine ⟨(formation_iff hr hv).mp ⟨h₂, hs, hj, ha⟩, σ, hv, ?_⟩
  calc
    (late i σ).card ≤ w.2.2.toFinset.card := Finset.card_le_card_of_injOn Fin.val
      (fun j hj => List.mem_toFinset.mpr (hl j hj)) (fun _ _ _ _ => Fin.ext)
    _ ≤ w.2.2.length := List.toFinset_card_le _
    _ ≤ i.2.2.2.2 := le_of_not_gt hk

/-! ### Removing idle slots and writing a short certificate -/

private theorem compress {i : Inst} {σ : Schedule i} (hv : valid i σ) :
    ∃ τ : Schedule i, valid i τ ∧ late i τ ⊆ late i σ ∧
      ∀ j s, τ j s < i.2.2.1.length * i.2.1.length := by
  let times := Finset.univ.image (fun p : Job i × Stage i => σ p.1 p.2)
  let before (t : ℕ) := times.filter (· < t)
  have mem (j : Job i) (s : Stage i) : σ j s ∈ times :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  let τ : Schedule i := fun j s => (before (σ j s)).card
  have mono {j s k t} (h : σ j s < σ k t) : τ j s < τ k t := by
    apply Finset.card_lt_card
    refine ⟨fun _ hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      lt_trans (Finset.mem_filter.mp hx).2 h⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem j s, h⟩))).2
  refine ⟨τ, valid_iff.mpr ?_, ?_, ?_⟩
  · intro j s k t
    have hp := valid_iff.mp hv j s k t
    refine ⟨fun he => hp.1 ?_, fun h => mono (hp.2 h)⟩
    exact le_antisymm (not_lt.mp fun h => (mono h).ne he.symm)
      (not_lt.mp fun h => (mono h).ne he)
  · intro j hj
    obtain ⟨s, hs⟩ := mem_late.mp hj
    have hle : τ j s ≤ σ j s := by
      rw [← Finset.card_range (σ j s)]
      exact Finset.card_le_card fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    exact mem_late.mpr ⟨s, fun h => hs (hle.trans_lt h)⟩
  · intro j s
    have hlt : before (σ j s) ⊂ times :=
      ⟨Finset.filter_subset _ _, fun h => lt_irrefl _ (Finset.mem_filter.mp (h (mem j s))).2⟩
    apply (Finset.card_lt_card hlt).trans_le
    simpa [Job, Stage] using (Finset.card_image_le (s := Finset.univ)
      (f := fun p : Job i × Stage i => σ p.1 p.2))

private def indices (n : ℕ) : Indices :=
  (List.range (n + 1)).map fun k => (k, List.replicate k 0)

private theorem indices_closed (n : ℕ) : Closed (indices n) := by
  intro e he h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k =>
    exact ⟨(k, List.replicate k 0), List.mem_map.mpr ⟨k,
      List.mem_range.mpr (Nat.lt_of_succ_lt (List.mem_range.mp hk)), rfl⟩, by simp⟩

private theorem indices_cover {n k : ℕ} (h : k ≤ n) : Covers (indices n) k :=
  ⟨(k, List.replicate k 0), List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le h),
    rfl⟩, rfl⟩

private theorem indices_check {x : Bits} {i : Inst} (h : bitDecode x = some i) :
    indexCheck i (indices x.length) := by
  have h₁ := (decode_pair_fields h).2
  have h₂ := (decode_pair_fields h₁).2
  have l₁ := length_afterFrame_le x
  have l₂ := length_afterFrame_le (afterFrame x)
  exact ⟨indices_closed _, indices_cover (decoded_middle_list_length_le h),
    indices_cover ((decoded_middle_list_length_le h₁).trans l₁),
    indices_cover ((decoded_middle_list_length_le h₂).trans (l₂.trans l₁))⟩

private noncomputable def certificate (n : ℕ) (i : Inst) (σ : Schedule i) : Cert :=
  (indices n, List.ofFn fun j => List.ofFn (σ j), (late i σ).toList.map Fin.val)

private theorem complete {x : Bits} {i : Inst} {σ : Schedule i} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hv : valid i σ) (hk : (late i σ).card ≤ i.2.2.2.2) :
    check (i, certificate x.length i σ) := by
  have hr := indices_check hx
  obtain ⟨h₂, hs, hj, ha⟩ := (formation_iff hr hv).mpr hw
  refine ⟨hr, h₂, hs, hj, ha, ?_, by simpa [certificate] using hk⟩
  apply (operationCheck_iff (σ := σ) hr _).mpr
  · exact ⟨hv, fun j h => List.mem_map.mpr ⟨j, Finset.mem_toList.mpr h, rfl⟩⟩
  · intro j s
    simp [start, certificate, List.getD_eq_getElem?_getD, j.isLt, s.isLt]

private theorem certificate_bound {x : Bits} {i : Inst} {σ : Schedule i}
    (hx : bitDecode x = some i) (ht : ∀ j s, σ j s < i.2.2.1.length * i.2.1.length) :
    (bitEncode (certificate x.length i σ)).length ≤ 50 * (x.length + 1) ^ 4 := by
  let m := x.length + 1
  have hpos : 1 ≤ m := Nat.succ_pos _
  have hj : i.2.2.1.length ≤ m := ((decoded_middle_list_length_le (decode_pair_fields hx).2).trans
    (length_afterFrame_le x)).trans (Nat.le_succ _)
  have hs : i.2.1.length ≤ m := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  have hi : (bitEncode (indices x.length)).length ≤
      m * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1) := by
    refine Decoded.list_bound (m := m) (a := 2 * m + 1 + m * (2 * m + 1))
      (by simp [indices, m]) ?_
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' : k < m := List.mem_range.mp hk
    have hp := bounded_nat_list_encode_length_le (List.replicate k 0) m
      (by simpa using hk'.le) (by simp [m])
    have hl : k.size ≤ m := Nat.size_le.mpr (hk'.trans Nat.lt_two_pow_self)
    exact Decoded.pair_bound (by rwa [BinaryNatEncoding.length_bitEncode]) hp
  have hrows : (bitEncode (List.ofFn fun j => List.ofFn (σ j))).length ≤
      m * (2 * (m * (2 * (m * m) + 1)) + 1) := by
    refine Decoded.list_bound (m := m) (a := m * (2 * (m * m) + 1)) (by simpa using hj) ?_
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_nat_encode_length_le _ (m * m) ?_).trans (Nat.mul_le_mul_right _ (by
      simpa using hs))
    intro a ha
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le.mpr (((ht j s).trans_le (Nat.mul_le_mul hj hs)).trans Nat.lt_two_pow_self)
  have hl := bounded_nat_list_encode_length_le ((late i σ).toList.map Fin.val) m (by
    rw [List.length_map, Finset.length_toList]
    exact (late i σ).card_le_univ.trans (by simpa [Job] using hj)) (by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact j.isLt.trans_le hj)
  change (delimit (bitEncode (indices x.length)) ++
    (delimit (bitEncode (List.ofFn fun j => List.ofFn (σ j))) ++
      bitEncode ((late i σ).toList.map Fin.val))).length ≤ 50 * m ^ 4
  simp only [List.length_append, length_delimit]
  have h₂ := Nat.le_mul_of_pos_right m hpos
  have h₃ := Nat.le_mul_of_pos_right (m * m) hpos
  have h₄ := Nat.le_mul_of_pos_right (m * m * m) hpos
  nlinarith

/-- **`OMPT2|chains; p_ij = 1|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsLateJobs_mem_NP :
    multiprocessorTaskOpenShopChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Inst := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsLateJobsFeasible i)
    (check := fun i c => check (i, c)) hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 4)
    (fun x => ?_) testsCheck (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [multiprocessorTaskOpenShopChainsLateJobsDec, hx]
  · obtain ⟨hw, σ, hs, hk⟩ := hg
    obtain ⟨τ, ht, hl, hb⟩ := compress (i := i) (σ := σ) hs
    refine ⟨certificate x.length i τ, complete hx hw ht ((Finset.card_le_card hl).trans hk), ?_⟩
    simpa using certificate_bound (i := i) (σ := τ) hx hb

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs
