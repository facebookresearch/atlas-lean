/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP

The certificate lists start and finish times and cumulative charges in **task index order**.
A separate list of indices lets the verifier quantify over tasks by looping over frames. Checking
closure under predecessors from the task count ensures that no index is missing. Repetitions
are harmless: the sum check uses the charge vector, not the list of indices.

For each task we test whether some earlier task has a different compiler and no intervening
start. Only then is the arriving compiler's cost charged. Times and costs stay in binary;
the verifier never loops up to a deadline or the budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open SequencingWithDeadlinesAndSetUpTimes (Task taskLength deadline compiler IsOneProcessorSchedule)
open ResourceConstrainedScheduling (polyAddEq size_decodeNat_le length_encode_loads_le)

private abbrev Instance := SequencingWithDeadlinesAndChangeoverCostsInstance
private abbrev Bits := List Bool

/-- Task count, indices, time intervals and cumulative charges. -/
private abbrev Cert := ℕ × List ℕ × List (ℕ × ℕ) × List ℕ

/-! ### Quantifying over all task indices -/

private def hasPrev (r j : Bits) : Bool :=
  decide (decodeNat j = 0) || anyF (fun a b => decide (decodeNat b + 1 = decodeNat a)) j r

private def indexCheck (n r tasks : Bits) : Bool :=
  allF (fun ts j => frameLt j ts) tasks r && allF hasPrev r (delimit n ++ r)

private theorem indexCheck_iff {n r tasks : Bits} {m : ℕ} {L : List ℕ}
    {ts : List (ℕ × ℕ × ℕ)} (hn : decodeNat n = m) (hr : bitDecode r = some L)
    (ht : bitDecode tasks = some ts) (hm : ts.length = m) :
    indexCheck n r tasks = true ↔ ∀ j, j ∈ L ↔ j < m := by
  have hd : bitDecode (α := List ℕ) (delimit n ++ r) = some (m :: L) := by
    rw [decode_list_delimit, hr, show bitDecode (α := ℕ) n = some m from congrArg some hn]
    rfl
  unfold indexCheck
  rw [allF_decode (Q := fun j => decide (j < m)) hr (fun b j h => by
        rw [frameLt_decode ht, Option.some.inj h, hm]),
    allF_decode (Q := fun j => decide (j = 0) || L.any fun k => decide (k + 1 = j)) hd
      (fun b j h => by
        rw [hasPrev, anyF_decode (Q := fun k => decide (k + 1 = j)) hr (fun p k hp => by
          rw [Option.some.inj hp, Option.some.inj h]), Option.some.inj h])]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.any_eq_true, List.mem_cons]
  constructor
  · rintro ⟨hl, hp⟩ j
    refine ⟨hl j, fun hj => ?_⟩
    have aux : ∀ k, k ≤ m → k = m ∨ k ∈ L := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact .inl rfl
      | of_succ k _ ih =>
        obtain ⟨a, ha, he⟩ := (hp _ ih).resolve_left (Nat.succ_ne_zero _)
        exact .inr (Nat.succ.inj he ▸ ha)
    exact (aux j hj.le).resolve_left hj.ne
  · intro h
    refine ⟨fun j hj => (h j).1 hj, fun j hj => ?_⟩
    rw [h] at hj
    cases j with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k, (h k).2 (by omega), rfl⟩

/-- Every task has a representative frame and every frame represents a task. -/
private def Covers (r : Bits) (n : ℕ) : Prop :=
  ∃ bs, undelimitBlocks r = some bs ∧ ∀ j, (∃ b ∈ bs, decodeNat b = j) ↔ j < n

private theorem covers_of_indices {r : Bits} {L : List ℕ} {n : ℕ} (hr : bitDecode r = some L)
    (h : ∀ j, j ∈ L ↔ j < n) : Covers r n := by
  have hm := hr
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some L at hm
  obtain ⟨bs, hb, _⟩ := Option.bind_eq_some_iff.mp hm
  refine ⟨bs, hb, fun j => ?_⟩
  have he := anyF_decode (P := fun _ b => decide (decodeNat b = j)) (c := [])
    (Q := fun a => decide (a = j)) hr (fun b a ha => by rw [Option.some.inj ha])
  simpa [anyF, hb, h] using congrArg (· = true) he

private theorem Covers.all {r c : Bits} {n : ℕ} {P : Bits → Bits → Bool} {Q : Fin n → Prop}
    (h : Covers r n) (he : ∀ b (j : Fin n), decodeNat b = j.val → (P c b = true ↔ Q j)) :
    allF P c r = true ↔ ∀ j, Q j := by
  obtain ⟨bs, hb, h⟩ := h
  simp only [allF, hb, List.all_eq_true]
  constructor
  · intro hp j
    obtain ⟨b, hmem, heq⟩ := (h j).2 j.isLt
    exact (he b j heq).1 (hp b hmem)
  · intro hq b hmem
    exact (he b ⟨_, (h _).1 ⟨b, hmem, rfl⟩⟩ rfl).2 (hq _)

private theorem Covers.any {r c : Bits} {n : ℕ} {P : Bits → Bits → Bool} {Q : Fin n → Prop}
    (h : Covers r n) (he : ∀ b (j : Fin n), decodeNat b = j.val → (P c b = true ↔ Q j)) :
    anyF P c r = true ↔ ∃ j, Q j := by
  obtain ⟨bs, hb, h⟩ := h
  simp only [anyF, hb, List.any_eq_true]
  constructor
  · rintro ⟨b, hmem, hp⟩
    exact ⟨_, (he b ⟨_, (h _).1 ⟨b, hmem, rfl⟩⟩ rfl).1 hp⟩
  · rintro ⟨j, hq⟩
    obtain ⟨b, hmem, heq⟩ := (h j).2 j.isLt
    exact ⟨b, hmem, (he b j heq).2 hq⟩

/-! ### Local conditions on decoded tasks -/

open Classical in
private noncomputable def charge (i : Instance) (σ : Task i.1 → ℕ) (t : Task i.1) : ℕ :=
  if ∃ s, ChangeoverBefore i σ s t then changeoverCost i (compiler i.1 t) else 0

private def Valid (i : Instance) (T : Task i.1 → ℕ × ℕ) (R : Task i.1 → ℕ)
    (t : Task i.1) : Prop :=
  0 < taskLength i.1 t ∧ 0 < deadline i.1 t ∧ compiler i.1 t < i.1.1.length ∧
  (T t).1 + taskLength i.1 t = (T t).2 ∧ (T t).2 ≤ deadline i.1 t ∧
  (∀ s, ((T s).1 = (T t).1 → s = t) ∧ ((T s).1 < (T t).1 → (T s).2 ≤ (T t).1)) ∧
  Fin.cons (α := fun _ => ℕ) 0 R t.castSucc + charge i (fun s => (T s).1) t = R t ∧ R t ≤ i.2

private theorem valid_sound {i : Instance} {T : Task i.1 → ℕ × ℕ} {R : Task i.1 → ℕ}
    (h : ∀ t, Valid i T R t) :
    WellFormed i ∧ SequencingWithDeadlinesAndChangeoverCostsFeasible i := by
  let σ := fun t => (T t).1
  have hd (t) := (h t).2.2.2
  refine ⟨?_, σ, ⟨fun s t he => ((hd t).2.2.1 s).1 he, fun t s hst => ?_⟩, fun t => ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hw := h ⟨k, hk⟩
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · exact (hd s).1.le.trans (((hd t).2.2.1 s).2 hst)
  · exact (hd t).1.le.trans (hd t).2.1
  · have hp (j : Fin (i.1.2.length + 1)) :
        Fin.partialSum (charge i σ) j = Fin.cons (α := fun _ => ℕ) 0 R j ∧
          Fin.cons (α := fun _ => ℕ) 0 R j ≤ i.2 := by
      induction j using Fin.inductionOn with
      | zero => simp
      | succ j ih =>
        rw [Fin.partialSum_succ, ih.1, Fin.cons_succ]
        exact (hd j).2.2.2
    have hb := (hp (Fin.last _)).1.le.trans (hp (Fin.last _)).2
    rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn] at hb
    exact hb

private theorem running_le {i : Instance} {σ : Task i.1 → ℕ}
    (h : totalChangeoverCost i σ ≤ i.2) (j : Fin (i.1.2.length + 1)) :
    Fin.partialSum (charge i σ) j ≤ i.2 := by
  have hs := List.sum_take_add_sum_drop (List.ofFn (charge i σ)) j.val
  rw [List.sum_ofFn] at hs
  exact (Nat.le_add_right _ _).trans (hs.le.trans h)

private theorem valid_complete {i : Instance} (hw : WellFormed i) {σ : Task i.1 → ℕ}
    (hs : IsOneProcessorSchedule (taskLength i.1) σ)
    (hd : ∀ t, σ t + taskLength i.1 t ≤ deadline i.1 t) (hc : totalChangeoverCost i σ ≤ i.2)
    (t : Task i.1) : Valid i (fun s => (σ s, σ s + taskLength i.1 s))
      (fun s => Fin.partialSum (charge i σ) s.succ) t := by
  obtain ⟨hl, hd', hk⟩ := hw _ (List.get_mem i.1.2 t)
  refine ⟨hl, hd', hk, rfl, hd t, fun s => ⟨fun he => hs.1 he, hs.2 t s⟩, ?_,
    running_le hc _⟩
  have he : Fin.cons (α := fun _ => ℕ) 0 (fun s : Task i.1 => Fin.partialSum (charge i σ) s.succ) =
      Fin.partialSum (charge i σ) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he]
  exact (Fin.partialSum_succ _ _).symm

/-! ### The verifier on frames -/

-- The common context is the instance followed by the certificate, with the instance framed.
private def prices (c : Bits) := firstFrame (firstFrame (firstFrame c))
private def tasks (c : Bits) := afterFrame (firstFrame (firstFrame c))
private def budget (c : Bits) := afterFrame (firstFrame c)
private def count (c : Bits) := firstFrame (afterFrame c)
private def indices (c : Bits) := firstFrame (afterFrame (afterFrame c))
private def times (c : Bits) := firstFrame (afterFrame (afterFrame (afterFrame c)))
private def totals (c : Bits) := afterFrame (afterFrame (afterFrame (afterFrame c)))
private def start (c j : Bits) := firstFrame (frameAt j (times c))
private def finish (c j : Bits) := afterFrame (frameAt j (times c))
private def key (c j : Bits) := afterFrame (afterFrame (frameAt j (tasks c)))

-- Check two tasks, given the framed index of the later candidate followed by the context.
private def pairOk (d k : Bits) : Bool :=
  let j := firstFrame d
  let c := afterFrame d
  (!decide (decodeNat (start c k) = decodeNat (start c j)) || decide (decodeNat k = decodeNat j)) &&
    (!decide (decodeNat (start c k) < decodeNat (start c j)) ||
      !decide (decodeNat (start c j) < decodeNat (finish c k)))

-- A third start cannot fall strictly between the two supplied endpoints.
private def outside (d l : Bits) : Bool :=
  let u := firstFrame d
  let v := firstFrame (afterFrame d)
  let z := firstFrame (frameAt l (afterFrame (afterFrame d)))
  !(decide (decodeNat u < decodeNat z) && decide (decodeNat z < decodeNat v))

private def switches (d k : Bits) : Bool :=
  let j := firstFrame d
  let c := afterFrame d
  decide (decodeNat (start c k) < decodeNat (start c j)) &&
    allF outside (delimit (start c k) ++ (delimit (start c j) ++ times c)) (indices c) &&
    !decide (decodeNat (key c k) = decodeNat (key c j))

private def taskOk (c j : Bits) : Bool :=
  let len := firstFrame (frameAt j (tasks c))
  let due := firstFrame (afterFrame (frameAt j (tasks c)))
  let pre := frameAt j (delimit [] ++ totals c)
  let post := frameAt j (totals c)
  let cost :=
    if anyF switches (delimit j ++ c) (indices c) then frameAt (key c j) (prices c) else []
  decide (0 < decodeNat len) && decide (0 < decodeNat due) && frameLt (key c j) (prices c) &&
    decide (decodeNat (start c j) + decodeNat len = decodeNat (finish c j)) &&
    !decide (decodeNat due < decodeNat (finish c j)) &&
    allF pairOk (delimit j ++ c) (indices c) &&
    decide (decodeNat pre + decodeNat cost = decodeNat post) &&
    !decide (decodeNat (budget c) < decodeNat post)

private def check (c : Bits) : Bool :=
  frameCountEq (count c) (tasks c) && frameCountEq (count c) (times c) &&
    frameCountEq (count c) (totals c) && indexCheck (count c) (indices c) (tasks c) &&
    allF taskOk c (indices c)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    check (delimit q.1 ++ q.2)

/-! ### Interpreting the raw checks -/

private theorem nth_decode {α : Type} [BitstringEncoding α] {w b : Bits} {L : List α}
    (h : bitDecode w = some L) {k : ℕ} (hb : decodeNat b = k) (hk : k < L.length) :
    bitDecode (frameAt b w) = some L[k] := by
  simpa only [hb] using frameAt_decode h (j := b) (by rwa [hb])

private theorem nth_ofFn {α : Type} [BitstringEncoding α] {w b : Bits} {n : ℕ} {f : Fin n → α}
    (h : bitDecode w = some (List.ofFn f)) {t : Fin n} (hb : decodeNat b = t.val) :
    bitDecode (frameAt b w) = some (f t) := by
  simpa using nth_decode h hb (by simp)

private structure Reads (c : Bits) (i : Instance) (T : Task i.1 → ℕ × ℕ)
    (R : Task i.1 → ℕ) : Prop where
  pricesOk : bitDecode (prices c) = some i.1.1
  tasksOk : bitDecode (tasks c) = some i.1.2
  budgetOk : decodeNat (budget c) = i.2
  covers : Covers (indices c) i.1.2.length
  timesOk : bitDecode (times c) = some (List.ofFn T)
  totalsOk : bitDecode (totals c) = some (List.ofFn R)

section

variable {c : List Bool} {i : SequencingWithDeadlinesAndChangeoverCostsInstance}
  {T : Task i.1 → ℕ × ℕ} {R : Task i.1 → ℕ}

private theorem Reads.interval (h : Reads c i T R) {j : Bits} {t : Task i.1}
    (hj : decodeNat j = t.val) :
    decodeNat (start c j) = (T t).1 ∧ decodeNat (finish c j) = (T t).2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields (nth_ofFn h.timesOk hj)
  exact ⟨Option.some.inj ha, Option.some.inj hb⟩

private theorem Reads.row (h : Reads c i T R) {j : Bits} {t : Task i.1}
    (hj : decodeNat j = t.val) :
    decodeNat (firstFrame (frameAt j (tasks c))) = taskLength i.1 t ∧
    decodeNat (firstFrame (afterFrame (frameAt j (tasks c)))) = deadline i.1 t ∧
    decodeNat (key c j) = compiler i.1 t := by
  obtain ⟨hl, hrest⟩ := decode_pair_fields (nth_decode h.tasksOk hj t.isLt)
  obtain ⟨hd, hk⟩ := decode_pair_fields hrest
  exact ⟨Option.some.inj hl, Option.some.inj hd, Option.some.inj hk⟩

private theorem Reads.pairs (h : Reads c i T R) {j : Bits} {t : Task i.1}
    (hj : decodeNat j = t.val) :
    allF pairOk (delimit j ++ c) (indices c) = true ↔
      ∀ s, ((T s).1 = (T t).1 → s = t) ∧ ((T s).1 < (T t).1 → (T s).2 ≤ (T t).1) := by
  apply h.covers.all
  intro k s hk
  simp only [pairOk, firstFrame_delimit, afterFrame_delimit, (h.interval hj).1,
    (h.interval hk).1, (h.interval hk).2, hk, hj, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj,
    ← imp_iff_not_or]
  simp only [not_lt]

private theorem Reads.switch (h : Reads c i T R) {j : Bits} {t : Task i.1}
    (hj : decodeNat j = t.val) :
    anyF switches (delimit j ++ c) (indices c) = true ↔
      ∃ s, ChangeoverBefore i (fun u => (T u).1) s t := by
  apply h.covers.any
  intro k s hk
  simp only [switches, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, (h.interval hj).1,
    (h.interval hk).1, (h.row hj).2.2, (h.row hk).2.2, ChangeoverBefore, and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  apply h.covers.all
  intro l u hu
  have hz := (h.interval hu).1
  unfold start at hz
  simp only [outside, firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, (h.interval hj).1,
    (h.interval hk).1, hz]

private theorem Reads.cost (h : Reads c i T R) {j : Bits} {t : Task i.1} (hj : decodeNat j = t.val)
    (hk : compiler i.1 t < i.1.1.length) :
    decodeNat (if anyF switches (delimit j ++ c) (indices c) then frameAt (key c j) (prices c)
      else []) = charge i (fun u => (T u).1) t := by
  classical
  simp only [h.switch hj, charge]
  split
  · rw [changeoverCost, List.getD_eq_getElem _ _ hk]
    exact Option.some.inj (nth_decode h.pricesOk (h.row hj).2.2 hk)
  · rfl

private theorem Reads.task (h : Reads c i T R) {j : Bits} {t : Task i.1}
    (hj : decodeNat j = t.val) :
    taskOk c j = true ↔ Valid i T R t := by
  have hp : bitDecode (delimit [] ++ totals c) =
      some (List.ofFn (Fin.cons (α := fun _ => ℕ) 0 R)) := by
    rw [decode_list_delimit, h.totalsOk, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rfl
  have hb : decodeNat (frameAt j (delimit [] ++ totals c)) =
      Fin.cons (α := fun _ => ℕ) 0 R t.castSucc :=
    Option.some.inj (nth_ofFn hp (t := t.castSucc) hj)
  have ha : decodeNat (frameAt j (totals c)) = R t := Option.some.inj (nth_ofFn h.totalsOk hj)
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, frameLt_decode h.pricesOk, (h.row hj).1, (h.row hj).2.1,
    (h.row hj).2.2, (h.interval hj).1, (h.interval hj).2, not_lt, h.pairs hj, hb, ha,
    h.budgetOk, and_assoc, Valid]
  by_cases hk : compiler i.1 t < i.1.1.length
  · rw [h.cost hj hk]
  · simp [hk]

end

private theorem check_iff {c : Bits} {i : Instance} {m : ℕ} {L : List ℕ}
    {A : List (ℕ × ℕ)} {B : List ℕ} (hx : bitDecode (firstFrame c) = some i)
    (hw : bitDecode (afterFrame c) = some (m, L, A, B)) :
    check c = true ↔ m = i.1.2.length ∧ (∀ j, j ∈ L ↔ j < m) ∧
      ∃ T R, A = List.ofFn T ∧ B = List.ofFn R ∧ ∀ t, Valid i T R t := by
  obtain ⟨hx', hK⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  obtain ⟨hp, ht⟩ := decode_pair_fields (a := i.1.1) (b := i.1.2) hx'
  obtain ⟨hn, hw'⟩ := decode_pair_fields hw
  obtain ⟨hr, hw''⟩ := decode_pair_fields hw'
  obtain ⟨ha, hb⟩ := decode_pair_fields hw''
  change bitDecode (tasks c) = some i.1.2 at ht
  change bitDecode (indices c) = some L at hr
  change bitDecode (times c) = some A at ha
  change bitDecode (totals c) = some B at hb
  have hm : decodeNat (count c) = m := Option.some.inj hn
  simp only [check, Bool.and_eq_true, frameCountEq_decode ht, frameCountEq_decode ha,
    frameCountEq_decode hb, hm, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨he, hA⟩, hB⟩, hI⟩, hall⟩
    have hL := (indexCheck_iff hm hr ht he).1 hI
    have rep {α : Type} (l : List α) (hl : l.length = i.1.2.length) :
        ∃ f : Fin i.1.2.length → α, l = List.ofFn f := by
      generalize i.1.2.length = n at hl ⊢
      subst n
      exact ⟨l.get, (List.ofFn_get _).symm⟩
    obtain ⟨T, rfl⟩ := rep A (hA.trans he.symm)
    obtain ⟨R, rfl⟩ := rep B (hB.trans he.symm)
    have h : Reads c i T R := ⟨hp, ht, Option.some.inj hK,
      covers_of_indices hr (he.symm ▸ hL), ha, hb⟩
    exact ⟨he.symm, hL, T, R, rfl, rfl, (h.covers.all (Q := Valid i T R)
      (P := taskOk) (c := c) fun _ _ => h.task).1 hall⟩
  · rintro ⟨rfl, hL, T, R, rfl, rfl, hv⟩
    have h : Reads c i T R := ⟨hp, ht, Option.some.inj hK, covers_of_indices hr hL, ha, hb⟩
    exact ⟨⟨⟨⟨rfl, List.length_ofFn⟩, List.length_ofFn⟩, (indexCheck_iff hm hr ht rfl).2 hL⟩,
      (h.covers.all (Q := Valid i T R) fun _ _ => h.task).2 hv⟩

/-! ### Polynomial running time on arbitrary bit strings -/

private theorem polyTasks : IsPolyTime tasks :=
  (polyFirstFrame.comp polyFirstFrame).comp polyAfterFrame

private theorem polyIndices : IsPolyTime indices :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyTimes : IsPolyTime times :=
  polyAfterFrame.comp polyIndices

private theorem polyPairOk : IsPolyTime fun z => pairOk (firstFrame z) (afterFrame z) := by
  have hj := polyFirstFrame.comp polyFirstFrame
  have hc := polyFirstFrame.comp polyAfterFrame
  have hT := hc.comp polyTimes
  have hI := polyFrameAt polyAfterFrame hT
  have hs := hI.comp polyFirstFrame
  have ht := (polyFrameAt hj hT).comp polyFirstFrame
  exact combine Bool.and
    (combine Bool.or (polyNotB (polyNatEq hs ht)) (polyNatEq polyAfterFrame hj))
    (combine Bool.or (polyNotB (polyNatLt hs ht))
      (polyNotB (polyNatLt ht (hI.comp polyAfterFrame))))

private theorem polySwitches : IsPolyTime fun z => switches (firstFrame z) (afterFrame z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hj := hf.comp hf
  have hc := hf.comp ha
  have hT := hc.comp polyTimes
  have hs := (polyFrameAt ha hT).comp hf
  have ht := (polyFrameAt hj hT).comp hf
  have hmid := (polyFrameAt ha (hc.comp ha)).comp hf
  have hout : IsPolyTime fun z => outside (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.and (polyNatLt hj hmid) (polyNatLt hmid (hc.comp hf)))
  have hnone := polyAllF hout (polyPack hs (polyPack ht hT)) (hc.comp polyIndices)
  have hts := hc.comp polyTasks
  exact combine Bool.and (combine Bool.and (polyNatLt hs ht) hnone)
    (polyNotB (polyNatEq (((polyFrameAt ha hts).comp ha).comp ha)
      (((polyFrameAt hj hts).comp ha).comp ha)))

private theorem polyTaskOk : IsPolyTime fun z => taskOk (firstFrame z) (afterFrame z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hzero := polyConst []
  have hP := ((hf.comp hf).comp hf).comp hf
  have hrow := polyFrameAt ha (hf.comp polyTasks)
  have hlen := hrow.comp hf
  have hdue := (hrow.comp ha).comp hf
  have hk := (hrow.comp ha).comp ha
  have hI := polyFrameAt ha (hf.comp polyTimes)
  have hs := hI.comp hf
  have he := hI.comp ha
  have hR := (((hf.comp ha).comp ha).comp ha).comp ha
  have hpost := polyFrameAt ha hR
  have hpre := polyFrameAt ha (polyPack hzero hR)
  have hctx := polyPack ha hf
  have hr := hf.comp polyIndices
  have hchange := polyAnyF polySwitches hctx hr
  have hcost := polyIte hchange (polyFrameAt hk hP) hzero
  have hwf := combine Bool.and (combine Bool.and (polyNatLt hzero hlen) (polyNatLt hzero hdue))
    (polyFrameLt hk hP)
  have htime := combine Bool.and (combine Bool.and hwf (polyAddEq hs hlen he))
    (polyNotB (polyNatLt hdue he))
  have hpair := combine Bool.and htime (polyAllF polyPairOk hctx hr)
  exact combine Bool.and (combine Bool.and hpair (polyAddEq hpre hcost hpost))
    (polyNotB (polyNatLt ((hf.comp hf).comp ha) hpost))

private theorem polyCheck {C : Bits → Bits} (hc : IsPolyTime C) :
    IsPolyTime fun z => check (C z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hn := (hc.comp ha).comp hf
  have hr := hc.comp polyIndices
  have ht := hc.comp polyTasks
  have hR := (((hc.comp ha).comp ha).comp ha).comp ha
  have hsucc : IsPolyTime fun z =>
      decide (decodeNat (afterFrame z) + 1 = decodeNat (firstFrame z)) :=
    polyAddEq ha (polyConst [true]) hf
  have hprev : IsPolyTime fun z => hasPrev (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNatEq ha (polyConst []))
      (polyAnyF (P := fun a b => decide (decodeNat b + 1 = decodeNat a)) hsucc ha hf)
  have hidx := combine Bool.and
    (polyAllF (P := fun ts j => frameLt j ts) (polyFrameLt ha hf) ht hr)
    (polyAllF hprev hr (polyPack hn hr))
  have hsizes := combine Bool.and (combine Bool.and (polyFrameCountEq hn ht)
    (polyFrameCountEq hn (hc.comp polyTimes))) (polyFrameCountEq hn hR)
  exact combine Bool.and (combine Bool.and hsizes hidx) (polyAllF polyTaskOk hc hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod hl (polyDecodable_list (polyDecodable_prod hn hp))) hn
  have hc : PolyDecodable Cert := polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list hp) hl))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck (polyPack hx hw))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Polynomial certificate size and membership -/

/-- Use each index once in the witness. Both endpoints of each interval are bounded by the
corresponding deadline, and every cumulative charge is bounded by the budget. -/
private theorem witness_size {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {T : Task i.1 → ℕ × ℕ} {R : Task i.1 → ℕ} (hv : ∀ t, Valid i T R t) :
    (bitEncode (i.1.2.length, List.range i.1.2.length, List.ofFn T, List.ofFn R)).length ≤
      32 * (x.length + 1) ^ 2 := by
  obtain ⟨hp, hk⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  have ht := (decode_pair_fields (a := i.1.1) (b := i.1.2) hp).2
  let y := x.length + 1
  have hlen : (afterFrame (firstFrame x)).length ≤ x.length := by
    have := length_frames x
    have := length_afterFrame_le (firstFrame x)
    omega
  have hn : i.1.2.length ≤ y := (decoded_list_length_le ht).trans (hlen.trans (Nat.le_succ _))
  have hK : i.2.size ≤ y := by
    rw [← show decodeNat (afterFrame x) = i.2 from Option.some.inj hk]
    exact (size_decodeNat_le _).trans (Nat.succ_le_succ (length_afterFrame_le x))
  have hD (t : Task i.1) : (deadline i.1 t).size ≤ y := by
    let f := fun a : ℕ × ℕ × ℕ => a.2.1.size - 1
    have hs := sum_le_of_decode f (fun p a h => by
      have hd := (decode_pair_fields (a := a.2.1) (b := a.2.2)
        (decode_pair_fields (a := a.1) (b := a.2) h).2).1
      have hb := size_decodeNat_le (firstFrame (afterFrame p))
      rw [show decodeNat (firstFrame (afterFrame p)) = a.2.1 from Option.some.inj hd] at hb
      have := length_frames (afterFrame p)
      have := length_afterFrame_le p
      dsimp [f]
      omega) ht
    have he : (deadline i.1 t).size - 1 ≤ (i.1.2.map f).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.get_mem i.1.2 t))
    dsimp [y]
    omega
  have hA := length_encode_loads_le (List.ofFn T) y fun a ha => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_, _, _, he, hd, _⟩ := hv t
    exact ⟨(Nat.size_le_size ((Nat.le_add_right _ _).trans (he.le.trans hd))).trans (hD t),
      (Nat.size_le_size hd).trans (hD t)⟩
  have hB := list_nat_encode_length_le (List.ofFn R) y fun b hb => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    exact (Nat.size_le_size (hv t).2.2.2.2.2.2.2).trans hK
  rw [List.length_ofFn] at hA hB
  have hL := list_nat_encode_length_le (List.range i.1.2.length) y fun a ha =>
    Nat.size_le.mpr ((List.mem_range.mp ha).trans_le hn |>.trans Nat.lt_two_pow_self)
  rw [List.length_range] at hL
  have hN : i.1.2.length.size ≤ y := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  change (delimit (bitEncode i.1.2.length) ++ (delimit (bitEncode (List.range i.1.2.length)) ++
    (delimit (bitEncode (List.ofFn T)) ++ bitEncode (List.ofFn R)))).length ≤ 32 * y ^ 2
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hy : 1 ≤ y := Nat.succ_pos _
  have h₁ := Nat.mul_le_mul_right (2 * y + 1) hn
  have h₂ := Nat.mul_le_mul_right (6 * y + 3) hn
  nlinarith

/-- **SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingWithDeadlinesAndChangeoverCosts_mem_NP :
    sequencingWithDeadlinesAndChangeoverCostsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [sequencingWithDeadlinesAndChangeoverCostsDec, hx, verify]
  | some i =>
    simp only [sequencingWithDeadlinesAndChangeoverCostsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hd, hc⟩
      let T := fun t => (σ t, σ t + taskLength i.1 t)
      let R := fun t : Task i.1 => Fin.partialSum (charge i σ) t.succ
      have hv : ∀ t, Valid i T R t := valid_complete hw hs hd hc
      let w : Cert := (i.1.2.length, List.range i.1.2.length, List.ofFn T, List.ofFn R)
      refine ⟨bitEncode w, by simpa using witness_size hx hv, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      apply (check_iff (c := delimit x ++ bitEncode w) (i := i) (m := w.1) (L := w.2.1)
        (A := w.2.2.1) (B := w.2.2.2) (by rwa [firstFrame_delimit])
        (by rw [afterFrame_delimit]; exact bitDecode_bitEncode w)).2
      exact ⟨rfl, fun _ => List.mem_range, T, R, rfl, rfl, hv⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨m, L, A, B⟩ := cert
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨_, _, T, R, _, _, h⟩ := (check_iff (c := delimit x ++ w) (i := i) (m := m)
          (L := L) (A := A) (B := B) (by rwa [firstFrame_delimit])
          (by rwa [afterFrame_delimit])).1 hv
        exact valid_sound h

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
