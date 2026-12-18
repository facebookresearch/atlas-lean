/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort

/-!
# RESOURCE CONSTRAINED SCHEDULING belongs to NP

A certificate is a list of entries `(u, t, Q)`, one per task, listed by increasing slot and, within
a slot, by increasing task: the task `t` runs in the slot `u`, and `Q` gives, for the processor
count and then for each resource, the load of the slot before and after `t`. With the processor
count as a resource of bound `m` that every task needs once, the check `check i C` asks that the
instance is well formed, that there are as many entries as tasks, that every entry names a task
and a slot before the deadline, that each load after a task is the load before it plus the task's
requirement and is within the bound, that a slot's first task starts from load `0` and every later
task of a slot from the load after the task before it, and that two entries for the same task name
the same slot. Slots are only compared, never enumerated, so the certificate stays short when the
deadline is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  schedule, which puts each task in the slot of its first entry; a well-formed instance with a
  schedule passes the certificate of the tasks sorted by slot, with the running loads of their
  slots (`certificateOf`).
* `length_le_of_check`: a passing certificate has at most `31 (|x| + 1)³` bits, for the encoding
  `x` of the instance.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`), with the SUBSET-SUM
  verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` as the test of `a + b = c` on binary payloads
  (`polyAddEq`); `checkRaw_eq` relates it to `check`.
* `resourceConstrainedScheduling_mem_NP`: RESOURCE CONSTRAINED SCHEDULING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A certificate entry `(u, t, Q)`: the task `t` runs in the slot `u`, and `Q` lists, for the
processor count and then for each resource, the load of the slot before and after `t`. -/
private abbrev Entry := ℕ × ℕ × List (ℕ × ℕ)

/-- The certificate: one entry per task. -/
private abbrev Certificate := List Entry

/-- The requirements of the task `t` for the processor count (`1`) and then for each resource. -/
private def extRow (rows : List (List ℕ)) (t : ℕ) : List ℕ := 1 :: rows.getD t []

/-- The load before a task, for the `k`-th entry of `Q` (`0` out of range). -/
private def preAt (Q : List (ℕ × ℕ)) (k : ℕ) : ℕ := (Q.getD k (0, 0)).1

/-- The load after a task, for the `k`-th entry of `Q` (`0` out of range). -/
private def postAt (Q : List (ℕ × ℕ)) (k : ℕ) : ℕ := (Q.getD k (0, 0)).2

/-- Each load after the task is the load before it plus the requirement `ρ`. -/
private def addsUp (Q : List (ℕ × ℕ)) (ρ : List ℕ) : Bool :=
  decide (Q.length = ρ.length) && (Q.zip ρ).all fun p => decide (p.1.1 + p.2 = p.1.2)

/-- Each load after the task is within the bound `β`. -/
private def withinBounds (Q : List (ℕ × ℕ)) (β : List ℕ) : Bool :=
  decide (Q.length = β.length) && (Q.zip β).all fun p => decide (p.1.2 ≤ p.2)

/-- Each load before the task is `0`. -/
private def startsAtZero (Q : List (ℕ × ℕ)) : Bool :=
  Q.all fun q => decide (q.1 = 0)

/-- Each load before the task of `Q` is the load after the task of `Q'`. -/
private def linked (Q Q' : List (ℕ × ℕ)) : Bool :=
  decide (Q.length = Q'.length) && (Q.zip Q').all fun p => decide (p.1.1 = p.2.2)

/-- An entry names a task and a slot before the deadline, and its loads add up and are within the
bounds. -/
private def entryOk (i : ResourceConstrainedSchedulingInstance) (e : Entry) : Bool :=
  decide (e.2.1 < i.2.2.2.1.length) && decide (e.1 < i.2.2.2.2) &&
    addsUp e.2.2 (extRow i.2.2.2.1 e.2.1) && withinBounds e.2.2 (i.1 :: i.2.2.1)

/-- The entry `e'` follows `e`: in the same slot with a later task and from the loads after `e`,
or in a later slot from loads `0`. -/
private def stepOk (e e' : Entry) : Bool :=
  decide (e.1 = e'.1) && decide (e.2.1 < e'.2.1) && linked e'.2.2 e.2.2 ||
    decide (e.1 < e'.1) && startsAtZero e'.2.2

/-- Each entry follows the one before it. -/
private def chainOk : Certificate → Bool
  | e :: e' :: C => stepOk e e' && chainOk (e' :: C)
  | _ => true

/-- The first entry starts from loads `0`. -/
private def headOk (C : Certificate) : Bool :=
  C.head?.all fun e => startsAtZero e.2.2

/-- Well-formedness as a Boolean check. -/
private def wellFormedB (i : ResourceConstrainedSchedulingInstance) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.1) && decide (i.2.2.1.length = i.2.1) &&
    i.2.2.1.all (fun b => decide (0 < b)) &&
    i.2.2.2.1.all (fun row => decide (row.length = i.2.2.1.length) &&
      (row.zip i.2.2.1).all fun p => decide (p.1 ≤ p.2)) &&
    decide (0 < i.2.2.2.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ResourceConstrainedSchedulingInstance) (C : Certificate) : Bool :=
  wellFormedB i && decide (C.length = i.2.2.2.1.length) && C.all (entryOk i) && headOk C &&
    chainOk C && C.all fun p => C.all fun q => !decide (p.2.1 = q.2.1) || decide (p.1 = q.1)

/-! #### Reading the Boolean checks -/

private theorem zip_all_le_iff : ∀ (a b : List ℕ), a.length = b.length →
    (((a.zip b).all fun p => decide (p.1 ≤ p.2)) = true ↔ ∀ k < a.length, a.getD k 0 ≤ b.getD k 0)
  | [], [], _ => by simp
  | x :: a, y :: b, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      zip_all_le_iff a b h, List.length_cons]
    constructor
    · rintro ⟨hxy, hk⟩ k hk'
      cases k with
      | zero => simpa using hxy
      | succ k => simpa using hk k (by omega)
    · intro hk
      exact ⟨by simpa using hk 0 (by omega), fun k hk' => by simpa using hk (k + 1) (by omega)⟩

private theorem wellFormedB_iff (i : ResourceConstrainedSchedulingInstance) :
    wellFormedB i = true ↔ WellFormed i := by
  obtain ⟨m, r, B, rows, D⟩ := i
  simp only [wellFormedB, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hm, hr⟩, hB⟩, hpos⟩, hrows⟩, hD⟩
    refine ⟨hm, hr, hB, hpos, fun row hrow => ?_, hD⟩
    obtain ⟨hlen, hle⟩ := hrows row hrow
    refine ⟨hlen.trans hB, fun k hk => ?_⟩
    exact (zip_all_le_iff row B hlen).1 (List.all_eq_true.2 fun x hx => decide_eq_true (hle x hx))
      k (by omega)
  · rintro ⟨hm, hr, hB, hpos, hrows, hD⟩
    refine ⟨⟨⟨⟨⟨hm, hr⟩, hB⟩, hpos⟩, fun row hrow => ?_⟩, hD⟩
    obtain ⟨hlen, hle⟩ := hrows row hrow
    have hlen' : row.length = B.length := hlen.trans hB.symm
    exact ⟨hlen', fun x hx => of_decide_eq_true (List.all_eq_true.1
      ((zip_all_le_iff row B hlen').2 fun k hk => hle k (by omega)) x hx)⟩

private theorem addsUp_spec : ∀ {Q : List (ℕ × ℕ)} {ρ : List ℕ}, addsUp Q ρ = true →
    ∀ k, preAt Q k + ρ.getD k 0 = postAt Q k
  | [], [], _, k => by simp [preAt, postAt]
  | [], _ :: _, h, _ => by simp [addsUp] at h
  | _ :: _, [], h, _ => by simp [addsUp] at h
  | q :: Q, x :: ρ, h, k => by
    simp only [addsUp, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa [preAt, postAt] using h.2.1
    | succ k =>
      have := addsUp_spec (Q := Q) (ρ := ρ) (by simp [addsUp, h.1, h.2.2]) k
      simpa [preAt, postAt] using this

private theorem withinBounds_spec : ∀ {Q : List (ℕ × ℕ)} {β : List ℕ},
    withinBounds Q β = true → ∀ k, postAt Q k ≤ β.getD k 0
  | [], _, _, k => by simp [postAt]
  | _ :: _, [], h, _ => by simp [withinBounds] at h
  | q :: Q, x :: β, h, k => by
    simp only [withinBounds, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa [postAt] using h.2.1
    | succ k =>
      have := withinBounds_spec (Q := Q) (β := β) (by simp [withinBounds, h.1, h.2.2]) k
      simpa [postAt] using this

private theorem withinBounds_of : ∀ {Q : List (ℕ × ℕ)} {β : List ℕ}, Q.length = β.length →
    (∀ k, postAt Q k ≤ β.getD k 0) → withinBounds Q β = true
  | [], [], _, _ => by simp [withinBounds]
  | q :: Q, x :: β, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hQ := withinBounds_of (Q := Q) (β := β) hl fun k => by simpa [postAt] using h (k + 1)
    simp only [withinBounds, List.length_cons, hl, decide_true, List.zip_cons_cons,
      List.all_cons, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [withinBounds, hl, decide_true, Bool.true_and] at hQ
    exact ⟨by simpa [postAt] using h 0, hQ⟩

private theorem startsAtZero_spec {Q : List (ℕ × ℕ)} (h : startsAtZero Q = true) (k : ℕ) :
    preAt Q k = 0 := by
  simp only [startsAtZero, List.all_eq_true, decide_eq_true_eq] at h
  unfold preAt
  by_cases hk : k < Q.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]

private theorem linked_spec : ∀ {Q Q' : List (ℕ × ℕ)}, linked Q Q' = true →
    ∀ k, preAt Q k = postAt Q' k
  | [], [], _, k => by simp [preAt, postAt]
  | [], _ :: _, h, _ => by simp [linked] at h
  | _ :: _, [], h, _ => by simp [linked] at h
  | q :: Q, q' :: Q', h, k => by
    simp only [linked, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa [preAt, postAt] using h.2.1
    | succ k =>
      have := linked_spec (Q := Q) (Q' := Q') (by simp [linked, h.1, h.2.2]) k
      simpa [preAt, postAt] using this

/-! #### The loads of a slot along the certificate -/

/-- The total requirement, for the `k`-th entry of the extended rows, of the entries of `L` in the
slot `u`. -/
private def load (rows : List (List ℕ)) (L : Certificate) (u k : ℕ) : ℕ :=
  ((L.filter fun e => decide (e.1 = u)).map fun e => (extRow rows e.2.1).getD k 0).sum

private theorem load_append (rows : List (List ℕ)) (L L' : Certificate) (u k : ℕ) :
    load rows (L ++ L') u k = load rows L u k + load rows L' u k := by
  simp [load, List.filter_append]

private theorem load_singleton (rows : List (List ℕ)) (e : Entry) (k : ℕ) :
    load rows [e] e.1 k = (extRow rows e.2.1).getD k 0 := by
  simp [load]

private theorem load_eq_zero (rows : List (List ℕ)) {L : Certificate} {u : ℕ}
    (h : ∀ e ∈ L, e.1 ≠ u) (k : ℕ) : load rows L u k = 0 := by
  have : L.filter (fun e => decide (e.1 = u)) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simpa using h e he
  simp [load, this]

private theorem chainOk_tail {e : Entry} : ∀ {L : Certificate}, chainOk (e :: L) = true →
    chainOk L = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    exact h.2

private theorem stepOk_of_chainOk {e e' : Entry} : ∀ {A B : Certificate},
    chainOk (A ++ e :: e' :: B) = true → stepOk e e' = true
  | [], _, h => by
    simp only [List.nil_append, chainOk, Bool.and_eq_true] at h
    exact h.1
  | _ :: A, _, h => stepOk_of_chainOk (A := A) (chainOk_tail (L := A ++ e :: e' :: _) h)

/-- The slots of a chain do not decrease, and entries of the same slot list increasing tasks. -/
private def Before (e e' : Entry) : Prop := e.1 < e'.1 ∨ (e.1 = e'.1 ∧ e.2.1 < e'.2.1)

private theorem before_trans {a b c : Entry} (h₁ : Before a b) (h₂ : Before b c) : Before a c := by
  unfold Before at *
  omega

private theorem before_of_stepOk {e e' : Entry} (h : stepOk e e' = true) : Before e e' := by
  simp only [stepOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Before
  omega

private theorem forall_before_of_chainOk : ∀ {e : Entry} {L : Certificate},
    chainOk (e :: L) = true → ∀ x ∈ L, Before e x
  | _, [], _ => by simp
  | e, y :: L, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    have hy := before_of_stepOk h.1
    have ih := forall_before_of_chainOk h.2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hy
    · exact before_trans hy (ih x hx)

private theorem pairwise_before_of_chainOk : ∀ {L : Certificate}, chainOk L = true →
    L.Pairwise Before
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.Pairwise.cons (forall_before_of_chainOk h)
    (pairwise_before_of_chainOk (chainOk_tail h))

/-- **The running load.** The load after an entry is the total requirement of the entries of its
slot up to it. -/
private theorem postAt_eq_load {rows : List (List ℕ)} {C : Certificate}
    (hadd : ∀ e ∈ C, addsUp e.2.2 (extRow rows e.2.1) = true) (hhead : headOk C = true)
    (hchain : chainOk C = true) (k : ℕ) :
    ∀ (A : Certificate) (e : Entry) (B : Certificate), C = A ++ e :: B →
      postAt e.2.2 k = load rows (A ++ [e]) e.1 k := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro e B hC
    subst hC
    have he := addsUp_spec (hadd e (by simp)) k
    have h0 : preAt e.2.2 k = 0 := by
      simp only [headOk, List.nil_append, List.head?_cons, Option.all_some] at hhead
      exact startsAtZero_spec hhead k
    rw [← he, h0, Nat.zero_add, List.nil_append, load_singleton]
  | append_singleton A a ih =>
    intro e B hC
    have hC' : C = A ++ a :: e :: B := by rw [hC]; simp
    have hstep : stepOk a e = true := stepOk_of_chainOk (hC' ▸ hchain)
    have ha := ih a (e :: B) hC'
    have he := addsUp_spec (hadd e (by rw [hC]; simp)) k
    rw [load_append, load_singleton, ← he]
    simp only [stepOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨hu, -⟩, hl⟩ | ⟨hu, hz⟩
    · rw [linked_spec hl k, ha, hu]
    · rw [startsAtZero_spec hz k, load_eq_zero rows (u := e.1) ?_ k]
      intro x hx hxe
      have hpw := pairwise_before_of_chainOk (hC' ▸ hchain)
      rw [List.pairwise_append] at hpw
      rcases List.mem_append.1 hx with hx | hx
      · have := hpw.2.2 x hx a (by simp)
        unfold Before at this
        omega
      · rw [List.mem_singleton] at hx
        subst hx
        omega

private theorem exists_last_split (u : ℕ) : ∀ {C : Certificate}, (∃ e ∈ C, e.1 = u) →
    ∃ A e B, C = A ++ e :: B ∧ e.1 = u ∧ ∀ b ∈ B, b.1 ≠ u
  | [], h => by simp at h
  | x :: C, h => by
    by_cases hC : ∃ e ∈ C, e.1 = u
    · obtain ⟨A, e, B, rfl, he, hB⟩ := exists_last_split u hC
      exact ⟨x :: A, e, B, rfl, he, hB⟩
    · obtain ⟨e, he, heu⟩ := h
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨[], e, C, rfl, heu, fun b hb hbu => hC ⟨b, hb, hbu⟩⟩
      · exact absurd ⟨e, he, heu⟩ hC

/-- **The loads are within the bounds.** On a certificate whose entries pass the check, the total
requirement of each slot is within the bound. -/
private theorem load_le {i : ResourceConstrainedSchedulingInstance} {C : Certificate}
    (hent : ∀ e ∈ C, entryOk i e = true) (hhead : headOk C = true) (hchain : chainOk C = true)
    (u k : ℕ) : load i.2.2.2.1 C u k ≤ (i.1 :: i.2.2.1).getD k 0 := by
  by_cases h : ∃ e ∈ C, e.1 = u
  · obtain ⟨A, e, B, hC, heu, hB⟩ := exists_last_split u h
    have hadd : ∀ e ∈ C, addsUp e.2.2 (extRow i.2.2.2.1 e.2.1) = true := fun e he => by
      have := hent e he
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.1.2
    have hpost := postAt_eq_load hadd hhead hchain k A e B hC
    have hw : withinBounds e.2.2 (i.1 :: i.2.2.1) = true := by
      have := hent e (by rw [hC]; simp)
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.2
    have hBz := load_eq_zero i.2.2.2.1 hB k
    rw [hC, show A ++ e :: B = (A ++ [e]) ++ B by simp, load_append, hBz, Nat.add_zero, ← heu,
      ← hpost]
    exact withinBounds_spec hw k
  · rw [load_eq_zero i.2.2.2.1 (fun e he heu => h ⟨e, he, heu⟩) k]
    exact Nat.zero_le _

private theorem sum_filter_map_eq {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ L : List α, ((L.filter p).map f).sum = (L.map fun x => if p x then f x else 0).sum
  | [] => rfl
  | x :: L => by
    by_cases hx : p x <;> simp [hx, sum_filter_map_eq p f L]

/-- **Loads as sums over the running tasks.** When the tasks of the entries are `0, …, n - 1` in
some order and each entry is in the slot `σ` gives its task, the total requirement of the entries
in the slot `u` is the sum over the tasks running at `u`. -/
private theorem sum_running_eq_load (i : ResourceConstrainedSchedulingInstance) (C : Certificate)
    (σ : Task i → ℕ) (hperm : (C.map (·.2.1)).Perm (List.range i.2.2.2.1.length))
    (hσ : ∀ e ∈ C, ∀ h : e.2.1 < i.2.2.2.1.length, σ ⟨e.2.1, h⟩ = e.1) (u k : ℕ) :
    ∑ t ∈ running i σ u, (extRow i.2.2.2.1 t).getD k 0 = load i.2.2.2.1 C u k := by
  set n := i.2.2.2.1.length
  set f : ℕ → ℕ := fun t => (extRow i.2.2.2.1 t).getD k 0
  let σ' : ℕ → ℕ := fun x => if h : x < n then σ ⟨x, h⟩ else 0
  have hrun : running i σ u = Finset.univ.filter fun t => σ t = u := by
    ext t
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmem : ∀ e ∈ C, e.2.1 < n := fun e he => by
    have := hperm.subset (List.mem_map_of_mem he)
    simpa using this
  calc ∑ t ∈ running i σ u, f t
      = ∑ t : Fin n, if σ' t = u then f t else 0 := by
        rw [hrun, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [σ']
    _ = ∑ x ∈ Finset.range n, if σ' x = u then f x else 0 :=
        Fin.sum_univ_eq_sum_range (fun x => if σ' x = u then f x else 0) n
    _ = ((List.range n).map fun x => if σ' x = u then f x else 0).sum := by
        rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    _ = ((C.map (·.2.1)).map fun x => if σ' x = u then f x else 0).sum :=
        ((hperm.map _).sum_eq).symm
    _ = (C.map fun e => if decide (e.1 = u) then f e.2.1 else 0).sum := by
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        simp [σ', hmem e he, hσ e he (hmem e he)]
    _ = load i.2.2.2.1 C u k := by
        rw [← sum_filter_map_eq]
        rfl

/-! #### Soundness -/

/-- The slot of the task `t`: that of its first entry, and `0` without one. -/
private def slotOf (C : Certificate) (t : ℕ) : ℕ :=
  ((C.find? fun e => decide (e.2.1 = t)).map (·.1)).getD 0

private theorem slotOf_eq {C : Certificate}
    (hfun : ∀ p ∈ C, ∀ q ∈ C, p.2.1 = q.2.1 → p.1 = q.1) {e : Entry} (he : e ∈ C) :
    slotOf C e.2.1 = e.1 := by
  cases hf : C.find? fun x => decide (x.2.1 = e.2.1) with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hxt : x.2.1 = e.2.1 := by simpa using List.find?_some hf
    simp only [slotOf, hf, Option.map_some, Option.getD_some]
    exact hfun x hx e he hxt

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule. -/
private theorem check_sound {i : ResourceConstrainedSchedulingInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ ResourceConstrainedSchedulingFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hwf, hlen⟩, hent⟩, hhead⟩, hchain⟩, hfun'⟩ := h
  have hfun : ∀ p ∈ C, ∀ q ∈ C, p.2.1 = q.2.1 → p.1 = q.1 := fun p hp q hq hpq =>
    (hfun' p hp q hq).resolve_left (not_not.2 hpq)
  set n := i.2.2.2.1.length
  have hlt : ∀ e ∈ C, e.2.1 < n := fun e he => by
    have := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  have hnodup : (C.map (·.2.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (pairwise_before_of_chainOk hchain).imp_of_mem fun {p q} hp hq hpq hpqt => ?_
    have := hfun p hp q hq hpqt
    unfold Before at hpq
    omega
  have hperm : (C.map (·.2.1)).Perm (List.range n) := by
    refine (hnodup.subperm fun x hx => ?_).perm_of_length_le (by simp [hlen])
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hlt e he)
  let σ : Task i → ℕ := fun t => slotOf C t
  have hσ : ∀ e ∈ C, ∀ h : e.2.1 < n, σ ⟨e.2.1, h⟩ = e.1 := fun e he _ => slotOf_eq hfun he
  have hload := sum_running_eq_load i C σ hperm hσ
  refine ⟨(wellFormedB_iff i).1 hwf, σ, fun t => ?_, fun u => ?_, fun u k _ => ?_⟩
  · obtain ⟨e, he, het⟩ := List.mem_map.1 (hperm.symm.subset (List.mem_range.2 t.isLt))
    have := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    have hs : σ t = e.1 := by
      have := hσ e he (het ▸ t.isLt)
      simpa [het] using this
    omega
  · have h1 := hload u 0
    simp only [extRow, List.getD_cons_zero, Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    simpa using load_le hent hhead hchain u 0
  · have h1 := hload u (k + 1)
    simp only [extRow, List.getD_cons_succ] at h1
    have h2 := load_le hent hhead hchain u (k + 1)
    simp only [List.getD_cons_succ] at h2
    simp only [req, bound]
    rw [h1]
    exact h2

/-! #### Completeness -/

/-- The loads before a task of the slot `u` with requirements `ρ`: those after the task before it,
`prev`, when that task is in the same slot, and `0` otherwise. -/
private def preOf (prev : Option (ℕ × List ℕ)) (u : ℕ) (ρ : List ℕ) : List ℕ :=
  match prev with
  | some (u', post) => if u' = u then post else ρ.map fun _ => 0
  | none => ρ.map fun _ => 0

/-- The entries of the tasks `ts`, in this order, each in the slot `slot` gives it, after a task
with slot and loads `prev`. -/
private def entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) :
    Option (ℕ × List ℕ) → List ℕ → Certificate
  | _, [] => []
  | prev, t :: ts =>
    (slot t, t, (preOf prev (slot t) (extRow rows t)).zip
      (List.zipWith (· + ·) (preOf prev (slot t) (extRow rows t)) (extRow rows t))) ::
      entriesOf rows slot (some (slot t, List.zipWith (· + ·)
        (preOf prev (slot t) (extRow rows t)) (extRow rows t))) ts

private theorem map_entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) :
    ∀ (prev : Option (ℕ × List ℕ)) (ts : List ℕ), (entriesOf rows slot prev ts).map (·.2.1) = ts
  | _, [] => rfl
  | _, t :: ts => by simp [entriesOf, map_entriesOf rows slot _ ts]

private theorem slot_entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) :
    ∀ (prev : Option (ℕ × List ℕ)) (ts : List ℕ), ∀ e ∈ entriesOf rows slot prev ts,
      e.1 = slot e.2.1
  | _, [], e, he => by simp [entriesOf] at he
  | _, t :: ts, e, he => by
    simp only [entriesOf, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact slot_entriesOf rows slot _ ts e he

private theorem addsUp_zip : ∀ (pre ρ : List ℕ), pre.length = ρ.length →
    addsUp (pre.zip (List.zipWith (· + ·) pre ρ)) ρ = true
  | [], [], _ => rfl
  | x :: pre, y :: ρ, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := addsUp_zip pre ρ h
    simp only [addsUp, Bool.and_eq_true, decide_eq_true_eq] at ih
    simp [addsUp, List.zipWith_cons_cons, List.zip_cons_cons, ih.1, ih.2]

private theorem linked_zip : ∀ (pre post X : List ℕ), pre.length = post.length →
    post.length = X.length → linked (post.zip X) (pre.zip post) = true
  | [], [], [], _, _ => rfl
  | a :: pre, b :: post, c :: X, h₁, h₂ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    have ih := linked_zip pre post X h₁ h₂
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at ih
    simp [linked, List.zip_cons_cons, ih.1, ih.2]

private theorem startsAtZero_zeros (ρ X : List ℕ) :
    startsAtZero ((ρ.map fun _ => 0).zip X) = true := by
  simp only [startsAtZero, List.all_eq_true, decide_eq_true_eq]
  intro q hq
  have := (List.of_mem_zip hq).1
  simp only [List.mem_map] at this
  obtain ⟨_, _, h⟩ := this
  exact h.symm

private theorem length_preOf {prev : Option (ℕ × List ℕ)} {u : ℕ} {ρ : List ℕ}
    (h : ∀ v post, prev = some (v, post) → post.length = ρ.length) :
    (preOf prev u ρ).length = ρ.length := by
  unfold preOf
  match prev with
  | some (v, post) =>
    dsimp only
    split
    · exact h v post rfl
    · simp
  | none => simp

/-- The constructed entries add up, when all requirement rows have the same length `L`. -/
private theorem addsUp_entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) (L : ℕ) :
    ∀ (prev : Option (ℕ × List ℕ)) (ts : List ℕ), (∀ t ∈ ts, (extRow rows t).length = L) →
      (∀ v post, prev = some (v, post) → post.length = L) →
      ∀ e ∈ entriesOf rows slot prev ts, addsUp e.2.2 (extRow rows e.2.1) = true
  | _, [], _, _, e, he => by simp [entriesOf] at he
  | prev, t :: ts, hts, hprev, e, he => by
    have hρ := hts t (by simp)
    have hpre : (preOf prev (slot t) (extRow rows t)).length = (extRow rows t).length :=
      length_preOf fun v post h => (hprev v post h).trans hρ.symm
    simp only [entriesOf, List.mem_cons] at he
    rcases he with rfl | he
    · exact addsUp_zip _ _ hpre
    · refine addsUp_entriesOf rows slot L _ ts (fun t' ht' => hts t' (by simp [ht'])) ?_ e he
      intro v post h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, List.length_zipWith, hpre, hρ, Nat.min_self]

private theorem headOk_entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) (ts : List ℕ) :
    headOk (entriesOf rows slot none ts) = true := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [entriesOf, headOk, List.head?_cons, Option.all_some, preOf]
    exact startsAtZero_zeros _ _

/-- Consecutive tasks are in the same slot in increasing order, or in increasing slots. -/
private def Follows (slot : ℕ → ℕ) (a b : ℕ) : Prop :=
  (slot a = slot b ∧ a < b) ∨ slot a < slot b


private theorem chainOk_entriesOf (rows : List (List ℕ)) (slot : ℕ → ℕ) (L : ℕ) :
    ∀ (prev : Option (ℕ × List ℕ)) (ts : List ℕ), (∀ t ∈ ts, (extRow rows t).length = L) →
      (∀ v post, prev = some (v, post) → post.length = L) → ts.IsChain (Follows slot) →
      chainOk (entriesOf rows slot prev ts) = true
  | _, [], _, _, _ => rfl
  | _, [_], _, _, _ => rfl
  | prev, a :: b :: ts, hts, hprev, hchain => by
    have hρa := hts a (by simp)
    have hρb := hts b (by simp)
    have hprea : (preOf prev (slot a) (extRow rows a)).length = (extRow rows a).length :=
      length_preOf fun v post h => (hprev v post h).trans hρa.symm
    have hpost : (List.zipWith (· + ·) (preOf prev (slot a) (extRow rows a))
        (extRow rows a)).length = L := by
      rw [List.length_zipWith, hprea, hρa, Nat.min_self]
    have hnext : ∀ v post, some (slot a, List.zipWith (· + ·)
        (preOf prev (slot a) (extRow rows a)) (extRow rows a)) = some (v, post) →
        post.length = L := fun v post h => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, hpost]
    have hrest := chainOk_entriesOf rows slot L _ (b :: ts)
      (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hnext (List.isChain_cons_cons.1 hchain).2
    simp only [entriesOf] at hrest ⊢
    simp only [chainOk, Bool.and_eq_true]
    refine ⟨?_, hrest⟩
    have hab := (List.isChain_cons_cons.1 hchain).1
    simp only [stepOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hab with ⟨hs, hlt⟩ | hs
    · left
      refine ⟨⟨hs, hlt⟩, ?_⟩
      have hpreb : preOf (some (slot a, List.zipWith (· + ·) (preOf prev (slot a) (extRow rows a))
          (extRow rows a))) (slot b) (extRow rows b) = List.zipWith (· + ·)
          (preOf prev (slot a) (extRow rows a)) (extRow rows a) := by
        simp only [preOf, hs, ite_true]
      rw [hpreb]
      refine linked_zip _ _ _ ?_ ?_
      · rw [List.length_zipWith, hprea, Nat.min_self]
      · rw [hpost, List.length_zipWith, hρb, hpost, Nat.min_self]
    · right
      refine ⟨hs, ?_⟩
      have hpreb : preOf (some (slot a, List.zipWith (· + ·) (preOf prev (slot a) (extRow rows a))
          (extRow rows a))) (slot b) (extRow rows b) = (extRow rows b).map fun _ => 0 := by
        simp only [preOf, Nat.ne_of_lt hs, ite_false]
      rw [hpreb]
      exact startsAtZero_zeros _ _

/-- The slot of each number below `n` under a schedule `σ`, and `0` above. -/
private def extend (i : ResourceConstrainedSchedulingInstance) (σ : Task i → ℕ) (x : ℕ) : ℕ :=
  if h : x < i.2.2.2.1.length then σ ⟨x, h⟩ else 0

/-- The tasks sorted by slot, and within a slot by number. -/
private def sortedTasks (n : ℕ) (slot : ℕ → ℕ) : List ℕ :=
  (List.range n).mergeSort fun a b => decide (slot a < slot b) || decide (slot a = slot b) &&
    decide (a ≤ b)

private theorem sortedTasks_perm (n : ℕ) (slot : ℕ → ℕ) :
    (sortedTasks n slot).Perm (List.range n) :=
  List.mergeSort_perm _ _

private theorem chain_sortedTasks (n : ℕ) (slot : ℕ → ℕ) :
    (sortedTasks n slot).IsChain (Follows slot) := by
  have hpw := List.pairwise_mergeSort
    (le := fun a b => decide (slot a < slot b) || decide (slot a = slot b) && decide (a ≤ b))
    (fun a b c hab hbc => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega) (List.range n)
  have hnd : (sortedTasks n slot).Nodup := (sortedTasks_perm n slot).nodup_iff.2 List.nodup_range
  refine ((hpw.and hnd).imp fun {a b} h => ?_).isChain
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Follows
  omega

/-- The certificate of a schedule: the tasks sorted by slot, with the running loads of their
slots. -/
private def certificateOf (i : ResourceConstrainedSchedulingInstance) (σ : Task i → ℕ) :
    Certificate :=
  entriesOf i.2.2.2.1 (extend i σ) none (sortedTasks i.2.2.2.1.length (extend i σ))

/-- **Completeness.** A well-formed instance with a schedule passes the certificate of the
schedule. -/
private theorem check_complete {i : ResourceConstrainedSchedulingInstance} (hw : WellFormed i)
    {σ : Task i → ℕ} (hD : ∀ t, σ t + 1 ≤ i.2.2.2.2) (hm : ∀ u, (running i σ u).card ≤ i.1)
    (hB : ∀ u, ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k) :
    check i (certificateOf i σ) = true := by
  set n := i.2.2.2.1.length
  set C := certificateOf i σ
  have hwf := hw
  obtain ⟨-, -, hBlen, -, hrows, -⟩ := hw
  have hmap : C.map (·.2.1) = sortedTasks n (extend i σ) :=
    map_entriesOf i.2.2.2.1 (extend i σ) none _
  have hperm : (C.map (·.2.1)).Perm (List.range n) := hmap ▸ sortedTasks_perm n _
  have hlt : ∀ e ∈ C, e.2.1 < n := fun e he => by
    have := hperm.subset (List.mem_map_of_mem he)
    simpa using this
  have hslot : ∀ e ∈ C, e.1 = extend i σ e.2.1 :=
    slot_entriesOf i.2.2.2.1 (extend i σ) none (sortedTasks n (extend i σ))
  have hρ : ∀ t ∈ sortedTasks n (extend i σ), (extRow i.2.2.2.1 t).length = i.2.1 + 1 := by
    intro t ht
    have htn : t < n := by simpa using (sortedTasks_perm n _).subset ht
    simp only [extRow, List.length_cons, Nat.add_right_cancel_iff]
    rw [List.getD_eq_getElem _ _ htn]
    exact (hrows _ (List.getElem_mem htn)).1
  have hadd : ∀ e ∈ C, addsUp e.2.2 (extRow i.2.2.2.1 e.2.1) = true :=
    addsUp_entriesOf i.2.2.2.1 (extend i σ) (i.2.1 + 1) none (sortedTasks n (extend i σ)) hρ
      (fun _ _ h => by simp at h)
  have hhead : headOk C = true :=
    headOk_entriesOf i.2.2.2.1 (extend i σ) (sortedTasks n (extend i σ))
  have hchain : chainOk C = true :=
    chainOk_entriesOf i.2.2.2.1 (extend i σ) (i.2.1 + 1) none (sortedTasks n (extend i σ)) hρ
      (fun _ _ h => by simp at h) (chain_sortedTasks n _)
  have hσ : ∀ e ∈ C, ∀ h : e.2.1 < n, σ ⟨e.2.1, h⟩ = e.1 := fun e he h => by
    rw [hslot e he]
    unfold extend
    split
    · rfl
    · contradiction
  have hload := sum_running_eq_load i C σ hperm hσ
  have hbound : ∀ u k, load i.2.2.2.1 C u k ≤ (i.1 :: i.2.2.1).getD k 0 := by
    intro u k
    rw [← hload u k]
    cases k with
    | zero =>
      simp only [extRow, List.getD_cons_zero, Finset.sum_const, smul_eq_mul, mul_one]
      exact hm u
    | succ k =>
      simp only [extRow, List.getD_cons_succ]
      by_cases hk : k < i.2.1
      · exact hB u k hk
      · have hz : ∀ t ∈ running i σ u, (i.2.2.2.1.getD t []).getD k 0 = 0 := by
          intro t _
          rw [List.getD_eq_getElem _ _ t.isLt]
          exact List.getD_eq_default _ _ (by rw [(hrows _ (List.getElem_mem t.isLt)).1]; omega)
        rw [Finset.sum_eq_zero hz]
        exact Nat.zero_le _
  have hQlen : ∀ e ∈ C, e.2.2.length = i.2.1 + 1 := fun e he => by
    have h := hadd e he
    simp only [addsUp, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, ← hρ e.2.1 (hmap ▸ List.mem_map_of_mem he)]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨(wellFormedB_iff i).2 hwf, ?_⟩, fun e he => ?_⟩, hhead⟩, hchain⟩,
    fun p hp q hq => ?_⟩
  · rw [← List.length_map (f := fun e : Entry => e.2.1), hperm.length_eq, List.length_range]
  · simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hlt e he, ?_⟩, hadd e he⟩, ?_⟩
    · have := hD ⟨e.2.1, hlt e he⟩
      rw [hσ e he (hlt e he)] at this
      omega
    · refine withinBounds_of (by rw [hQlen e he]; simp [hBlen]) fun k => ?_
      obtain ⟨A, B, hC⟩ := List.append_of_mem he
      rw [postAt_eq_load hadd hhead hchain k A e B hC]
      have hle : load i.2.2.2.1 (A ++ [e]) e.1 k ≤ load i.2.2.2.1 C e.1 k := by
        have hsplit : load i.2.2.2.1 C e.1 k =
            load i.2.2.2.1 (A ++ [e]) e.1 k + load i.2.2.2.1 B e.1 k := by
          rw [← load_append, hC, List.append_assoc, List.singleton_append]
        omega
      exact hle.trans (hbound e.1 k)
  · by_cases hpq : p.2.1 = q.2.1
    · right
      rw [hslot p hp, hslot q hq, hpq]
    · left
      exact hpq

/-! ### Testing `a + b = c` with the SUBSET-SUM verifier -/

/-- The SUBSET-SUM instance with the numbers of the payloads `a` and `b` and the target of `c`. -/
private def sumInstance (a b c : List Bool) : List Bool :=
  delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
      delimit (Cslib.Complexity.FramedCNF.normalizeNat b))

private theorem ssCheck_sumInstance (a b c : List Bool) :
    Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : sumInstance a b c =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [sumInstance, Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-- **Testing a sum of binary naturals is polynomial-time**, with the SUBSET-SUM verifier and the
full mask. For polynomial-time maps `a`, `b` and `c` on bit strings, so is the test whether
`decodeNat (a s) + decodeNat (b s) = decodeNat (c s)`. -/
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumInstance (a s) (b s) (c s) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hs
    (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hfun : (fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s))) =
      fun s => Cslib.Complexity.Karp.SSVerify.ssCheck (sumInstance (a s) (b s) (c s))
        [true, true] := funext fun s => (ssCheck_sumInstance _ _ _).symm
  rw [hfun]
  exact h

/-! ### The check on raw bit strings -/

/-- `a ≤ b` on binary payloads. -/
private def leRaw (_c a b : List Bool) : Bool := !decide (decodeNat b < decodeNat a)

/-- A positive binary natural, that is, a nonempty payload. -/
private def posRaw (_c b : List Bool) : Bool := !b.isEmpty

/-- A requirement row `row`, read on `delimit B ++ row`: entry by entry within the bounds `B`. -/
private def rowOkRaw (B row : List Bool) : Bool := all2 leRaw [] row B

/-- The number of processors of a raw instance `x`. -/
private def mRaw (x : List Bool) : List Bool := firstFrame x

/-- The number of resources of a raw instance `x`. -/
private def rRaw (x : List Bool) : List Bool := firstFrame (afterFrame x)

/-- The resource bounds of a raw instance `x`. -/
private def boundsRaw (x : List Bool) : List Bool := firstFrame (afterFrame (afterFrame x))

/-- The requirement rows of a raw instance `x`. -/
private def rowsRaw (x : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame x)))

/-- The deadline of a raw instance `x`. -/
private def deadlineRaw (x : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame x)))

/-- Well-formedness of a raw instance `x`. -/
private def wellFormedRaw (x : List Bool) : Bool :=
  !(mRaw x).isEmpty && !(rRaw x).isEmpty && frameCountEq (rRaw x) (boundsRaw x) &&
    allF posRaw [] (boundsRaw x) && allF rowOkRaw (boundsRaw x) (rowsRaw x) &&
    !(deadlineRaw x).isEmpty

/-- A load pair `q` and a requirement `ρ` that add up: `pre + ρ = post`. -/
private def addRaw (_c q ρ : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) + decodeNat ρ = decodeNat (afterFrame q))

/-- A load pair `q` within the bound `β`: `post ≤ β`. -/
private def boundRaw (_c q β : List Bool) : Bool :=
  !decide (decodeNat β < decodeNat (afterFrame q))

/-- An entry `e`, read on `delimit (delimit rows ++ (delimit D ++ (delimit m ++ B))) ++ e`. -/
private def entryRaw (c e : List Bool) : Bool :=
  frameLt (firstFrame (afterFrame e)) (firstFrame c) &&
    decide (decodeNat (firstFrame e) < decodeNat (firstFrame (afterFrame c))) &&
    all2 addRaw [] (afterFrame (afterFrame e))
      (delimit [true] ++ frameAt (firstFrame (afterFrame e)) (firstFrame c)) &&
    all2 boundRaw [] (afterFrame (afterFrame e)) (afterFrame (afterFrame c))

/-- A load pair `x` with load `0` before the task. -/
private def zeroRaw (_c x : List Bool) : Bool := (firstFrame x).isEmpty

/-- Load pairs `x` of an entry and `y` of the entry before it: the load before the task of `x` is
the load after the task of `y`. -/
private def linkRaw (_c x y : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (afterFrame y))

/-- The entry `q` follows the entry `p`. -/
private def stepPairRaw (p q : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      decide (decodeNat (firstFrame (afterFrame p)) < decodeNat (firstFrame (afterFrame q))) &&
      all2 linkRaw [] (afterFrame (afterFrame q)) (afterFrame (afterFrame p)) ||
    decide (decodeNat (firstFrame p) < decodeNat (firstFrame q)) &&
      allF zeroRaw [] (afterFrame (afterFrame q))

/-- Two consecutive frames `p` and `q` of the entries, with an empty frame before the first entry
and after the last: the first entry starts from loads `0`, and each later one follows the one
before it. -/
private def chainStepRaw (_c p q : List Bool) : Bool :=
  if p.isEmpty then q.isEmpty || allF zeroRaw [] (afterFrame (afterFrame q))
  else q.isEmpty || stepPairRaw p q

/-- Two entries `p` and `q` for the same task name the same slot. -/
private def consistentRaw (p q : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame p)) = decodeNat (firstFrame (afterFrame q))) ||
    decide (decodeNat (firstFrame p) = decodeNat (firstFrame q))

/-- Every frame is accepted, so that `all2` compares the numbers of frames. -/
private def anyRaw (_c _x _y : List Bool) : Bool := true

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wellFormedRaw x && all2 anyRaw [] w (rowsRaw x) &&
    allF entryRaw (delimit (rowsRaw x) ++ (delimit (deadlineRaw x) ++
      (delimit (mRaw x) ++ boundsRaw x))) w &&
    all2 chainStepRaw [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun W p => allF consistentRaw p W) w w

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ResourceConstrainedSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

private theorem not_decide_lt (a b : ℕ) : (!decide (b < a)) = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_cons {α : Type} [BitstringEncoding α] {p r : List Bool} {a : α}
    {l : List α} (hp : bitDecode (α := α) p = some a) (hr : bitDecode (α := List α) r = some l) :
    bitDecode (α := List α) (delimit p ++ r) = some (a :: l) := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some l at hr
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hr
  have hr' := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  change (undelimitBlocks (delimit p ++ r)).bind (List.mapM bitDecode) = some (a :: l)
  rw [hr', show delimit p ++ (bs.map delimit).flatten = ((p :: bs).map delimit).flatten by simp,
    undelimitBlocks_flatten_delimit]
  simp [List.mapM_cons, hp, hm]

private theorem ne_nil_of_decode_entry {p : List Bool} {e : Entry}
    (h : bitDecode (α := Entry) p = some e) : p ≠ [] := by
  rintro rfl
  have h0 : bitDecode (α := Entry) [] = none := rfl
  rw [h0] at h
  cases h

private theorem wellFormedRaw_eq {x : List Bool} {i : ResourceConstrainedSchedulingInstance}
    (hx : bitDecode x = some i) : wellFormedRaw x = wellFormedB i := by
  obtain ⟨m, r, B, rows, D⟩ := i
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hr, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hB, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hrows, hD⟩ := decode_pair_fields hx₃
  simp only [wellFormedRaw, wellFormedB, mRaw, rRaw, boundsRaw, rowsRaw, deadlineRaw, notEmpty_eq,
    decodeNat_eq_of_decode hm, decodeNat_eq_of_decode hr, decodeNat_eq_of_decode hD,
    frameCountEq_decode hB]
  rw [allF_decode hB (fun b a hb => by rw [posRaw, notEmpty_eq, decodeNat_eq_of_decode hb]),
    allF_decode hrows (fun p row hp => by
      rw [rowOkRaw, all2_decode (Q := fun a b => decide (a ≤ b)) hp hB (fun a b u v ha hb => by
        rw [leRaw, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb, not_decide_lt])])]

private theorem entryRaw_eq {rowsw Dw mw Bw e : List Bool} {rows : List (List ℕ)} {D m : ℕ}
    {B : List ℕ} {E : Entry} (hrows : bitDecode rowsw = some rows)
    (hD : bitDecode (α := ℕ) Dw = some D) (hm : bitDecode (α := ℕ) mw = some m)
    (hB : bitDecode Bw = some B) (he : bitDecode e = some E) :
    entryRaw (delimit rowsw ++ (delimit Dw ++ (delimit mw ++ Bw))) e =
      entryOk (m, B.length, B, rows, D) E := by
  obtain ⟨u, t, Q⟩ := E
  obtain ⟨hu, he₁⟩ := decode_pair_fields he
  obtain ⟨ht, hQ⟩ := decode_pair_fields he₁
  simp only [entryRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hrows,
    decodeNat_eq_of_decode hu, decodeNat_eq_of_decode ht, decodeNat_eq_of_decode hD]
  by_cases htn : t < rows.length
  · have hj : decodeNat (firstFrame (afterFrame e)) = t := decodeNat_eq_of_decode ht
    have hrow := frameAt_decode hrows (j := firstFrame (afterFrame e)) (by rw [hj]; exact htn)
    simp only [hj] at hrow
    have hext : bitDecode (α := List ℕ) (delimit [true] ++
        frameAt (firstFrame (afterFrame e)) rowsw) = some (extRow rows t) := by
      rw [extRow, List.getD_eq_getElem _ _ htn]
      exact decode_cons (by rfl) hrow
    have hbounds : bitDecode (α := List ℕ) (delimit mw ++ Bw) = some (m :: B) :=
      decode_cons hm hB
    rw [all2_decode hQ hext (fun q ρ a b hq hρ => by
        obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
        rw [addRaw, decodeNat_eq_of_decode hq₁, decodeNat_eq_of_decode hq₂,
          decodeNat_eq_of_decode hρ]),
      all2_decode (Q := fun q b => decide (q.2 ≤ b)) hQ hbounds (fun q β a b hq hβ => by
        obtain ⟨-, hq₂⟩ := decode_pair_fields hq
        rw [boundRaw, decodeNat_eq_of_decode hq₂, decodeNat_eq_of_decode hβ, not_decide_lt])]
    rfl
  · simp [htn]

private theorem zeroAll_eq {q : List Bool} {Q : List (ℕ × ℕ)} (hq : bitDecode q = some Q) :
    allF zeroRaw [] q = startsAtZero Q := by
  rw [allF_decode hq (fun x a hx => by
    obtain ⟨hx₁, -⟩ := decode_pair_fields hx
    rw [zeroRaw, isEmpty_eq, decodeNat_eq_of_decode hx₁])]
  rfl

private theorem stepPairRaw_eq {p q : List Bool} {e e' : Entry} (hp : bitDecode p = some e)
    (hq : bitDecode q = some e') : stepPairRaw p q = stepOk e e' := by
  obtain ⟨u, t, Q⟩ := e
  obtain ⟨u', t', Q'⟩ := e'
  obtain ⟨hu, hp₁⟩ := decode_pair_fields hp
  obtain ⟨ht, hQ⟩ := decode_pair_fields hp₁
  obtain ⟨hu', hq₁⟩ := decode_pair_fields hq
  obtain ⟨ht', hQ'⟩ := decode_pair_fields hq₁
  simp only [stepPairRaw, stepOk, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode ht,
    decodeNat_eq_of_decode hu', decodeNat_eq_of_decode ht', zeroAll_eq hQ']
  rw [all2_decode hQ' hQ (fun x y a b hx hy => by
    obtain ⟨hx₁, -⟩ := decode_pair_fields hx
    obtain ⟨-, hy₂⟩ := decode_pair_fields hy
    rw [linkRaw, decodeNat_eq_of_decode hx₁, decodeNat_eq_of_decode hy₂])]
  rfl

-- All pairs of consecutive frames, with an empty frame after the last.
private def consec (f : List Bool → List Bool → Bool) : List Bool → List (List Bool) → Bool
  | p, [] => f p []
  | p, q :: bs => f p q && consec f q bs

private theorem zip_all_eq_consec (f : List Bool → List Bool → Bool) :
    ∀ (p : List Bool) (bs : List (List Bool)),
      ((p :: bs).zip (bs ++ [[]])).all (fun x => f x.1 x.2) = consec f p bs
  | p, [] => by simp [consec]
  | p, q :: bs => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, consec]
    rw [zip_all_eq_consec f q bs]

private theorem consec_eq_chainOk : ∀ {b : List Bool} {e : Entry} {bs : List (List Bool)}
    {C : Certificate}, bitDecode b = some e →
      List.Forall₂ (fun b a => bitDecode (α := Entry) b = some a) bs C →
      consec (chainStepRaw []) b bs = chainOk (e :: C)
  | b, _, [], [], hb, _ => by
    simp [consec, chainStepRaw, ne_nil_of_decode_entry hb, chainOk]
  | b, e, b' :: bs, e' :: C, hb, List.Forall₂.cons hb' hbs => by
    have hb'' : bitDecode (α := Entry) b' = some e' := hb'
    have hne : b.isEmpty = false := by simpa using ne_nil_of_decode_entry hb
    have hne' : b'.isEmpty = false := by simpa using ne_nil_of_decode_entry hb''
    simp only [consec, chainOk]
    rw [consec_eq_chainOk hb'' hbs]
    simp [chainStepRaw, hne, hne', stepPairRaw_eq hb hb'']

private theorem chainRaw_eq {w : List Bool} {C : Certificate} (hw : bitDecode w = some C) :
    all2 chainStepRaw [] (delimit [] ++ w) (w ++ delimit []) = (headOk C && chainOk C) := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode hw
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    simp
  rw [h₁, h₂, all2_frames]
  simp only [List.length_cons, List.length_append]
  rw [zip_all_eq_consec]
  cases hf with
  | nil => simp [consec, chainStepRaw, headOk, chainOk]
  | cons hb hbs =>
    rename_i b e bs' C'
    simp only [consec, headOk, List.head?_cons, Option.all_some]
    rw [consec_eq_chainOk hb hbs]
    have hne : b.isEmpty = false := by simpa using ne_nil_of_decode_entry hb
    simp only [chainStepRaw, List.isEmpty_nil, ite_true]
    obtain ⟨-, hp₁⟩ := decode_pair_fields hb
    obtain ⟨-, hQ⟩ := decode_pair_fields hp₁
    rw [zeroAll_eq hQ, hne, Bool.false_or]
    simp

private theorem consistent_eq {p q : List Bool} {e e' : Entry} (hp : bitDecode p = some e)
    (hq : bitDecode q = some e') :
    consistentRaw p q = (!decide (e.2.1 = e'.2.1) || decide (e.1 = e'.1)) := by
  obtain ⟨hu, hp₁⟩ := decode_pair_fields hp
  obtain ⟨ht, -⟩ := decode_pair_fields hp₁
  obtain ⟨hu', hq₁⟩ := decode_pair_fields hq
  obtain ⟨ht', -⟩ := decode_pair_fields hq₁
  simp only [consistentRaw, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode ht,
    decodeNat_eq_of_decode hu', decodeNat_eq_of_decode ht']

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ResourceConstrainedSchedulingInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  have hwf := wellFormedRaw_eq hx
  obtain ⟨m, r, B, rows, D⟩ := i
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hr, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hB, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hrows, hD⟩ := decode_pair_fields hx₃
  simp only [checkRaw, check, hwf, rowsRaw, deadlineRaw, mRaw, boundsRaw]
  rw [all2_decode (Q := fun _ _ => true) hw hrows (fun _ _ _ _ _ _ => rfl),
    allF_decode hw (fun p e hp => entryRaw_eq hrows hD hm hB hp), chainRaw_eq hw,
    allF_decode hw (fun p e hp => by rw [allF_decode hw (fun q e' hq => consistent_eq hp hq)])]
  have htriv : ((C.zip rows).all fun _ => true) = true := List.all_eq_true.2 fun _ _ => rfl
  rw [htriv, Bool.and_true]
  by_cases hrB : B.length = r
  · subst hrB
    simp only [Bool.and_assoc]
  · have hwfB : wellFormedB (m, r, B, rows, D) = false := by
      simp only [wellFormedB]
      rw [decide_eq_false hrB]
      simp
    simp [hwfB]

private theorem verify_of_decode {x w : List Bool} {i : ResourceConstrainedSchedulingInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ResourceConstrainedSchedulingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hnil := polyConst []
  have htrue : IsPolyTime fun _ : List Bool => true := hnil.comp hE
  -- The raw instance.
  have hm := hX.comp hF
  have hr := (hX.comp hA).comp hF
  have hBw := ((hX.comp hA).comp hA).comp hF
  have hRows := (((hX.comp hA).comp hA).comp hA).comp hF
  have hDw := (((hX.comp hA).comp hA).comp hA).comp hA
  have hLe : IsPolyTime fun s => leRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNotB (polyNatLt (hA.comp hA) (hA.comp hF))
  have hRowOk : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hLe hnil hA hF
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNotB (hA.comp hE)
  have hwf : IsPolyTime fun s => wellFormedRaw (X s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (hm.comp hE)) (polyNotB (hr.comp hE))) (polyFrameCountEq hr hBw))
      (polyAllF hPos hnil hBw)) (polyAllF hRowOk hBw hRows)) (polyNotB (hDw.comp hE))
  -- The entries.
  have hAdd : IsPolyTime fun s => addRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAddEq ((hA.comp hF).comp hF) (hA.comp hA) ((hA.comp hF).comp hA)
  have hBd : IsPolyTime fun s => boundRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNotB (polyNatLt (hA.comp hA) ((hA.comp hF).comp hA))
  have hQ := (hA.comp hA).comp hA
  have ht := (hA.comp hA).comp hF
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt ht (hF.comp hF))
      (polyNatLt (hA.comp hF) ((hF.comp hA).comp hF)))
      (polyAll2 hAdd hnil hQ (polyPack (polyConst [true]) (polyFrameAt ht (hF.comp hF)))))
      (polyAll2 hBd hnil hQ ((hF.comp hA).comp hA))
  have hentries := polyAllF hEntry (polyPack hRows (polyPack hDw (polyPack hm hBw))) hW
  -- The chain.
  have hZ : IsPolyTime fun s => zeroRaw (firstFrame s) (afterFrame s) := (hA.comp hF).comp hE
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq ((hA.comp hF).comp hF) ((hA.comp hA).comp hA)
  have hp := hA.comp hF
  have hq := hA.comp hA
  have hzq := polyAllF hZ hnil ((hq.comp hA).comp hA)
  have hSP : IsPolyTime fun s => stepPairRaw (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.and (combine Bool.and (polyNatEq (hp.comp hF) (hq.comp hF))
      (polyNatLt ((hp.comp hA).comp hF) ((hq.comp hA).comp hF)))
      (polyAll2 hLink hnil ((hq.comp hA).comp hA) ((hp.comp hA).comp hA)))
      (combine Bool.and (polyNatLt (hp.comp hF) (hq.comp hF)) hzq)
  have hStep : IsPolyTime fun s => chainStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (hp.comp hE) (combine Bool.or (hq.comp hE) hzq) (combine Bool.or (hq.comp hE) hSP)
  have hchain := polyAll2 hStep hnil (polyPack hnil hW)
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hW (polyConst (delimit [])))
  -- Two entries for the same task.
  have hCons : IsPolyTime fun s => consistentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF)))
      (polyNatEq (hF.comp hF) (hA.comp hF))
  have hRow : IsPolyTime fun s => allF consistentRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCons hA hF
  have hcons := polyAllF (P := fun W p => allF consistentRaw p W) hRow hW hW
  have hlen := polyAll2 (P := anyRaw) htrue hnil hW hRows
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hwf hlen)
    hentries) hchain) hcons

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ResourceConstrainedSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
          polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Passing certificates are short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_loads_le (Q : List (ℕ × ℕ)) (a : ℕ)
    (h : ∀ q ∈ Q, q.1.size ≤ a ∧ q.2.size ≤ a) :
    (bitEncode Q).length ≤ Q.length * (6 * a + 3) := by
  induction Q with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons q Q ih =>
    have hq := h q (by simp)
    have hQ := ih fun q' hq' => h q' (by simp [hq'])
    change (delimit (bitEncode q) ++ bitEncode Q).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_entries_le (C : Certificate) (a L : ℕ)
    (h : ∀ e ∈ C, e.1.size ≤ a ∧ e.2.1.size ≤ a ∧ e.2.2.length ≤ L ∧
      ∀ q ∈ e.2.2, q.1.size ≤ a ∧ q.2.size ≤ a) :
    (bitEncode C).length ≤ C.length * (8 * a + 5 + 2 * (L * (6 * a + 3))) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e C ih =>
    obtain ⟨hu, ht, hL, hQ⟩ := h e (by simp)
    have hC := ih fun e' he' => h e' (by simp [he'])
    have hq := length_encode_loads_le e.2.2 a hQ
    have hLm : e.2.2.length * (6 * a + 3) ≤ L * (6 * a + 3) := Nat.mul_le_mul_right _ hL
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      bitEncode e.2.2)) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

/-- **Passing certificates are short.** A certificate that passes the check against the instance
decoded from `x` is at most `31 (|x| + 1)³` bits long. -/
private theorem length_le_of_check {x : List Bool} {i : ResourceConstrainedSchedulingInstance}
    {C : Certificate} (hx : bitDecode x = some i) (h : check i C = true) :
    (bitEncode C).length ≤ 31 * (x.length + 1) ^ 3 := by
  obtain ⟨m, r, B, rows, D⟩ := i
  obtain ⟨mw, x₁, rfl, hm, hx₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨rw, x₂, rfl, hr, hx₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₁
  obtain ⟨Bw, x₃, rfl, hB, hx₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₂
  obtain ⟨rowsw, Dw, rfl, hrows, hD⟩ :=
    Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx₃
  set y := (delimit mw ++ (delimit rw ++ (delimit Bw ++ (delimit rowsw ++ Dw)))).length + 1
    with hy_def
  have hy : y = 2 * mw.length + 2 * rw.length + 2 * Bw.length + 2 * rowsw.length +
      Dw.length + 5 := by
    simp only [hy_def, List.length_append, length_delimit]
    omega
  have hmS : m.size ≤ y := by
    have := size_decodeNat_le mw
    rw [decodeNat_eq_of_decode hm] at this
    omega
  have hDS : D.size ≤ y := by
    have := size_decodeNat_le Dw
    rw [decodeNat_eq_of_decode hD] at this
    omega
  have hBS : ∀ b ∈ B, b.size ≤ y := by
    have hsum := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun p a hp => by
      have := size_decodeNat_le p
      rw [decodeNat_eq_of_decode hp] at this
      omega) hB
    intro b hb
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1) hb)
    omega
  have hn : rows.length ≤ rowsw.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hrows
  have hrB : B.length ≤ Bw.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hB
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, hlen⟩, hent⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨-, -, hBlen, -, hrowsWF, -⟩ := (wellFormedB_iff _).1 hwf
  have hBlen' : B.length = r := hBlen
  have hrowsWF' : ∀ row ∈ rows, row.length = r := fun row hrow => (hrowsWF row hrow).1
  have hlen' : C.length = rows.length := hlen
  have hentry : ∀ e ∈ C, e.1.size ≤ y ∧ e.2.1.size ≤ y ∧ e.2.2.length ≤ y ∧
      ∀ q ∈ e.2.2, q.1.size ≤ y ∧ q.2.size ≤ y := by
    intro e he
    have hok := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨htn, huD⟩, hadd⟩, hwb⟩ := hok
    refine ⟨(Nat.size_le_size huD.le).trans hDS, ?_, ?_, fun q hq => ?_⟩
    · have : e.2.1.size ≤ e.2.1 := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    · have hl : e.2.2.length = (extRow rows e.2.1).length := by
        simp only [addsUp, Bool.and_eq_true, decide_eq_true_eq] at hadd
        exact hadd.1
      rw [hl, extRow, List.length_cons, List.getD_eq_getElem _ _ htn,
        hrowsWF' _ (List.getElem_mem htn)]
      omega
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hpost := withinBounds_spec hwb k
      have hpre := addsUp_spec hadd k
      have hpk : postAt e.2.2 k = (e.2.2[k]).2 := by
        unfold postAt
        rw [List.getD_eq_getElem _ _ hk]
      have hqk : preAt e.2.2 k = (e.2.2[k]).1 := by
        unfold preAt
        rw [List.getD_eq_getElem _ _ hk]
      have hbd : ((m :: B).getD k 0).size ≤ y := by
        cases k with
        | zero => simpa using hmS
        | succ k =>
          simp only [List.getD_cons_succ]
          by_cases hkB : k < B.length
          · rw [List.getD_eq_getElem _ _ hkB]
            exact hBS _ (List.getElem_mem hkB)
          · rw [List.getD_eq_default _ _ (by omega)]
            simp
      rw [hpk] at hpost hpre
      rw [hqk] at hpre
      exact ⟨(Nat.size_le_size (by omega)).trans hbd, (Nat.size_le_size hpost).trans hbd⟩
  have hl := length_encode_entries_le C y y hentry
  have hC : C.length ≤ y := by omega
  have hy1 : 1 ≤ y := by omega
  have h₁ : y ≤ y * y := Nat.le_mul_of_pos_right _ hy1
  have h₂ : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy1
  calc (bitEncode C).length ≤ C.length * (8 * y + 5 + 2 * (y * (6 * y + 3))) := hl
    _ ≤ y * (8 * y + 5 + 2 * (y * (6 * y + 3))) := Nat.mul_le_mul_right _ hC
    _ ≤ 31 * y ^ 3 := by nlinarith

/-- **RESOURCE CONSTRAINED SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem resourceConstrainedScheduling_mem_NP :
    resourceConstrainedSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 31 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ResourceConstrainedSchedulingInstance) x with
  | none =>
    simp [resourceConstrainedSchedulingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [resourceConstrainedSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hD, hm, hB⟩
      have hc := check_complete hw hD hm hB
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using length_le_of_check hx hc
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling
