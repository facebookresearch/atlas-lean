/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingDefs

import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to no-wait flow-shop scheduling

The theorem `satDec_polyManyOneRed_noWaitFlowShopScheduling` composes the SAT-to-Hamiltonian-path
reduction with a scheduling construction. A three-processor block can forbid a chosen ordered
pair of jobs from being consecutive at the minimum separation. A tight deadline forces that
separation throughout the schedule.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

section Helpers

open BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp

/-- The first interior boundary is earlier for the destination of a forbidden transition. -/
private def firstBoundary (edge : Option (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if edge.any (fun e => e.2 == j) then 1 else 2

/-- The second interior boundary is later for the source of a forbidden transition. -/
private def secondBoundary (edge : Option (ℕ × ℕ)) (j : ℕ) : ℕ :=
  if edge.any (fun e => e.1 == j) then 4 else 3

private theorem firstBounds (edge : Option (ℕ × ℕ)) (j : ℕ) :
    1 ≤ firstBoundary edge j ∧ firstBoundary edge j ≤ 2 := by
  unfold firstBoundary
  split <;> omega

private theorem secondBounds (edge : Option (ℕ × ℕ)) (j : ℕ) :
    3 ≤ secondBoundary edge j ∧ secondBoundary edge j ≤ 4 := by
  unfold secondBoundary
  split <;> omega

/-- Each block occupies five time units along every job's route. -/
private def boundary (blocks : List (Option (ℕ × ℕ))) (j p : ℕ) : ℕ :=
  5 * (p / 3) + match p % 3 with
    | 0 => 0
    | 1 => firstBoundary (blocks.getD (p / 3) none) j
    | _ => secondBoundary (blocks.getD (p / 3) none) j

private theorem boundary_zero (blocks : List (Option (ℕ × ℕ))) (j : ℕ) :
    boundary blocks j 0 = 0 := rfl

private theorem boundary_block (blocks : List (Option (ℕ × ℕ))) (j k : ℕ) :
    boundary blocks j (3 * k) = 5 * k := by
  have hd : 3 * k / 3 = k := by omega
  have hm : 3 * k % 3 = 0 := by omega
  simp [boundary, hd, hm]

private theorem boundary_first (blocks : List (Option (ℕ × ℕ))) (j k : ℕ) :
    boundary blocks j (3 * k + 1) = 5 * k + firstBoundary (blocks.getD k none) j := by
  have hd : (3 * k + 1) / 3 = k := by omega
  have hm : (3 * k + 1) % 3 = 1 := by omega
  simp [boundary, hd, hm]

private theorem boundary_second (blocks : List (Option (ℕ × ℕ))) (j k : ℕ) :
    boundary blocks j (3 * k + 2) = 5 * k + secondBoundary (blocks.getD k none) j := by
  have hd : (3 * k + 2) / 3 = k := by omega
  have hm : (3 * k + 2) % 3 = 2 := by omega
  simp [boundary, hd, hm]

private theorem boundary_step (blocks : List (Option (ℕ × ℕ))) (j p : ℕ) :
    boundary blocks j p < boundary blocks j (p + 1) := by
  have h₁ := firstBounds (blocks.getD (p / 3) none) j
  have h₂ := secondBounds (blocks.getD (p / 3) none) j
  rcases (show p = 3 * (p / 3) ∨ p = 3 * (p / 3) + 1 ∨
      p = 3 * (p / 3) + 2 by omega) with h | h | h
  · conv_lhs => rw [h, boundary_block]
    conv_rhs => rw [h, boundary_first]
    omega
  · conv_lhs => rw [h, boundary_first]
    conv_rhs => rw [h, show 3 * (p / 3) + 1 + 1 = 3 * (p / 3) + 2 by omega, boundary_second]
    omega
  · conv_lhs => rw [h, boundary_second]
    conv_rhs => rw [h, show 3 * (p / 3) + 2 + 1 = 3 * (p / 3 + 1) by omega, boundary_block]
    omega

private theorem boundary_gap (blocks : List (Option (ℕ × ℕ))) (u v p : ℕ) :
    boundary blocks u (p + 1) ≤
      boundary blocks v p + (if some (u, v) ∈ blocks then 3 else 2) := by
  have h₁ := firstBounds (blocks.getD (p / 3) none) u
  have h₂ := secondBounds (blocks.getD (p / 3) none) u
  have h₃ := firstBounds (blocks.getD (p / 3) none) v
  have h₄ := secondBounds (blocks.getD (p / 3) none) v
  rcases (show p = 3 * (p / 3) ∨ p = 3 * (p / 3) + 1 ∨
      p = 3 * (p / 3) + 2 by omega) with h | h | h
  · conv_lhs => rw [h, boundary_first]
    conv_rhs => rw [h, boundary_block]
    split <;> omega
  · conv_lhs => rw [h, show 3 * (p / 3) + 1 + 1 = 3 * (p / 3) + 2 by omega, boundary_second]
    conv_rhs => rw [h, boundary_first]
    split
    · omega
    · rename_i hnot
      have hcase : secondBoundary (blocks.getD (p / 3) none) u = 3 ∨
          firstBoundary (blocks.getD (p / 3) none) v = 2 := by
        cases he : blocks[p / 3]? with
        | none => simp [List.getD, he, secondBoundary]
        | some e =>
          cases e with
          | none => simp [List.getD, he, secondBoundary]
          | some e =>
            obtain ⟨a, b⟩ := e
            have hm := List.mem_of_getElem? he
            by_cases ha : a = u
            · subst a
              have hb : b ≠ v := fun h => hnot (h ▸ hm)
              simp [List.getD, he, firstBoundary, hb]
            · simp [List.getD, he, secondBoundary, ha]
      omega
  · conv_lhs => rw [h, show 3 * (p / 3) + 2 + 1 = 3 * (p / 3 + 1) by omega, boundary_block]
    conv_rhs => rw [h, boundary_second]
    split <;> omega

/-- The initial neutral block imposes the same minimum separation on every pair. -/
private def processors (blocks : List (Option (ℕ × ℕ))) : ℕ := 3 * (blocks.length + 1)

private def blockTasks (edge : Option (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  let a := firstBoundary edge j
  let b := secondBoundary edge j
  [a, b - a, 5 - b]

private def route (blocks : List (Option (ℕ × ℕ))) (j : ℕ) : List ℕ :=
  (none :: blocks).flatMap fun edge => blockTasks edge j

private theorem length_tasks (blocks : List (Option (ℕ × ℕ))) (j : ℕ) :
    (blocks.flatMap fun edge => blockTasks edge j).length = 3 * blocks.length := by
  induction blocks with
  | nil => rfl
  | cons a blocks ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    change 3 + 3 * blocks.length = 3 * (blocks.length + 1)
    omega

private theorem route_length (blocks : List (Option (ℕ × ℕ))) (j : ℕ) :
    (route blocks j).length = processors blocks :=
  length_tasks (none :: blocks) j

private theorem boundary_add_block (edge : Option (ℕ × ℕ))
    (blocks : List (Option (ℕ × ℕ))) (j p : ℕ) :
    boundary (edge :: blocks) j (p + 3) = boundary blocks j p + 5 := by
  have hd : (p + 3) / 3 = p / 3 + 1 := by omega
  have hr : (p + 3) % 3 = p % 3 := by omega
  simp only [boundary, hd, hr, List.getD_cons_succ]
  omega

private theorem getD_tasks (blocks : List (Option (ℕ × ℕ))) (j p : ℕ)
    (hp : p < 3 * blocks.length) :
    (blocks.flatMap fun edge => blockTasks edge j).getD p 0 =
      boundary blocks j (p + 1) - boundary blocks j p := by
  induction blocks generalizing p with
  | nil => simp at hp
  | cons e blocks ih =>
    match p with
    | 0 =>
      rw [show 0 + 1 = 3 * 0 + 1 by decide, boundary_first, boundary_zero]
      simp [List.flatMap_cons, blockTasks]
    | 1 =>
      rw [show 1 + 1 = 3 * 0 + 2 by decide, boundary_second,
        show 1 = 3 * 0 + 1 by decide, boundary_first]
      simp [List.flatMap_cons, blockTasks]
    | 2 =>
      rw [show 2 + 1 = 3 * 1 by decide, boundary_block,
        show 2 = 3 * 0 + 2 by decide, boundary_second]
      simp [List.flatMap_cons, blockTasks]
    | k + 3 =>
      have hk : k < 3 * blocks.length := by simp only [List.length_cons] at hp; omega
      change (blocks.flatMap fun edge => blockTasks edge j).getD k 0 =
        boundary (e :: blocks) j (k + 1 + 3) - boundary (e :: blocks) j (k + 3)
      rw [boundary_add_block, boundary_add_block, ih k hk]
      omega

private def instanceOf (n : ℕ) (blocks : List (Option (ℕ × ℕ))) :
    NoWaitFlowShopSchedulingInstance :=
  (processors blocks, List.ofFn fun j : Fin n => route blocks j,
    5 * (blocks.length + 1) + 2 * (n - 1))

private theorem instance_wellFormed (n : ℕ) (blocks : List (Option (ℕ × ℕ))) :
    WellFormed (instanceOf n blocks) := by
  refine ⟨by simp [instanceOf, processors], ?_, by simp [instanceOf]⟩
  intro job hjob
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hjob
  exact route_length blocks j

private theorem jobs_length (n : ℕ) (blocks : List (Option (ℕ × ℕ))) :
    (instanceOf n blocks).2.1.length = n := by
  simp [instanceOf]

private theorem task_instance (n : ℕ) (blocks : List (Option (ℕ × ℕ)))
    (p : Fin (instanceOf n blocks).1) (j : Fin (instanceOf n blocks).2.1.length) :
    taskLength (instanceOf n blocks) p j =
      boundary (none :: blocks) j (p + 1) - boundary (none :: blocks) j p := by
  have hj : j.val < n := (Fin.cast (jobs_length n blocks) j).isLt
  have hjob : (instanceOf n blocks).2.1.get j = route blocks j := by
    change (List.ofFn (fun k : Fin n => route blocks k))[j.val] = _
    rw [List.getElem_ofFn]
  unfold taskLength
  rw [hjob]
  exact getD_tasks (none :: blocks) j p p.isLt

/-- A permutation whose consecutive vertices avoid all the forbidden transitions. -/
private def Respects (n : ℕ) (blocks : List (Option (ℕ × ℕ))) (e : Fin n ≃ Fin n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    some ((e ⟨i, by omega⟩).val, (e ⟨i + 1, hi⟩).val) ∉ blocks

private theorem start_order {i : NoWaitFlowShopSchedulingInstance}
    {σ : Fin i.1 → Fin i.2.1.length → ℕ} (hσ : IsOpenShopSchedule i σ)
    (hw : ∀ j p q, q.val = p.val + 1 → σ q j = σ p j + taskLength i p j)
    {j k : Fin i.2.1.length} (p : Fin i.1)
    (h : σ ⟨0, by have := p.isLt; omega⟩ j < σ ⟨0, by have := p.isLt; omega⟩ k) :
    σ p j < σ p k := by
  have haux : ∀ (m : ℕ) (hm : m < i.1), σ ⟨m, hm⟩ j < σ ⟨m, hm⟩ k := by
    intro m
    induction m with
    | zero => exact fun _ => h
    | succ m ih =>
      intro hm
      let p : Fin i.1 := ⟨m, by omega⟩
      let q : Fin i.1 := ⟨m + 1, hm⟩
      have hp : σ p j < σ p k := ih _
      have hle := hσ.2.1 p k j hp
      have hj := hw j p q rfl
      have hk := hw k p q rfl
      have hne : σ q j ≠ σ q k := fun he => (ne_of_lt hp) (congrArg (σ p) (hσ.1 q he))
      change σ q j < σ q k
      omega
  exact haux p p.isLt

private theorem feasible_of_respects {n : ℕ} {blocks : List (Option (ℕ × ℕ))}
    (e : Fin n ≃ Fin n) (he : Respects n blocks e) :
    NoWaitFlowShopSchedulingFeasible (instanceOf n blocks) := by
  let rank (j : Fin (instanceOf n blocks).2.1.length) : ℕ :=
    (e.symm (Fin.cast (jobs_length n blocks) j)).val
  let bs := none :: blocks
  let σ (p : Fin (instanceOf n blocks).1) (j : Fin (instanceOf n blocks).2.1.length) :=
    2 * rank j + boundary bs j p
  have hfinish p j : σ p j + taskLength (instanceOf n blocks) p j =
      2 * rank j + boundary bs j (p + 1) := by
    rw [task_instance]
    have hb := boundary_step bs j p
    dsimp only [σ, bs] at *
    omega
  have hnext j p q (hpq : q.val = p.val + 1) :
      σ q j = σ p j + taskLength (instanceOf n blocks) p j := by
    rw [hfinish]
    exact congrArg (fun k => 2 * rank j + boundary bs j k) hpq
  have hsep p j k (hjk : rank j < rank k) :
      σ p j + taskLength (instanceOf n blocks) p j ≤ σ p k := by
    rw [hfinish]
    have hg := boundary_gap bs j k p
    change 2 * rank j + boundary bs j (p + 1) ≤ 2 * rank k + boundary bs k p
    by_cases h : rank j + 1 = rank k
    · have hj : rank j + 1 < n := h ▸ (e.symm (Fin.cast (jobs_length n blocks) k)).isLt
      have hj' : e ⟨rank j, by omega⟩ = Fin.cast (jobs_length n blocks) j :=
        e.apply_symm_apply _
      have hk' : e ⟨rank j + 1, hj⟩ = Fin.cast (jobs_length n blocks) k := by
        rw [← e.apply_symm_apply (Fin.cast (jobs_length n blocks) k)]
        exact congrArg e (Fin.ext h)
      have hab := he (rank j) hj
      rw [hj', hk'] at hab
      have hab' : some (j.val, k.val) ∉ bs := by simpa [bs] using hab
      simp only [ite_eq_right hab'] at hg
      omega
    · split at hg <;> omega
  have hlt p j k (hjk : rank j < rank k) : σ p j < σ p k := by
    have hs := hsep p j k hjk
    have ht := task_instance n blocks p j
    have hb := boundary_step bs j p
    change boundary (none :: blocks) j p < boundary (none :: blocks) j (p + 1) at hb
    omega
  refine ⟨σ, ⟨⟨?_, ?_, ?_, ?_⟩, fun j p q h => (hnext j p q h).ge⟩, hnext⟩
  · intro p j k h
    have hr : rank j = rank k := by
      rcases lt_trichotomy (rank j) (rank k) with h' | h' | h'
      · exact ((hlt p j k h').ne h).elim
      · exact h'
      · exact ((hlt p k j h').ne h.symm).elim
    exact (Fin.cast_injective _) (e.symm.injective (Fin.ext hr))
  · intro p j k h
    apply hsep
    by_contra! hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact (Nat.lt_asymm h (hlt p j k hc))
    · have h' : j = k := (Fin.cast_injective _) (e.symm.injective (Fin.ext hc))
      exact h.ne (congrArg (σ p) h'.symm)
  · intro j p q h
    have hmono := monotone_nat_of_le_succ fun k => (boundary_step bs j k).le
    apply Set.disjoint_left.mpr
    intro x hp hq
    rw [hfinish] at hp hq
    obtain hpq | hqp := lt_or_gt_of_ne (Fin.val_ne_of_ne h)
    · have h' := hmono (show p.val + 1 ≤ q.val by omega)
      exact (not_lt_of_ge (le_trans (Nat.add_le_add_left h' _) hq.1)) hp.2
    · have h' := hmono (show q.val + 1 ≤ p.val by omega)
      exact (not_lt_of_ge (le_trans (Nat.add_le_add_left h' _) hp.1)) hq.2
  · intro p j
    rw [hfinish]
    have hmono := monotone_nat_of_le_succ fun k => (boundary_step bs j k).le
    have hp : p.val + 1 ≤ 3 * (blocks.length + 1) := p.isLt
    have hb := hmono hp
    rw [boundary_block] at hb
    have hj := (e.symm (Fin.cast (jobs_length n blocks) j)).isLt
    change rank j < n at hj
    change _ ≤ 5 * (blocks.length + 1) + 2 * (n - 1)
    omega

private theorem respects_of_feasible {n : ℕ} {blocks : List (Option (ℕ × ℕ))}
    (h : NoWaitFlowShopSchedulingFeasible (instanceOf n blocks)) :
    ∃ e : Fin n ≃ Fin n, Respects n blocks e := by
  obtain ⟨σ, ⟨hs, _⟩, hw⟩ := h
  let bs := none :: blocks
  let m := (instanceOf n blocks).1
  have hm : m = 3 * (blocks.length + 1) := rfl
  let zero : Fin m := ⟨0, by omega⟩
  let job (v : Fin n) : Fin (instanceOf n blocks).2.1.length :=
    Fin.cast (jobs_length n blocks).symm v
  let start (v : Fin n) := σ zero (job v)
  have hstart (v : Fin n) (p : Fin m) :
      σ p (job v) = start v + boundary bs v p := by
    have haux (k : ℕ) (hk : k < m) : σ ⟨k, hk⟩ (job v) = start v + boundary bs v k := by
      induction k with
      | zero => simp [start, zero, boundary_zero]
      | succ k ih =>
        let prev : Fin m := ⟨k, by omega⟩
        have hprev : σ prev (job v) = start v + boundary bs v k := ih _
        have ht := hw (job v) prev ⟨k + 1, hk⟩ rfl
        rw [task_instance, hprev] at ht
        have hb := boundary_step bs v k
        change σ ⟨k + 1, hk⟩ (job v) =
          start v + boundary bs v k + (boundary bs v (k + 1) - boundary bs v k) at ht
        omega
    exact haux p p.isLt
  have hbound (v : Fin n) : start v ≤ 2 * (n - 1) := by
    let last : Fin m := ⟨m - 1, by omega⟩
    have hd := hs.2.2.2 last (job v)
    rw [task_instance, hstart] at hd
    have hb := boundary_step bs v last
    have he : last.val + 1 = 3 * (blocks.length + 1) := by dsimp [last]; omega
    change start v + boundary bs v last +
        (boundary bs v (last.val + 1) - boundary bs v last) ≤
      5 * (blocks.length + 1) + 2 * (n - 1) at hd
    rw [he, boundary_block] at hd hb
    omega
  have hgap {u v : Fin n} (h : start u < start v) : start u + 2 ≤ start v := by
    have hh := hs.2.1 zero (job v) (job u) h
    rw [task_instance] at hh
    change start u + (boundary bs u (3 * 0 + 1) - boundary bs u 0) ≤ start v at hh
    rw [boundary_first, boundary_zero] at hh
    simpa [bs, firstBoundary] using hh
  -- Distinct jobs have distinct ranks because their first tasks each occupy two time units.
  let rank (v : Fin n) : Fin n :=
    ⟨start v / 2, by have := hbound v; have := v.isLt; omega⟩
  have hinj : Function.Injective rank := by
    intro u v he
    have hr : start u / 2 = start v / 2 := congrArg Fin.val he
    have ht : start u = start v := by
      rcases lt_trichotomy (start u) (start v) with hlt | hEq | hgt
      · have := hgap hlt
        omega
      · exact hEq
      · have := hgap hgt
        omega
    exact (Fin.cast_injective _) (hs.1 zero ht)
  let e : Fin n ≃ Fin n :=
    (Equiv.ofBijective rank ⟨hinj, Finite.surjective_of_injective hinj⟩).symm
  have hrank (i : Fin n) : start (e i) / 2 = i := by
    exact congrArg Fin.val (e.symm_apply_apply i)
  have hincr {i j : Fin n} (hij : i.val < j.val) : start (e i) + 2 ≤ start (e j) := by
    apply hgap
    have hi := hrank i
    have hj := hrank j
    omega
  -- The deadline bounds the last start time. Propagate that bound backwards along the ranks.
  have hupper (k : ℕ) : ∀ (i : Fin n), i.val + k = n - 1 → start (e i) ≤ 2 * i.val := by
    induction k with
    | zero =>
      intro i hi
      have := hbound (e i)
      omega
    | succ k ih =>
      intro i hi
      let j : Fin n := ⟨i.val + 1, by omega⟩
      have hj : j.val + k = n - 1 := by dsimp [j]; omega
      have h₁ := ih j hj
      have h₂ := hincr (i := i) (j := j) (by simp [j])
      have hjval : j.val = i.val + 1 := rfl
      rw [hjval] at h₁
      omega
  have htight (i : Fin n) : start (e i) = 2 * i.val := by
    have hi := hrank i
    have hu := hupper (n - 1 - i.val) i (by have := i.isLt; omega)
    omega
  refine ⟨e, ?_⟩
  intro i hi hf
  let u := e ⟨i, by omega⟩
  let v := e ⟨i + 1, hi⟩
  change some (u.val, v.val) ∈ blocks at hf
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_cons_of_mem none hf)
  have hgetD : bs.getD k none = some (u.val, v.val) := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hget
  let p : Fin m := ⟨3 * k + 1, by change k < blocks.length + 1 at hk; omega⟩
  have hu : start u = 2 * i := htight _
  have hv : start v = 2 * (i + 1) := htight _
  have hp := start_order hs hw p (j := job u) (k := job v) (by
    change start u < start v
    omega)
  have hh := hs.2.1 p (job v) (job u) hp
  rw [task_instance, hstart, hstart] at hh
  have hb := boundary_step bs u p
  change start u + boundary bs u (3 * k + 1) +
      (boundary bs u (3 * k + 2) - boundary bs u (3 * k + 1)) ≤
    start v + boundary bs v (3 * k + 1) at hh
  change boundary bs u (3 * k + 1) < boundary bs u (3 * k + 2) at hb
  rw [boundary_first, boundary_second, boundary_first, hgetD,
    show secondBoundary (some (u.val, v.val)) u = 4 by simp [secondBoundary],
    show firstBoundary (some (u.val, v.val)) v = 1 by simp [firstBoundary]] at hh
  rw [boundary_first, boundary_second] at hb
  omega

/-- One block for each ordered pair of vertices, neutral when the transition is allowed. -/
private def graphBlocks (s t n : ℕ) (es : List (ℕ × ℕ)) : List (Option (ℕ × ℕ)) :=
  (List.range n).flatMap fun u => (List.range n).map fun v =>
    if (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s then none else some (u, v)

private theorem graphBlock_mem {s t n u v : ℕ} {es : List (ℕ × ℕ)} (hu : u < n)
    (hv : v < n) :
    some (u, v) ∉ graphBlocks s t n es ↔ Path.arc n es u v ∧ u ≠ t ∧ v ≠ s := by
  simp only [graphBlocks, List.mem_flatMap, List.mem_map, List.mem_range, Path.arc]
  constructor
  · intro h
    have he : (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s := by
      by_contra hn
      exact h ⟨u, hu, v, hv, ite_eq_right hn⟩
    exact ⟨⟨he.1, hu, hv⟩, he.2⟩
  · rintro ⟨⟨he, _, _⟩, ht, hs⟩ ⟨a, _, b, _, hab⟩
    split at hab
    · contradiction
    · rename_i hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab)
      exact hh ⟨he, ht, hs⟩

private theorem ham_of_respects {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    (e : Fin n ≃ Fin n) (he : Respects n (graphBlocks s t n es) e) :
    ∃ p, IsHamPath n es s t p := by
  let p := List.ofFn fun i => (e i).val
  have hlen : p.length = n := List.length_ofFn
  have hnext (i : ℕ) (hi : i + 1 < n) :=
    (graphBlock_mem (e ⟨i, by omega⟩).isLt (e ⟨i + 1, hi⟩).isLt).mp (he i hi)
  have hhead : (e ⟨0, by omega⟩).val = s := by
    obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
    have hi0 : i.val = 0 := by
      by_contra hn
      have hi' : i.val - 1 + 1 < n := by have := i.isLt; omega
      have hEq : (⟨i.val - 1 + 1, hi'⟩ : Fin n) = i :=
        Fin.ext (show i.val - 1 + 1 = i.val by omega)
      have hn' := (hnext (i.val - 1) hi').2.2
      rw [hEq, hi] at hn'
      exact hn' rfl
    rw [show (⟨0, by omega⟩ : Fin n) = i from Fin.ext hi0.symm]
    exact congrArg Fin.val hi
  have hlast : (e ⟨n - 1, by omega⟩).val = t := by
    obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
    have hi' : i.val = n - 1 := by
      by_contra hn
      have hi'' : i.val + 1 < n := by have := i.isLt; omega
      have hn' := (hnext i.val hi'').2.1
      change (e i).val ≠ t at hn'
      exact hn' (congrArg Fin.val hi)
    rw [show (⟨n - 1, by omega⟩ : Fin n) = i from Fin.ext hi'.symm]
    exact congrArg Fin.val hi
  refine ⟨p, ?_, hlen, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    apply Fin.ext
    have hEq : (e ⟨i.val, hlen ▸ i.isLt⟩).val = (e ⟨j.val, hlen ▸ j.isLt⟩).val := by
      simpa [p] using hij
    exact congrArg (fun x : Fin n => x.val) (e.injective (Fin.ext hEq))
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (e i).isLt
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simpa [p] using hhead
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simpa [p, hlen] using hlast
  · rw [List.isChain_iff_getElem]
    intro i hi
    simpa [p] using (hnext i (by simpa [hlen] using hi)).1

private theorem respects_of_ham {s t n : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (h : IsHamPath n es s t p) : ∃ e : Fin n ≃ Fin n, Respects n (graphBlocks s t n es) e := by
  obtain ⟨hnd, hlen, hbound, hh, hl, hchain⟩ := h
  let label (i : Fin n) : Fin n :=
    ⟨p[i.val]'(by have := i.isLt; omega), hbound _ (List.getElem_mem _)⟩
  have hinj : Function.Injective label := by
    intro i j h
    apply Fin.ext
    have hi : i.val < p.length := hlen.symm ▸ i.isLt
    have hj : j.val < p.length := hlen.symm ▸ j.isLt
    have hEq : (⟨i.val, hi⟩ : Fin p.length) = ⟨j.val, hj⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (congrArg Fin.val h)
    exact congrArg (fun x : Fin p.length => x.val) hEq
  let e := Equiv.ofBijective label ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨e, ?_⟩
  intro i hi
  have hpn : 0 < p.length := by omega
  have hlast : p[p.length - 1]'(by omega) = t := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some.inj hl
  have hhead : p[0]'hpn = s := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpn] at hh
    exact Option.some.inj hh
  apply (graphBlock_mem (e ⟨i, by omega⟩).isLt (e ⟨i + 1, hi⟩).isLt).mpr
  have hi₀ : i < p.length := by omega
  have hi₁ : i + 1 < p.length := by omega
  change Path.arc n es (p[i]'hi₀) (p[i + 1]'hi₁) ∧ p[i] ≠ t ∧ p[i + 1] ≠ s
  refine ⟨List.isChain_iff_getElem.mp hchain i (by omega), ?_, ?_⟩
  · intro h
    have heq : (⟨i, hi₀⟩ : Fin p.length) = ⟨p.length - 1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (h.trans hlast.symm)
    have : i = p.length - 1 := congrArg Fin.val heq
    omega
  · intro h
    have heq : (⟨i + 1, hi₁⟩ : Fin p.length) = ⟨0, hpn⟩ :=
      List.nodup_iff_injective_getElem.mp hnd (h.trans hhead.symm)
    have : i + 1 = 0 := congrArg Fin.val heq
    omega

private theorem decide_instance (n : ℕ) (blocks : List (Option (ℕ × ℕ))) :
    noWaitFlowShopSchedulingDec (bitEncode (instanceOf n blocks)) = true ↔
      ∃ e : Fin n ≃ Fin n, Respects n blocks e := by
  classical
  rw [noWaitFlowShopSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => respects_of_feasible h.2,
    fun ⟨e, h⟩ => ⟨instance_wellFormed n blocks, feasible_of_respects e h⟩⟩

section FramedLoops

open ComplexityTheory Function TM2Composition
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool

private theorem polyWordId : IsPolyTime (id : Word → Word) := by
  let step (_ : Unit) (b : Bool) : Unit × Word := ((), [b])
  have h : scan step (fun _ => []) () = id := by
    funext w
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, step, ih]
  exact h ▸ polyScan step (fun _ => []) ()

private def fields (c xs out : Word) : Word := delimit c ++ (delimit xs ++ out)

@[simp] private theorem fields_first (c xs out : Word) : firstFrame (fields c xs out) = c :=
  firstFrame_delimit _ _

@[simp] private theorem fields_after (c xs out : Word) :
    afterFrame (fields c xs out) = delimit xs ++ out :=
  afterFrame_delimit _ _

private def loopStep (rev : Bool) (piece : Word → Word → Word) (s : Word) : Word :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame s)
  if xs.isEmpty then s
  else fields c (afterFrame xs) (if rev then piece c xs ++ out else out ++ piece c xs)

private def emitLoop (rev : Bool) (piece : Word → Word → Word) (c xs : Word) : Word :=
  let s := fields c xs []
  afterFrame (afterFrame ((loopStep rev piece)^[(bitEncode s).length + 1] s))

private theorem polyEmitLoop (rev : Bool) {piece : Word → Word → Word}
    (hp : IsPolyTime fun s => piece (firstFrame s) (afterFrame s))
    {c xs : Word → Word} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => emitLoop rev piece (c s) (xs s) := by
  have hC := polyFirstFrame
  have hX := polyAfterFrame.comp polyFirstFrame
  have hO := polyAfterFrame.comp polyAfterFrame
  have hpiece : IsPolyTime fun s => piece (firstFrame s) (firstFrame (afterFrame s)) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hC hX).comp hp
  have hout : IsPolyTime fun s => if rev then
      piece (firstFrame s) (firstFrame (afterFrame s)) ++ afterFrame (afterFrame s) else
      afterFrame (afterFrame s) ++ piece (firstFrame s) (firstFrame (afterFrame s)) := by
    cases rev
    · exact polyAppend hO hpiece
    · exact polyAppend hpiece hO
  have hstep : IsPolyTime (loopStep rev piece) :=
    polyIte (hX.comp polyIsEmpty) (polyWordId)
      (polyPack hC (polyPack (hX.comp polyAfterFrame) hout))
  obtain ⟨machine⟩ := Cslib.Complexity.Preimage.raw_computable hp
  let P := TM2Composition.midPoly machine
  let core (s : Word) := 2 * (firstFrame s).length + 2 * (firstFrame (afterFrame s)).length
  have hstepCore (s : Word) : core (loopStep rev piece s) ≤ core s := by
    unfold loopStep
    dsimp only
    split
    · exact le_rfl
    · simp only [core, fields, firstFrame_delimit, afterFrame_delimit]
      have := length_afterFrame_le (firstFrame (afterFrame s))
      omega
  have hcore (s : Word) : core s ≤ s.length := by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    dsimp [core]
    omega
  have hstepLen {s t : Word} (ht : core t ≤ s.length) :
      (loopStep rev piece t).length ≤ t.length + 2 + P.eval (s.length + 1) := by
    let input := delimit (firstFrame t) ++ firstFrame (afterFrame t)
    have hpSize := Cslib.Complexity.Preimage.output_length_le machine input
    have hinput : input.length ≤ s.length + 1 := by
      simp only [input, List.length_append, length_delimit]
      dsimp [core] at ht
      omega
    have hP := hpSize.trans (TM2Composition.eval_mono P hinput)
    simp only [input, firstFrame_delimit, afterFrame_delimit] at hP
    unfold loopStep
    dsimp only
    split
    · omega
    · have h₁ := length_frames t
      have h₂ := length_frames (afterFrame t)
      have h₃ := length_afterFrame_le (firstFrame (afterFrame t))
      cases rev <;> simp only [fields, Bool.false_eq_true, ↓reduceIte, List.length_append,
        length_delimit] <;> omega
  have hIter (s : Word) (k : ℕ) :
      core ((loopStep rev piece)^[k] s) ≤ s.length ∧
      ((loopStep rev piece)^[k] s).length ≤ s.length + k * (2 + P.eval (s.length + 1)) := by
    induction k with
    | zero => exact ⟨hcore s, by simp⟩
    | succ k ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      exact ⟨(hstepCore _).trans ih.1, by have := hstepLen ih.1; omega⟩
  let L := Polynomial.X + (Polynomial.X + 1) *
    (Polynomial.C 6 + Polynomial.C 3 * P.comp (Polynomial.X + 1))
  have hpoly := hstep.iterate_of_length_bound L (fun s k hk => by
    have h₁ := (hIter s k).2
    have h₂ := TM2Composition.eval_mono P
      (show s.length + 1 ≤ (bitEncode s).length + 1 by simp [length_bitEncode_bits]; omega)
    have h₃ := Nat.mul_le_mul hk (show 2 + P.eval (s.length + 1) ≤
      2 + P.eval ((bitEncode s).length + 1) by omega)
    simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, length_bitEncode_bits] at *
    calc
      _ ≤ 3 * (s.length + k * (2 + P.eval (s.length + 1))) := Nat.mul_le_mul_left 3 h₁
      _ ≤ 3 * (s.length + (3 * s.length + 1) * (2 + P.eval (3 * s.length + 1))) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add_left h₃ _)
      _ = _ := by simp only [Nat.mul_add, Nat.mul_left_comm 3])
  exact ((polyPack hc (polyPack hxs (polyConst []))).comp hpoly).comp hO

private def frames (xs : List Word) : Word := (xs.map delimit).flatten

private theorem frames_cons (x : Word) (xs : List Word) :
    frames (x :: xs) = delimit x ++ frames xs := rfl

private def loopPieces (piece : Word → Word → Word) (c : Word) : List Word → List Word
  | [] => []
  | b :: bs => piece c (frames (b :: bs)) :: loopPieces piece c bs

private theorem loop_on_frames (rev : Bool) (piece : Word → Word → Word) (c : Word)
    (xs : List Word) (out : Word) (k : ℕ) (hk : xs.length ≤ k) :
    (loopStep rev piece)^[k] (fields c (frames xs) out) =
      fields c [] (if rev then (loopPieces piece c xs).reverse.flatten ++ out
        else out ++ (loopPieces piece c xs).flatten) := by
  induction k generalizing xs out with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    cases rev <;> simp [loopPieces, frames]
  | succ k ih =>
    rw [iterate_succ_apply]
    cases xs with
    | nil =>
      rw [show loopStep rev piece (fields c (frames []) out) =
          fields c (frames []) out by simp [loopStep, fields, frames]]
      exact ih [] out (by simp)
    | cons x xs =>
      have hne : (delimit x ++ frames xs).isEmpty = false := by
        cases x <;> rfl
      rw [show loopStep rev piece (fields c (frames (x :: xs)) out) =
          fields c (frames xs) (if rev then piece c (frames (x :: xs)) ++ out
            else out ++ piece c (frames (x :: xs))) by
        simp only [loopStep, fields, firstFrame_delimit, afterFrame_delimit]
        rw [frames_cons, afterFrame_delimit, hne]
        rfl]
      rw [ih xs _ (by simp at hk; omega)]
      cases rev <;> simp [loopPieces, List.append_assoc]

private theorem emitLoop_frames (rev : Bool) (piece : Word → Word → Word) (c : Word)
    (xs : List Word) :
    emitLoop rev piece c (frames xs) =
      (if rev then (loopPieces piece c xs).reverse.flatten
      else (loopPieces piece c xs).flatten) := by
  have hlen : xs.length ≤ (frames xs).length := length_le_length_flatten_delimit xs
  unfold emitLoop
  dsimp only
  rw [loop_on_frames]
  · cases rev <;> simp [fields]
  · simp only [length_bitEncode_bits, fields, List.length_append, length_delimit]
    omega

private def emitFrames (piece : Word → Word → Word) (c xs : Word) : Word :=
  emitLoop false (fun c xs => piece c (firstFrame xs)) c xs

private theorem polyEmitFrames {piece : Word → Word → Word}
    (h : IsPolyTime fun s => piece (firstFrame s) (afterFrame s))
    {c xs : Word → Word} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => emitFrames piece (c s) (xs s) := by
  apply polyEmitLoop false _ hc hxs
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
    (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp h

private theorem emitFrames_frames (piece : Word → Word → Word) (c : Word) (xs : List Word) :
    emitFrames piece c (frames xs) = xs.flatMap (piece c) := by
  rw [emitFrames, emitLoop_frames]
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [loopPieces, frames_cons, firstFrame_delimit, List.flatMap_cons,
      List.flatten_cons] using congrArg (piece c x ++ ·) ih

private def repeatBits (k : ℕ) (b : Bool) : Word → Word :=
  scan (fun (_ : Unit) _ => ((), List.replicate k b)) (fun _ => []) ()

private theorem polyRepeatBits (k : ℕ) (b : Bool) : IsPolyTime (repeatBits k b) :=
  polyScan _ _ _

private theorem repeatBits_eq (k : ℕ) (b : Bool) (w : Word) :
    repeatBits k b w = List.replicate (k * w.length) b := by
  induction w with
  | nil => simp [repeatBits, scan]
  | cons b' w ih =>
    change List.replicate k b ++ repeatBits k b w = _
    rw [ih, ← List.replicate_add]
    simp [Nat.mul_succ, Nat.add_comm]

private def unary (n : ℕ) : Word := List.replicate n true

private def names (w : Word) : Word :=
  emitLoop true (fun _ xs => delimit (repeatBits 1 true (afterFrame xs)))
    [] (repeatBits 1 false w)

private theorem polyNames : IsPolyTime names :=
  polyEmitLoop true ((polyAfterFrame.comp polyAfterFrame).comp
    ((polyRepeatBits 1 true).comp polyDelimit)) (polyConst []) (polyRepeatBits 1 false)

private theorem frames_replicate_nil (n : ℕ) :
    frames (List.replicate n []) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, frames_cons, delimit, ih]

private theorem names_spec (w : Word) :
    names w = frames ((List.range w.length).map unary) := by
  rw [names, repeatBits_eq, Nat.one_mul, ← frames_replicate_nil, emitLoop_frames]
  simp only [↓reduceIte]
  generalize w.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, loopPieces, List.reverse_cons, List.flatten_append]
    rw [ih, frames_cons, afterFrame_delimit, frames_replicate_nil, repeatBits_eq]
    simp only [List.length_replicate, Nat.one_mul, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    simp [List.range_succ, frames, unary]

open Computability Cslib.Complexity.ClosestBinarySucc

private def incScan : Word → Word :=
  scan (fun carry b => (carry && b, [Bool.xor carry b]))
    (fun carry => if carry then [true] else []) true

private theorem incScan_eq (w : Word) : incScan w = incBits w := by
  have hid (w : Word) :
      scan (fun carry b => (carry && b, [Bool.xor carry b]))
        (fun carry => if carry then [true] else []) false w = w := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [scan, ih]
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incScan, scan, hid, incBits, ← ih]

private theorem incScan_length (w : Word) : (incScan w).length ≤ w.length + 1 := by
  rw [incScan_eq]
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [incBits] at *; omega

private def countStep (s : Word) : Word :=
  let xs := firstFrame s
  let acc := afterFrame s
  if xs.isEmpty then s else delimit xs.tail ++ incScan acc

private def binaryLength (w : Word) : Word :=
  let initial := delimit w
  afterFrame (countStep^[(bitEncode initial).length + 1] initial)

private theorem polyBinaryLength : IsPolyTime binaryLength := by
  have hstep : IsPolyTime countStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyWordId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp (polyScan _ _ _)))
  have hlength (s : Word) : (countStep s).length ≤ s.length + 2 := by
    unfold countStep
    dsimp only
    split
    · omega
    · have h₁ := length_frames s
      have h₂ := incScan_length (afterFrame s)
      simp only [List.length_append, length_delimit, List.length_tail]
      omega
  exact (polyDelimit.comp (hstep.iterate 6 (fun s => by
    simp only [length_bitEncode_bits]
    have := hlength s
    omega))).comp polyAfterFrame

private theorem binaryLength_spec (w : Word) : binaryLength w = encodeNat w.length := by
  have hcount (k : ℕ) (w : Word) (n : ℕ) (hk : w.length ≤ k) :
      countStep^[k] (delimit w ++ encodeNat n) = delimit [] ++ encodeNat (n + w.length) := by
    induction k generalizing w n with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      simp
    | succ k ih =>
      rw [iterate_succ_apply]
      cases w with
      | nil =>
        rw [show countStep (delimit [] ++ encodeNat n) = delimit [] ++ encodeNat n by
          simp [countStep]]
        simpa using ih [] n (by simp)
      | cons b w =>
        rw [show countStep (delimit (b :: w) ++ encodeNat n) =
            delimit w ++ encodeNat (n + 1) by simp [countStep, incScan_eq, incBits_encodeNat]]
        rw [ih w (n + 1) (by simp at hk; omega)]
        simp [Nat.add_right_comm, Nat.add_assoc]
  let steps := (bitEncode (delimit w)).length + 1
  have hinitial : delimit w = delimit w ++ encodeNat 0 := (List.append_nil _).symm
  change afterFrame (countStep^[steps] (delimit w)) = _
  rw [hinitial, hcount]
  · simp
  · simp only [steps, length_delimit, length_bitEncode_bits]
    omega

private def unaryFields : Word → Word :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem unary_eq (n : ℕ) : unary n = List.replicate n true := rfl

private theorem unaryFields_cons (n : ℕ) (r : Word) :
    unaryFields (unary n ++ false :: r) = delimit (unary n) ++ unaryFields r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: true :: unaryFields (unary n ++ false :: r) =
      true :: true :: (delimit (unary n) ++ unaryFields r)
    rw [ih]

private def unaryTail : Word → Word :=
  scan (fun past b => if past then (true, [b]) else (!b, [])) (fun _ => []) false

private theorem unaryTail_cons (n : ℕ) (r : Word) :
    unaryTail (unary n ++ false :: r) = r := by
  have h (w : Word) :
      scan (fun past b => if past then (true, [b]) else (!b, [])) (fun _ => []) true w = w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, ih]
  induction n with
  | zero => simpa [unaryTail, unary, scan] using h r
  | succ n ih => simpa [unaryTail, unary, List.replicate_succ, scan] using ih

private def edgeStep (second b : Bool) : Bool × Word :=
  if second then
    if b then (true, [true, true]) else (false, [false])
  else if b then (false, [true, true, true, true]) else (true, [true, false])

private def edgeWords : Word → Word := scan edgeStep (fun _ => []) false

private theorem edgeWords_cons (u v : ℕ) (r : Word) :
    edgeWords (unary u ++ false :: (unary v ++ false :: r)) =
      delimit (delimit (unary u) ++ unary v) ++ edgeWords r := by
  have hv : scan edgeStep (fun _ => []) true (unary v ++ false :: r) =
      delimit (unary v) ++ edgeWords r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change true :: true :: scan edgeStep (fun _ => []) true (unary v ++ false :: r) =
        true :: true :: (delimit (unary v) ++ edgeWords r)
      rw [ih]
  induction u with
  | zero => simpa [edgeWords, unary, scan, edgeStep, delimit] using hv
  | succ u ih =>
    change true :: true :: true :: true ::
        edgeWords (unary u ++ false :: (unary v ++ false :: r)) =
      true :: true :: true :: true :: (delimit (delimit (unary u) ++ unary v) ++ edgeWords r)
    rw [ih]

private theorem edgeWords_encode (es : List (ℕ × ℕ)) :
    edgeWords (es.flatMap fun e => unary e.1 ++ false :: (unary e.2 ++ [false])) =
      frames (es.map fun e => delimit (unary e.1) ++ unary e.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [edgeWords_cons, ih, List.map_cons, frames_cons]

private def wordEq (x y : Word) : Bool := decide (decodeNat x = decodeNat y)

private theorem wordEq_unary (a b : ℕ) : wordEq (unary a) (unary b) = decide (a = b) := by
  have hv (n : ℕ) : decodeNat (unary n) = 2 ^ n - 1 := by
    rw [show unary n = encodeNat (2 ^ n - 1) from
      (Cslib.Complexity.DenseSAT.ToBinary.encodeNat_two_pow_sub_one n).symm]
    exact Option.some.inj (encodingNatBool.decode_encode (2 ^ n - 1))
  unfold wordEq
  rw [hv, hv]
  congr 1
  apply propext
  constructor
  · intro h
    have ha := Nat.one_le_two_pow (n := a)
    have hb := Nat.one_le_two_pow (n := b)
    apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    change 2 ^ a = 2 ^ b
    omega
  · rintro rfl
    rfl

private def matchEdge (uv e : Word) : Bool :=
  wordEq (firstFrame uv) (firstFrame e) && wordEq (afterFrame uv) (afterFrame e)

private theorem polyMatchEdge : IsPolyTime fun s => matchEdge (firstFrame s) (afterFrame s) :=
  ComplexityTheory.IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private def pairPiece (c v : Word) : Word :=
  let job := firstFrame c
  let u := firstFrame (afterFrame c)
  let data := afterFrame (afterFrame c)
  let source := firstFrame data
  let target := firstFrame (afterFrame data)
  let es := afterFrame (afterFrame data)
  let allowed := !wordEq u target && !wordEq v source && anyF matchEdge (delimit u ++ v) es
  if allowed then bitEncode (blockTasks none 0)
  else if wordEq v job then
    if wordEq u job then bitEncode ([1, 3, 1] : List ℕ) else bitEncode ([1, 2, 2] : List ℕ)
  else if wordEq u job then bitEncode ([2, 2, 1] : List ℕ) else bitEncode ([2, 1, 2] : List ℕ)

private theorem polyPairPiece : IsPolyTime fun s => pairPiece (firstFrame s) (afterFrame s) := by
  let hC := polyFirstFrame
  let hV := polyAfterFrame
  let hJ := hC.comp polyFirstFrame
  let hU := (hC.comp polyAfterFrame).comp polyFirstFrame
  let hData := (hC.comp polyAfterFrame).comp polyAfterFrame
  let hSrc := hData.comp polyFirstFrame
  let hTgt := (hData.comp polyAfterFrame).comp polyFirstFrame
  let hE := (hData.comp polyAfterFrame).comp polyAfterFrame
  have hA := ComplexityTheory.IsPolyTime.combine Bool.and
    (ComplexityTheory.IsPolyTime.combine Bool.and (polyNotB (polyNatEq hU hTgt))
      (polyNotB (polyNatEq hV hSrc)))
    (polyAnyF polyMatchEdge (polyPack hU hV) hE)
  exact polyIte hA (polyConst _)
    (polyIte (polyNatEq hV hJ)
      (polyIte (polyNatEq hU hJ) (polyConst _) (polyConst _))
      (polyIte (polyNatEq hU hJ) (polyConst _) (polyConst _)))

private theorem pairPiece_spec (s t j u v : ℕ) (es : List (ℕ × ℕ)) :
    pairPiece (fields (unary j) (unary u)
      (fields (unary s) (unary t) (frames (es.map fun e => delimit (unary e.1) ++ unary e.2))))
      (unary v) =
    bitEncode (blockTasks (if (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s then none else some (u, v)) j) := by
  have harc : anyF matchEdge (delimit (unary u) ++ unary v)
      (frames (es.map fun e => delimit (unary e.1) ++ unary e.2)) = decide ((u, v) ∈ es) := by
    simp only [anyF, frames, undelimitBlocks_flatten_delimit, List.any_map,
      Function.comp_def, matchEdge, firstFrame_delimit, afterFrame_delimit, wordEq_unary]
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih, Prod.ext_iff, eq_comm]
  simp only [pairPiece, fields, firstFrame_delimit, afterFrame_delimit, wordEq_unary, harc]
  have hAllowed : (!decide (u = t) && !decide (v = s) && decide ((u, v) ∈ es)) = true ↔
      (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s := by
    simp [and_assoc, and_comm]
  simp only [hAllowed]
  split
  · rfl
  · by_cases hu : u = j <;> by_cases hv : v = j <;>
      simp [hu, hv, blockTasks, firstBoundary, secondBoundary]

private def sourcePiece (c u : Word) : Word :=
  emitFrames pairPiece (fields (firstFrame (afterFrame c)) u (afterFrame (afterFrame c)))
    (firstFrame c)

private theorem polySourcePiece : IsPolyTime fun s => sourcePiece (firstFrame s) (afterFrame s) :=
  polyEmitFrames polyPairPiece
    (polyPack ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame) (polyPack polyAfterFrame
      ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)))
    (polyFirstFrame.comp polyFirstFrame)

private def jobPiece (c j : Word) : Word :=
  delimit (bitEncode (blockTasks none 0) ++
    emitFrames sourcePiece (fields (firstFrame c) j (afterFrame c)) (firstFrame c))

private theorem polyJobPiece : IsPolyTime fun s => jobPiece (firstFrame s) (afterFrame s) := by
  have hnames := polyFirstFrame.comp polyFirstFrame
  have h := polyEmitFrames polySourcePiece
    (polyPack hnames (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))) hnames
  exact (polyAppend (polyConst _) h).comp polyDelimit

private theorem encodeList_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change frames ((xs ++ ys).map bitEncode) = frames (xs.map bitEncode) ++ frames (ys.map bitEncode)
  simp [frames]

private theorem encodeList_flatMap {α β : Type} [BitstringEncoding β] (xs : List α)
    (f : α → List β) : bitEncode (xs.flatMap f) = xs.flatMap (fun x => bitEncode (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList_append, ih]

private theorem sourcePiece_spec (s t j u n : ℕ) (es : List (ℕ × ℕ)) :
    sourcePiece (fields (names (unary n)) (unary j)
      (fields (unary s) (unary t) (frames (es.map fun e => delimit (unary e.1) ++ unary e.2))))
      (unary u) =
    bitEncode ((List.range n).flatMap fun v =>
      blockTasks (if (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s then none else some (u, v)) j) := by
  have hns : names (unary n) = frames ((List.range n).map unary) := by simp [names_spec, unary]
  unfold sourcePiece
  rw [fields_first, fields_after, firstFrame_delimit, afterFrame_delimit, hns,
    emitFrames_frames, encodeList_flatMap, List.flatMap_map]
  simp only [pairPiece_spec]

private theorem jobPiece_spec (s t j n : ℕ) (es : List (ℕ × ℕ)) :
    jobPiece (delimit (names (unary n)) ++
      fields (unary s) (unary t) (frames (es.map fun e => delimit (unary e.1) ++ unary e.2)))
      (unary j) = delimit (bitEncode (route (graphBlocks s t n es) j)) := by
  let data := fields (unary s) (unary t)
    (frames (es.map fun e => delimit (unary e.1) ++ unary e.2))
  have hns : names (unary n) = frames ((List.range n).map unary) := by simp [names_spec, unary]
  have hEmit :
      emitFrames sourcePiece (fields (names (unary n)) (unary j) data) (names (unary n)) =
        (List.range n).flatMap (fun u =>
          sourcePiece (fields (names (unary n)) (unary j) data) (unary u)) := by
    conv_lhs => arg 3; rw [hns]
    rw [emitFrames_frames, List.flatMap_map]
  simp only [jobPiece, firstFrame_delimit, afterFrame_delimit]
  change delimit (bitEncode (blockTasks none 0) ++
    emitFrames sourcePiece (fields (names (unary n)) (unary j) data) (names (unary n))) = _
  rw [hEmit]
  simp only [data, sourcePiece_spec, route, graphBlocks, List.flatMap_cons, List.flatMap_assoc,
    List.flatMap_map, encodeList_append, encodeList_flatMap, blockTasks, firstBoundary,
    secondBoundary, Option.any_none, Bool.false_eq_true, ↓reduceIte]

private def squareWord (w : Word) : Word :=
  emitFrames (fun c _ => c) w (repeatBits 1 false w)

private theorem polySquareWord : IsPolyTime squareWord :=
  polyEmitFrames polyFirstFrame polyWordId (polyRepeatBits 1 false)

private theorem squareWord_length (w : Word) : (squareWord w).length = w.length * w.length := by
  rw [squareWord, repeatBits_eq, Nat.one_mul, ← frames_replicate_nil, emitFrames_frames]
  simp [List.flatMap_replicate, List.length_flatten]

private def graphSize (x : Word) : Word :=
  firstFrame (afterFrame (afterFrame (unaryFields x)))

private def graphData (x : Word) : Word :=
  let fr := unaryFields x
  fields (firstFrame fr) (firstFrame (afterFrame fr))
    (edgeWords (unaryTail (unaryTail (unaryTail x))))

private def squarePlusOne (x : Word) : Word := true :: squareWord (graphSize x)

private def processorCode : Word → Word :=
  binaryLength ∘ (repeatBits 3 true ∘ squarePlusOne)

private def deadlineTicks (x : Word) : Word :=
  repeatBits 5 true (squarePlusOne x) ++ repeatBits 2 true (graphSize x).tail

private def deadlineCode : Word → Word := binaryLength ∘ deadlineTicks

private def jobsCode (x : Word) : Word :=
  let ns := names (graphSize x)
  emitFrames jobPiece (delimit ns ++ graphData x) ns

private def emitSchedule (x : Word) : Word :=
  fields (processorCode x) (jobsCode x) (deadlineCode x)

private theorem polyGraphSize : IsPolyTime graphSize := by
  have h : IsPolyTime unaryFields := polyScan _ _ _
  exact ((h.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyGraphData : IsPolyTime graphData := by
  have hFr : IsPolyTime unaryFields := polyScan _ _ _
  have hU : IsPolyTime unaryTail := polyScan _ _ _
  have hE : IsPolyTime edgeWords := polyScan _ _ _
  exact polyPack (hFr.comp polyFirstFrame)
    (polyPack ((hFr.comp polyAfterFrame).comp polyFirstFrame) (((hU.comp hU).comp hU).comp hE))

private theorem polySquarePlusOne : IsPolyTime squarePlusOne :=
  polyAppend (polyConst [true]) (polyGraphSize.comp polySquareWord)

private theorem polyProcessorCode : IsPolyTime processorCode :=
  (polySquarePlusOne.comp (polyRepeatBits 3 true)).comp polyBinaryLength

private theorem polyDeadlineTicks : IsPolyTime deadlineTicks := by
  have hBlocks : IsPolyTime (repeatBits 5 true ∘ squarePlusOne) :=
    polySquarePlusOne.comp (polyRepeatBits 5 true)
  have hGaps : IsPolyTime (repeatBits 2 true ∘ (List.tail ∘ graphSize)) :=
    (polyGraphSize.comp polyTail).comp (polyRepeatBits 2 true)
  exact polyAppend hBlocks hGaps

private theorem polyDeadlineCode : IsPolyTime deadlineCode :=
  polyDeadlineTicks.comp polyBinaryLength

private theorem polyJobsCode : IsPolyTime jobsCode := by
  have hNames : IsPolyTime (fun x => names (graphSize x)) := polyGraphSize.comp polyNames
  exact polyEmitFrames polyJobPiece (polyPack hNames polyGraphData) hNames

private theorem polyEmitSchedule : IsPolyTime emitSchedule :=
  polyPack polyProcessorCode (polyPack polyJobsCode polyDeadlineCode)

private theorem graphBlocks_length (s t n : ℕ) (es : List (ℕ × ℕ)) :
    (graphBlocks s t n es).length = n * n := by
  simp [graphBlocks, List.length_flatMap]

private theorem emitSchedule_spec (s t n : ℕ) (es : List (ℕ × ℕ)) :
    emitSchedule (Path.encodeP s t n es) = bitEncode (instanceOf n (graphBlocks s t n es)) := by
  have hSize : graphSize (Path.encodeP s t n es) = unary n := by
    simp only [graphSize, Path.encodeP, encodeE, ← unary_eq, unaryFields_cons,
      afterFrame_delimit, firstFrame_delimit]
  have hData : graphData (Path.encodeP s t n es) =
      fields (unary s) (unary t) (frames (es.map fun e => delimit (unary e.1) ++ unary e.2)) := by
    simp only [graphData, Path.encodeP, encodeE, ← unary_eq, unaryFields_cons, afterFrame_delimit,
      firstFrame_delimit, unaryTail_cons, edgeWords_encode]
  have hNames : names (unary n) = frames ((List.range n).map unary) := by simp [names_spec, unary]
  have hProc : processorCode (Path.encodeP s t n es) =
      encodeNat (processors (graphBlocks s t n es)) := by
    simp only [processorCode, Function.comp_apply, squarePlusOne, hSize, binaryLength_spec,
      repeatBits_eq,
      List.length_replicate, List.length_cons, squareWord_length, unary_eq, processors,
      graphBlocks_length]
  have hDeadline : deadlineCode (Path.encodeP s t n es) =
      encodeNat (5 * ((graphBlocks s t n es).length + 1) + 2 * (n - 1)) := by
    simp only [deadlineCode, Function.comp_apply, deadlineTicks, squarePlusOne, hSize,
      binaryLength_spec, repeatBits_eq,
      List.length_append, List.length_replicate, List.length_cons, squareWord_length,
      List.length_tail, unary_eq, graphBlocks_length]
  have hJobs : jobsCode (Path.encodeP s t n es) =
      bitEncode (List.ofFn fun j : Fin n => route (graphBlocks s t n es) j) := by
    unfold jobsCode
    dsimp only
    rw [hSize, hData]
    conv_lhs => arg 3; rw [hNames]
    rw [emitFrames_frames, List.flatMap_map]
    simp only [jobPiece_spec]
    change (List.range n).flatMap (fun j => delimit (bitEncode (route (graphBlocks s t n es) j))) =
      (((List.ofFn fun j : Fin n => route (graphBlocks s t n es) j).map bitEncode).map
        delimit).flatten
    simp only [List.flatMap_def, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map, Function.comp_def]
  rw [emitSchedule, hProc, hJobs, hDeadline]
  rfl

end FramedLoops

private theorem emit_correct {s t n : ℕ} (hs : s < n) (ht : t < n) (es : List (ℕ × ℕ)) :
    hamPathDec (Path.encodeP s t n es) = noWaitFlowShopSchedulingDec
      (emitSchedule (Path.encodeP s t n es)) := by
  apply Bool.eq_iff_iff.mpr
  rw [hamPathDec_encodeP, emitSchedule_spec, decide_instance]
  exact ⟨fun ⟨_, hp⟩ => respects_of_ham hp, fun ⟨e, he⟩ => ham_of_respects hs ht e he⟩

end Helpers

/-- **SAT reduces to NO-WAIT FLOW-SHOP SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16]; Lenstra, Rinnooy Kan, and
Brucker (1977); Papadimitriou and Kanellakis (1980). -/
public theorem satDec_polyManyOneRed_noWaitFlowShopScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec noWaitFlowShopSchedulingDec := by
  refine ⟨emitSchedule ∘ Cslib.Complexity.Karp.reduceHam,
    Cslib.Complexity.Karp.isPolyTime_reduceHam.comp polyEmitSchedule, ?_⟩
  intro x
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam]
  simp only [Cslib.Complexity.Karp.reduceHam, Function.comp_def]
  split
  · unfold Cslib.Complexity.Karp.toHam
    apply emit_correct
    · simp only [Cslib.Complexity.Karp.hpT, Nat.zero_mul, Nat.add_zero]
      omega
    · omega
  · apply emit_correct (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
