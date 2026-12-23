/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BinaryCsp
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times)

This module proves `satDec_polyManyOneRed_fixedStartTwoMachineTypesCost`: SAT has a
polynomial-time many-one reduction to the decision problem of
`CSLibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCostDefs`.

The reduction, derived here, composes the reduction from SAT to BINARY CONSTRAINT SATISFACTION
(`BinaryCsp.satDec_polyManyOneRed_binaryCsp`) with a reduction from BINARY CONSTRAINT SATISFACTION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost

/-! ### Schedules of an indexed list of tasks -/

-- The end of a task on a fast or a slow machine.
private def stop (t : ℕ × ℕ × ℕ) (fast : Bool) : ℕ := t.1 + if fast then t.2.2 else t.2.1

-- A schedule of the tasks `f a`, for `a` in `l`, on `ms` slow and `mf` fast machines: `φ a` says
-- whether task `a` runs on a fast machine, and `μ a` is the number of its machine.
private def Scheduled {ι : Type} (l : List ι) (f : ι → ℕ × ℕ × ℕ) (ms mf : ℕ) (φ : ι → Bool)
    (μ : ι → ℕ) : Prop :=
  (∀ a ∈ l, μ a < if φ a then mf else ms) ∧
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → φ a = φ b → μ a = μ b →
      stop (f a) (φ a) ≤ (f b).1 ∨ stop (f b) (φ b) ≤ (f a).1

private theorem feasible_map {ι : Type} {l : List ι} (hl : l.Nodup) (f : ι → ℕ × ℕ × ℕ)
    (cs cf B : ℕ) :
    FixedStartTwoMachineTypesCostFeasible (l.map f, cs, cf, B) ↔
      ∃ ms mf φ μ, ms * cs + mf * cf ≤ B ∧ Scheduled l f ms mf φ μ := by
  classical
  constructor
  · rintro ⟨ms, mf, σ, hB, h⟩
    have hi {a : ι} (ha : a ∈ l) : l.idxOf a < (l.map f).length := by
      simpa using List.idxOf_lt_length_iff.2 ha
    refine ⟨ms, mf,
      fun a => if h : l.idxOf a < (l.map f).length then (σ ⟨_, h⟩).isRight else false,
      fun a => if h : l.idxOf a < (l.map f).length then (σ ⟨_, h⟩).elim Fin.val Fin.val else 0,
      hB, fun a ha => ?_, fun a ha b hb hab hφ hμ => ?_⟩
    · simp only [hi ha, ↓reduceDIte]
      rcases σ ⟨_, hi ha⟩ with k | k <;> simp
    · simp only [hi ha, hi hb, ↓reduceDIte] at hφ hμ ⊢
      have hne : (⟨_, hi ha⟩ : Fin (l.map f).length) ≠ ⟨_, hi hb⟩ := fun he =>
        hab ((List.idxOf_inj ha).1 (Fin.mk.inj he))
      have hσ : σ ⟨_, hi ha⟩ = σ ⟨_, hi hb⟩ := by
        rcases h₁ : σ ⟨_, hi ha⟩ with k | k <;> rcases h₂ : σ ⟨_, hi hb⟩ with k' | k' <;>
          simp_all [Fin.ext_iff]
      have key := h _ _ hne hσ
      have hs (c : ι) (hc : c ∈ l) :
          release (l.map f, cs, cf, B) ⟨_, hi hc⟩ + duration (l.map f, cs, cf, B) ⟨_, hi hc⟩
            (σ ⟨_, hi hc⟩) = stop (f c) (σ ⟨_, hi hc⟩).isRight := by
        rcases σ ⟨_, hi hc⟩ with k | k <;> simp [release, duration, stop]
      rw [hs a ha, hs b hb] at key
      simpa [release] using key
  · rintro ⟨ms, mf, φ, μ, hB, h₁, h₂⟩
    have hlen (j : Fin (l.map f).length) : j.1 < l.length := by simpa using j.2
    have hm (j : Fin (l.map f).length) : l[j.1]'(hlen j) ∈ l := List.getElem_mem _
    refine ⟨ms, mf, fun j => if h : φ (l[j.1]'(hlen j)) then
        .inr ⟨μ (l[j.1]'(hlen j)), by simpa [h] using h₁ _ (hm j)⟩
      else .inl ⟨μ (l[j.1]'(hlen j)), by simpa [h] using h₁ _ (hm j)⟩, hB, fun j k hjk hσ => ?_⟩
    have hne : l[j.1]'(hlen j) ≠ l[k.1]'(hlen k) := fun he =>
      hjk (Fin.ext (hl.getElem_inj_iff.1 he))
    have hφ : φ (l[j.1]'(hlen j)) = φ (l[k.1]'(hlen k)) := by
      by_cases ha : φ (l[j.1]'(hlen j)) <;> by_cases hb : φ (l[k.1]'(hlen k)) <;> simp_all
    have hμ : μ (l[j.1]'(hlen j)) = μ (l[k.1]'(hlen k)) := by
      by_cases ha : φ (l[j.1]'(hlen j)) <;> by_cases hb : φ (l[k.1]'(hlen k)) <;> simp_all
    have key := h₂ _ (hm j) _ (hm k) hne hφ hμ
    simp only [stop] at key
    simp only [release, List.get_eq_getElem, List.getElem_map]
    convert key using 3 <;> split_ifs <;> simp [duration]

/-! ### The instance of a list of rows -/

-- The instance has one period for each row and `2 * n` positions, of which `n` hold a token in each
-- period but the last. A position holds a token when its task runs on a fast machine. A row is a
-- list of positions, and at least one of them has to be empty.

-- The start of period `j`. Position `q` is time `2 * q` of a period. The check of a period starts
-- at its time `4 * n` and lasts two units of time.
private def base (n j : ℕ) : ℕ := j * (4 * n + 4)

private theorem base_succ (n j : ℕ) : base n (j + 1) = base n j + (4 * n + 4) := by
  unfold base; ring

private theorem base_le (n : ℕ) {j k : ℕ} (d : ℕ) (h : j + d ≤ k) :
    base n j + d * (4 * n + 4) ≤ base n k := by
  unfold base
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ h

-- Task `q` of period `j`, whose row is `K`.
-- * `q < 2 * n`: the task of position `q`. It runs from this position to the same position of
--   period `j + 1` on a fast machine, and to the check of period `j + 1` on a slow one: to the
--   start of the check if `q` is in `K`, else to its end.
-- * `q = 2 * n + i` with `i < n`: a filler. It runs from the end of the check of period `j` to
--   position `2 * i` of period `j + 1` on a slow machine, one unit less on a fast one.
-- * `q = 3 * n`: the task of the check of period `j + 1`. It runs during this check on a slow
--   machine, one unit less on a fast one.
private def task (n j : ℕ) (K : List ℕ) (q : ℕ) : ℕ × ℕ × ℕ :=
  if q < 2 * n then
    (base n j + 2 * q, (if q ∈ K then 8 * n + 4 else 8 * n + 6) - 2 * q, 4 * n + 4)
  else if q < 3 * n then
    (base n j + (4 * n + 2), 4 * (q - 2 * n) + 2, 4 * (q - 2 * n) + 1)
  else (base n (j + 1) + 4 * n, 2, 1)

-- The pairs of one of `m` periods and a task of it.
private def cells (n m : ℕ) : List (ℕ × ℕ) := List.range m ×ˢ List.range (3 * n + 1)

private theorem mem_cells {n m : ℕ} {a : ℕ × ℕ} : a ∈ cells n m ↔ a.1 < m ∧ a.2 ≤ 3 * n := by
  obtain ⟨j, q⟩ := a
  simp [cells]

private theorem nodup_cells (n m : ℕ) : (cells n m).Nodup :=
  List.Nodup.product List.nodup_range List.nodup_range

private def cell (n : ℕ) (R : List (List ℕ)) (a : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  task n a.1 (R.getD a.1 []) a.2

-- The bound is the cost of `2 * n` slow and `n` fast machines.
private def schedule (n : ℕ) (R : List (List ℕ)) : FixedStartTwoMachineTypesCostInstance :=
  ((cells n R.length).map (cell n R), 3 * n + 1, 3 * n + 2,
    2 * n * (3 * n + 1) + n * (3 * n + 2))

/-! ### Counting the machines in use -/

section Sound

variable {n ms mf : ℕ} {R : List (List ℕ)} {φ : ℕ × ℕ → Bool} {μ : ℕ × ℕ → ℕ}

-- Task `a` runs at time `t`.
private def Live (n : ℕ) (R : List (List ℕ)) (φ : ℕ × ℕ → Bool) (t : ℕ) (a : ℕ × ℕ) : Prop :=
  a ∈ cells n R.length ∧ (cell n R a).1 ≤ t ∧ t < stop (cell n R a) (φ a)

private theorem live_position {j q t : ℕ} (hj : j < R.length) (hq : q < 2 * n)
    (h₁ : base n j + 2 * q ≤ t) (h₂ : t < base n (j + 1) + 2 * q) : Live n R φ t (j, q) := by
  refine ⟨mem_cells.2 ⟨hj, by dsimp only; omega⟩, ?_⟩
  rw [base_succ] at h₂
  simp only [cell, task, hq, ↓reduceIte, stop]
  split_ifs <;> omega

private theorem live_slow {j q t : ℕ} (hj : j < R.length) (hq : q < 2 * n)
    (h₁ : base n j + 2 * q ≤ t) (hφ : φ (j, q) = false)
    (h₂ : t < base n (j + 1) + 4 * n ∨ q ∉ R.getD j [] ∧ t < base n (j + 1) + 4 * n + 2) :
    Live n R φ t (j, q) := by
  refine ⟨mem_cells.2 ⟨hj, by dsimp only; omega⟩, ?_⟩
  rw [base_succ] at h₂
  simp only [cell, task, hq, ↓reduceIte, stop, hφ, Bool.false_eq_true]
  split_ifs with h
  · simp only [h, not_true_eq_false, false_and, or_false] at h₂
    omega
  · omega

private theorem live_filler {j i t : ℕ} (hj : j < R.length) (hi : i < n)
    (h₁ : base n j + (4 * n + 2) ≤ t) (h₂ : t + 1 < base n (j + 1) + 4 * i) :
    Live n R φ t (j, 2 * n + i) := by
  refine ⟨mem_cells.2 ⟨hj, by dsimp only; omega⟩, ?_⟩
  rw [base_succ] at h₂
  simp only [cell, task, show ¬ 2 * n + i < 2 * n by omega, show 2 * n + i < 3 * n by omega,
    ↓reduceIte, stop, Nat.add_sub_cancel_left]
  split_ifs <;> omega

private theorem live_check {j : ℕ} (hj : j < R.length) :
    Live n R φ (base n (j + 1) + 4 * n) (j, 3 * n) := by
  refine ⟨mem_cells.2 ⟨hj, le_rfl⟩, ?_⟩
  simp only [cell, task, show ¬ 3 * n < 2 * n by omega, lt_irrefl, ↓reduceIte, stop]
  split_ifs <;> omega

private theorem card_live (hS : Scheduled (cells n R.length) (cell n R) ms mf φ μ) {t : ℕ}
    {S : Finset (ℕ × ℕ)} (h : ∀ a ∈ S, Live n R φ t a) :
    (S.filter fun a => φ a = true).card ≤ mf ∧ S.card ≤ ms + mf := by
  have key (b : Bool) : (S.filter fun a => φ a = b).card ≤ if b then mf else ms := by
    simpa using Finset.card_le_card_of_injOn (t := Finset.range (if b then mf else ms)) μ
      (fun a ha => by
        obtain ⟨haS, rfl⟩ := Finset.mem_filter.1 ha
        simpa using hS.1 a (h a haS).1)
      (fun a ha c hc hac => by
        obtain ⟨haS, hab⟩ := Finset.mem_filter.1 ha
        obtain ⟨hcS, hcb⟩ := Finset.mem_filter.1 hc
        by_contra hne
        have h₁ := hS.2 a (h a haS).1 c (h c hcS).1 hne (hab.trans hcb.symm) hac
        have h₂ := (h a haS).2
        have h₃ := (h c hcS).2
        omega)
  have h₁ := key true
  have h₂ := key false
  have h₃ := Finset.card_filter_add_card_filter_not (s := S) (fun a => φ a = true)
  simp only [Bool.not_eq_true, ↓reduceIte, Bool.false_eq_true] at h₁ h₂ h₃
  exact ⟨h₁, by omega⟩

-- The bounds given by `2 * n` slow and `n` fast machines, for tasks `A` of period `j + 1` and `B`
-- of period `j` that run at the same time.
private structure Tight (n : ℕ) (R : List (List ℕ)) (φ : ℕ × ℕ → Bool) : Prop where
  all (t j : ℕ) {A B : Finset ℕ} : (∀ q ∈ A, Live n R φ t (j + 1, q)) →
    (∀ q ∈ B, Live n R φ t (j, q)) → A.card + B.card ≤ 3 * n
  fast (t j : ℕ) {A B : Finset ℕ} : (∀ q ∈ A, Live n R φ t (j + 1, q) ∧ φ (j + 1, q) = true) →
    (∀ q ∈ B, Live n R φ t (j, q) ∧ φ (j, q) = true) → A.card + B.card ≤ n

-- All `3 * n` machines are used at the end of the first check, so the bound on the cost leaves only
-- `n` fast machines.
private theorem tight (hS : Scheduled (cells n R.length) (cell n R) ms mf φ μ)
    (hR : 0 < R.length)
    (hB : ms * (3 * n + 1) + mf * (3 * n + 2) ≤ 2 * n * (3 * n + 1) + n * (3 * n + 2)) :
    Tight n R φ := by
  have h₁ : 3 * n ≤ ms + mf := by
    have h := (card_live hS (t := base n 0 + (4 * n + 2)) (S := {0} ×ˢ Finset.range (3 * n))
      fun a ha => by
        obtain ⟨j, q⟩ := a
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at ha
        obtain ⟨rfl, hq⟩ := ha
        rcases lt_or_ge q (2 * n) with h | h
        · exact live_position hR h (by omega) (by rw [base_succ]; omega)
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
          exact live_filler hR (by omega) le_rfl (by rw [base_succ]; omega)).2
    simpa using h
  have h₂ : ms + mf ≤ 3 * n := by
    by_contra h
    have := Nat.mul_le_mul_right (3 * n + 1) (show 3 * n + 1 ≤ ms + mf by omega)
    nlinarith
  have h₃ : mf ≤ n := by
    have := congrArg (· * (3 * n + 1)) (h₂.antisymm h₁)
    simp only [add_mul] at this
    nlinarith
  have hcard (j : ℕ) (A B : Finset ℕ) :
      (({j + 1} ×ˢ A) ∪ ({j} ×ˢ B) : Finset (ℕ × ℕ)).card = A.card + B.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun a => by
      simp only [Finset.mem_product, Finset.mem_singleton]
      omega)]
    simp
  have hmem {j : ℕ} {A B : Finset ℕ} {p : ℕ × ℕ → Prop} (hA : ∀ q ∈ A, p (j + 1, q))
      (hB : ∀ q ∈ B, p (j, q)) : ∀ a ∈ ({j + 1} ×ˢ A) ∪ ({j} ×ˢ B), p a := by
    rintro ⟨i, q⟩ ha
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton] at ha
    rcases ha with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    exacts [hA q hq, hB q hq]
  refine ⟨fun t j A B hA hB => ?_, fun t j A B hA hB => ?_⟩
  · have := (card_live hS (hmem hA hB)).2
    rw [hcard] at this
    omega
  · have h := hmem (p := fun a => Live n R φ t a ∧ φ a = true) hA hB
    have := (card_live hS fun a ha => (h a ha).1).1
    rw [Finset.filter_true_of_mem fun a ha => (h a ha).2, hcard] at this
    omega

/-! ### The number of tokens in an initial segment of the positions -/

private def tokens (φ : ℕ × ℕ → Bool) (j q : ℕ) : ℕ :=
  ((Finset.range q).filter fun p => φ (j, p) = true).card

private theorem tokens_succ (φ : ℕ × ℕ → Bool) (j q : ℕ) :
    tokens φ j (q + 1) = tokens φ j q + if φ (j, q) = true then 1 else 0 := by
  unfold tokens
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

private theorem tokens_add_empty (φ : ℕ × ℕ → Bool) (j q : ℕ) :
    tokens φ j q + ((Finset.range q).filter fun p => φ (j, p) = false).card = q := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range q)
    (fun p => φ (j, p) = true)
  simpa [tokens] using h

-- Count the tasks that run at position `2 * i + 1` of period `j + 1`.
private theorem le_tokens (h : Tight n R φ) {i j : ℕ} (hj : j + 1 < R.length) (hi : i < n) :
    i + 1 ≤ tokens φ j (2 * i + 2) := by
  have h₁ := h.all (base n (j + 1) + (4 * i + 2)) j (A := Finset.range (2 * i + 2))
    (B := (Finset.Ico (2 * i + 2) (2 * n) ∪ Finset.Ico (2 * n + (i + 1)) (3 * n)) ∪
      (Finset.range (2 * i + 2)).filter fun p => φ (j, p) = false)
    (fun q hq => by
      rw [Finset.mem_range] at hq
      exact live_position hj (by omega) (by omega) (by rw [base_succ n (j + 1)]; omega))
    (fun q hq => by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hq
      rcases hq with (hq | hq) | hq
      · exact live_position (by omega) (by omega) (by rw [base_succ]; omega) (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * n ≤ q by omega)
        exact live_filler (by omega) (by omega) (by rw [base_succ]; omega) (by omega)
      · exact live_slow (by omega) (by omega) (by rw [base_succ]; omega) hq.2
          (Or.inl (by omega)))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun q => by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega),
    Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun q => by
      simp only [Finset.mem_Ico]
      omega), Nat.card_Ico, Nat.card_Ico, Finset.card_range] at h₁
  have h₂ := tokens_add_empty φ j (2 * i + 2)
  omega

private theorem tokens_all (h : Tight n R φ) {j : ℕ} (hj : j + 1 < R.length) :
    tokens φ j (2 * n) = n := by
  refine le_antisymm ?_ ?_
  · have h₁ := h.fast (base n j + 4 * n) j (A := ∅)
      (B := (Finset.range (2 * n)).filter fun p => φ (j, p) = true) (by simp) (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        exact ⟨live_position (by omega) hq.1 (by omega) (by rw [base_succ]; omega), hq.2⟩)
    rwa [Finset.card_empty, Nat.zero_add] at h₁
  · rcases Nat.eq_zero_or_pos n with h₀ | h₀
    · omega
    · have h₁ := le_tokens h hj (show n - 1 < n by omega)
      rw [show 2 * (n - 1) + 2 = 2 * n by omega] at h₁
      omega

-- Tokens only move to higher positions: count the tasks on fast machines at position `q` of period
-- `j + 1`.
private theorem tokens_step (h : Tight n R φ) {j q : ℕ} (hj : j + 1 < R.length)
    (hq : q < 2 * n) : tokens φ (j + 1) (q + 1) ≤ tokens φ j (q + 1) := by
  have h₁ := h.fast (base n (j + 1) + 2 * q) j
    (A := (Finset.range (q + 1)).filter fun p => φ (j + 1, p) = true)
    (B := (Finset.Ico (q + 1) (2 * n)).filter fun p => φ (j, p) = true)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨live_position hj (by omega) (by omega) (by rw [base_succ n (j + 1)]; omega), hp.2⟩)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      exact ⟨live_position (by omega) (by omega) (by rw [base_succ]; omega) (by omega), hp.2⟩)
  have h₂ := tokens_all h hj
  have h₃ : tokens φ j (2 * n) = tokens φ j (q + 1) +
      ((Finset.Ico (q + 1) (2 * n)).filter fun p => φ (j, p) = true).card := by
    unfold tokens
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun p => by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega), ← Finset.filter_union]
    congr 2
    ext p
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  change tokens φ (j + 1) (q + 1) + _ ≤ n at h₁
  omega

private theorem tokens_anti (h : Tight n R φ) {j k q : ℕ} (hjk : j ≤ k) (hk : k + 1 < R.length)
    (hq : q < 2 * n) : tokens φ k (q + 1) ≤ tokens φ j (q + 1) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (tokens_step h (by omega) hq).trans (ih (by omega))

-- Every row but the last has an empty position: count the tasks that run at the start of the check
-- of period `j + 1`.
private theorem exists_empty (h : Tight n R φ) {j : ℕ} (hj : j + 1 < R.length) :
    ∃ p ∈ R.getD j [], p < 2 * n ∧ φ (j, p) = false := by
  by_contra hne
  push Not at hne
  have h₁ := h.all (base n (j + 1) + 4 * n) j (A := Finset.range (2 * n))
    (B := insert (3 * n) ((Finset.range (2 * n)).filter fun p => φ (j, p) = false))
    (fun q hq => by
      rw [Finset.mem_range] at hq
      exact live_position hj hq (by omega) (by rw [base_succ n (j + 1)]; omega))
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hq
      rcases hq with rfl | ⟨hq, hs⟩
      · exact live_check (by omega)
      · exact live_slow (by omega) hq (by rw [base_succ]; omega) hs
          (Or.inr ⟨fun hK => hne q hK hq hs, by omega⟩))
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_filter, Finset.mem_range]; omega), Finset.card_range] at h₁
  have h₂ := tokens_all h hj
  have h₃ := tokens_add_empty φ j (2 * n)
  omega

/-! ### Rows that keep one token at each pair of positions -/

private theorem tokens_pair (h : Tight n R φ) (hR : ∀ i < n, R.getD i [] = [2 * i, 2 * i + 1])
    {i j : ℕ} (hi : i ≤ n) (hij : i ≤ j + 1) (hj : j + 1 < R.length) :
    tokens φ j (2 * i) = i := by
  induction i generalizing j with
  | zero => simp [tokens]
  | succ i ih =>
    refine le_antisymm ?_ (le_tokens h hj (by omega))
    have h₁ := tokens_anti h (show i ≤ j by omega) hj (show 2 * i + 1 < 2 * n by omega)
    have h₂ : tokens φ i (2 * i) = i := ih (by omega) (by omega) (by omega)
    obtain ⟨p, hp, -, hs⟩ := exists_empty h (show i + 1 < R.length by omega)
    rw [hR i (by omega)] at hp
    have h₃ := tokens_succ φ i (2 * i)
    have h₄ := tokens_succ φ i (2 * i + 1)
    have h₅ : φ (i, 2 * i) = false ∨ φ (i, 2 * i + 1) = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [Or.inl hs, Or.inr hs]
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    rcases h₅ with h₅ | h₅ <;> simp only [h₅, Bool.false_eq_true, ↓reduceIte] at h₃ h₄ <;>
      split_ifs at h₃ h₄ <;> omega

private theorem on_of_off_empty (h : Tight n R φ)
    (hR : ∀ i < n, R.getD i [] = [2 * i, 2 * i + 1]) {i j : ℕ} (hi : i < n) (hij : n ≤ j)
    (hj : j + 1 < R.length) (he : φ (j, 2 * i + 1) = false) : φ (j, 2 * i) = true := by
  have h₁ := tokens_pair h hR hi.le (by omega) hj
  have h₂ := tokens_pair h hR (show i + 1 ≤ n from hi) (by omega) hj
  have h₃ := tokens_succ φ j (2 * i)
  have h₄ := tokens_succ φ j (2 * i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at h₂
  by_contra hne
  simp only [he, hne, Bool.false_eq_true, ↓reduceIte] at h₃ h₄
  omega

-- A token that is on was on in the periods before.
private theorem on_anti (h : Tight n R φ) (hR : ∀ i < n, R.getD i [] = [2 * i, 2 * i + 1])
    {i j k : ℕ} (hi : i < n) (hnj : n ≤ j) (hjk : j ≤ k) (hk : k + 1 < R.length)
    (hon : φ (k, 2 * i) = true) : φ (j, 2 * i) = true := by
  have h₁ := tokens_pair h hR hi.le (by omega) hk
  have h₂ := tokens_pair h hR hi.le (show i ≤ j + 1 by omega) (by omega)
  have h₃ := tokens_succ φ k (2 * i)
  have h₄ := tokens_succ φ j (2 * i)
  have h₅ := tokens_anti h hjk hk (show 2 * i < 2 * n by omega)
  rw [hon] at h₃
  by_contra hne
  simp only [hne, ↓reduceIte] at h₃ h₄
  omega

end Sound

/-! ### Correctness for a set of tokens -/

-- Token `i` is on at position `2 * i` and off at position `2 * i + 1`. The first `n` rows leave one
-- token at each of these pairs of positions; then come the rows of `A` and of `B`, and a last row.
private def system (n : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range n).map (fun i => [2 * i, 2 * i + 1]) ++ (A ++ (B ++ [[0, 1]]))

private theorem sound {n : ℕ} {A B : List (List ℕ)} (hA : ∀ K ∈ A, ∀ p ∈ K, ∃ i, p = 2 * i)
    (hB : ∀ K ∈ B, ∀ p ∈ K, ∃ i, p = 2 * i + 1)
    (h : FixedStartTwoMachineTypesCostFeasible (schedule n (system n A B))) :
    ∃ s : ℕ → Bool, (∀ K ∈ A, ∃ i, 2 * i ∈ K ∧ s i = false) ∧
      ∀ K ∈ B, ∃ i, 2 * i + 1 ∈ K ∧ s i = true := by
  classical
  obtain ⟨ms, mf, φ, μ, hc, hS⟩ := (feasible_map (nodup_cells _ _) _ _ _ _).1 h
  have hlen : (system n A B).length = n + A.length + B.length + 1 := by
    simp [system]; ring
  have ht := tight hS (by omega) hc
  have hex (i : ℕ) (hi : i < n) : (system n A B).getD i [] = [2 * i, 2 * i + 1] := by
    rw [system, List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  have hgA (a : ℕ) (ha : a < A.length) : (system n A B).getD (n + a) [] = A[a] := by
    rw [system, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa)]
    simp [List.getD_eq_getElem?_getD, ha]
  have hgB (b : ℕ) (hb : b < B.length) : (system n A B).getD (n + A.length + b) [] = B[b] := by
    rw [system, List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, show n + A.length + b - n - A.length = b by omega, hb]
  -- the tokens that are on in some period of the rows of `B`
  refine ⟨fun i => decide (∃ j, n + A.length ≤ j ∧ j + 1 < (system n A B).length ∧
    φ (j, 2 * i) = true), fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hK
    obtain ⟨p, hp, hpn, hs⟩ := exists_empty ht (show n + a + 1 < _ by omega)
    rw [hgA a ha] at hp
    obtain ⟨i, rfl⟩ := hA _ hK p hp
    refine ⟨i, hp, decide_eq_false ?_⟩
    rintro ⟨j, h₁, h₂, h₃⟩
    have := on_anti ht hex (show i < n by omega) (show n ≤ n + a by omega) (by omega) h₂ h₃
    simp [this] at hs
  · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hK
    obtain ⟨p, hp, hpn, hs⟩ := exists_empty ht (show n + A.length + b + 1 < _ by omega)
    rw [hgB b hb] at hp
    obtain ⟨i, rfl⟩ := hB _ hK p hp
    exact ⟨i, hp, decide_eq_true ⟨n + A.length + b, by omega, by omega,
      on_of_off_empty ht hex (by omega) (by omega) (by omega) hs⟩⟩

private theorem base_cases (n j k : ℕ) : j = k ∨ (j + 1 = k ∧ base n k = base n j + (4 * n + 4)) ∨
    (k + 1 = j ∧ base n j = base n k + (4 * n + 4)) ∨
    (j + 2 ≤ k ∧ base n j + 2 * (4 * n + 4) ≤ base n k) ∨
    (k + 2 ≤ j ∧ base n k + 2 * (4 * n + 4) ≤ base n j) := by
  rcases lt_trichotomy j k with h | h | h
  · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ k from h) with rfl | h'
    · exact Or.inr (Or.inl ⟨rfl, base_succ n j⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', base_le n 2 h'⟩)))
  · exact Or.inl h
  · rcases Nat.eq_or_lt_of_le (show k + 1 ≤ j from h) with rfl | h'
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, base_succ n k⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', base_le n 2 h'⟩)))

-- The tasks on fast machines when token `i` is on if and only if `s i`. The empty position of the
-- pair is then `2 * i + (s i).toNat`.
private def onFast (n : ℕ) (s : ℕ → Bool) (a : ℕ × ℕ) : Bool :=
  decide (a.2 < 2 * n ∧ a.2 ≠ 2 * (a.2 / 2) + (s (a.2 / 2)).toNat)

-- Token `i` has the fast machine `i` and the slow machines `2 * i` and `2 * i + 1`. These two take
-- the tasks of the empty positions of token `i` in turn, with a filler in between. The last task of
-- period `j` goes to a slow machine of token `w j`.
private def machineOf (n : ℕ) (s : ℕ → Bool) (w : ℕ → ℕ) (a : ℕ × ℕ) : ℕ :=
  if a.2 < 2 * n then
    if a.2 = 2 * (a.2 / 2) + (s (a.2 / 2)).toNat then 2 * (a.2 / 2) + a.1 % 2 else a.2 / 2
  else if a.2 < 3 * n then 2 * (a.2 - 2 * n) + (a.1 + 1) % 2
  else 2 * w a.1 + a.1 % 2

private theorem times_fast {n j q : ℕ} {R : List (List ℕ)} {s : ℕ → Bool} {w : ℕ → ℕ}
    (h : onFast n s (j, q) = true) :
    q = 2 * (q / 2) + (!s (q / 2)).toNat ∧ machineOf n s w (j, q) = q / 2 ∧
      (cell n R (j, q)).1 = base n j + 2 * q ∧
        stop (cell n R (j, q)) true = base n (j + 1) + 2 * q := by
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true h
  dsimp only at h₁ h₂
  refine ⟨?_, by simp only [machineOf, h₁, ↓reduceIte, ite_eq_right h₂],
    by simp only [cell, task, h₁, ↓reduceIte], ?_⟩
  · cases hs : s (q / 2) <;> simp only [hs, Bool.toNat_false, Bool.toNat_true, Bool.not_false,
      Bool.not_true] at h₂ ⊢ <;> omega
  · simp only [cell, task, h₁, ↓reduceIte, stop, base_succ]
    omega

private theorem times_slow {n j q : ℕ} {R : List (List ℕ)} {s : ℕ → Bool} {w : ℕ → ℕ}
    (hw : 2 * w j + (s (w j)).toNat ∈ R.getD j []) (hq : q ≤ 3 * n)
    (h : onFast n s (j, q) = false) :
    (q = 2 * (q / 2) + (s (q / 2)).toNat ∧ machineOf n s w (j, q) = 2 * (q / 2) + j % 2 ∧
      (cell n R (j, q)).1 = base n j + 2 * q ∧
        stop (cell n R (j, q)) false ≤ base n (j + 1) + (4 * n + 2) ∧
          (w j = q / 2 → stop (cell n R (j, q)) false = base n (j + 1) + 4 * n)) ∨
    (2 * n ≤ q ∧ machineOf n s w (j, q) = 2 * (q - 2 * n) + (j + 1) % 2 ∧
      (cell n R (j, q)).1 = base n j + (4 * n + 2) ∧
        stop (cell n R (j, q)) false = base n (j + 1) + 4 * (q - 2 * n)) ∨
    (q = 3 * n ∧ machineOf n s w (j, q) = 2 * w j + j % 2 ∧
      (cell n R (j, q)).1 = base n (j + 1) + 4 * n ∧
        stop (cell n R (j, q)) false = base n (j + 1) + (4 * n + 2)) := by
  rcases lt_or_ge q (2 * n) with h₁ | h₁
  · have hs : q = 2 * (q / 2) + (s (q / 2)).toNat := by
      by_contra hs
      exact absurd (h.symm.trans (decide_eq_true ⟨h₁, hs⟩)) (by decide)
    refine Or.inl ⟨hs, by simp only [machineOf, h₁, ↓reduceIte, ite_eq_left hs],
      by simp only [cell, task, h₁, ↓reduceIte], ?_, fun hwq => ?_⟩ <;>
      simp only [cell, task, h₁, ↓reduceIte, stop, Bool.false_eq_true, base_succ]
    · split_ifs <;> omega
    · rw [hwq, ← hs] at hw
      rw [ite_eq_left hw]
      omega
  · rcases Nat.lt_or_eq_of_le hq with h₂ | h₂
    · refine Or.inr (Or.inl ⟨h₁, ?_, ?_, ?_⟩)
      · simp only [machineOf, h₁.not_gt, h₂, ↓reduceIte]
      · simp only [cell, task, h₁.not_gt, h₂, ↓reduceIte]
      · simp only [cell, task, h₁.not_gt, h₂, ↓reduceIte, stop, Bool.false_eq_true, base_succ]
        omega
    · refine Or.inr (Or.inr ⟨h₂, ?_, ?_, ?_⟩)
      · simp only [machineOf, h₁.not_gt, h₂.not_lt, ↓reduceIte]
      · simp only [cell, task, h₁.not_gt, h₂.not_lt, ↓reduceIte]
      · simp only [cell, task, h₁.not_gt, h₂.not_lt, ↓reduceIte, stop, Bool.false_eq_true]
        omega

private theorem complete {n : ℕ} {R : List (List ℕ)} (s : ℕ → Bool)
    (hR : ∀ K ∈ R, ∃ i < n, 2 * i + (s i).toNat ∈ K) :
    FixedStartTwoMachineTypesCostFeasible (schedule n R) := by
  have hw (j : ℕ) : ∃ i, j < R.length → i < n ∧ 2 * i + (s i).toNat ∈ R.getD j [] := by
    by_cases hj : j < R.length
    · obtain ⟨i, hi, hK⟩ := hR R[j] (List.getElem_mem hj)
      exact ⟨i, fun _ => ⟨hi, by simpa [List.getD_eq_getElem?_getD, hj] using hK⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose w hw using hw
  refine (feasible_map (nodup_cells _ _) _ _ _ _).2
    ⟨2 * n, n, onFast n s, machineOf n s w, le_rfl, ?_, ?_⟩
  · rintro ⟨j, q⟩ ha
    obtain ⟨hj, hq⟩ := mem_cells.1 ha
    dsimp only at hj hq
    have := (hw j hj).1
    simp only [onFast, machineOf, decide_eq_true_eq]
    split_ifs <;> omega
  · rintro ⟨j, q⟩ ha ⟨k, r⟩ hb hab hφ hμ
    obtain ⟨hj, hq⟩ := mem_cells.1 ha
    obtain ⟨hk, hr⟩ := mem_cells.1 hb
    dsimp only at hj hq hk hr
    have hs : q / 2 = r / 2 → (s (q / 2)).toNat = (s (r / 2)).toNat := fun h => by rw [h]
    have hjs := base_succ n j
    have hks := base_succ n k
    rw [← hφ]
    cases e : onFast n s (j, q)
    · have ka := times_slow (hw j hj).2 hq e
      have kb := times_slow (hw k hk).2 hr (hφ.symm.trans e)
      rw [hμ] at ka
      have hne : j = k → q ≠ r := fun h₁ h₂ => hab (by rw [h₁, h₂])
      rcases base_cases n j k with rfl | h | h | h | h
      · rcases ka with ka | ka | ka <;> rcases kb with kb | kb | kb <;> omega
      all_goals clear hne hs
      all_goals rcases ka with ka | ka | ka <;> rcases kb with kb | kb | kb <;> omega
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := times_fast (R := R) (w := w) e
      obtain ⟨b₁, b₂, b₃, b₄⟩ := times_fast (R := R) (w := w) (hφ.symm.trans e)
      have hqr : q / 2 = r / 2 := by omega
      rw [hqr, ← b₁] at a₁
      subst a₁
      rw [a₃, a₄, b₃, b₄]
      rcases lt_trichotomy j k with h | rfl | h
      · have := base_le n 1 (show j + 1 ≤ k from h)
        omega
      · exact absurd rfl hab
      · have := base_le n 1 (show k + 1 ≤ j from h)
        omega

/-! ### From BINARY CONSTRAINT SATISFACTION to rows -/

-- The pairs of a variable and a value of its domain. Token `t` stands for the pair at index `t`: it
-- is on if the variable has this value. One more token makes sure that there is a token.
private def entries (D : List (List ℕ)) : List (ℕ × ℕ) :=
  D.zipIdx.flatMap fun d => d.1.map fun v => (d.2, v)

private theorem mem_entries {D : List (List ℕ)} {i v : ℕ} :
    (i, v) ∈ entries D ↔ v ∈ D.getD i [] := by
  simp only [entries, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨d, j, hd, u, hu, rfl, rfl⟩
    simpa [hd] using hu
  · intro h
    cases hd : D[i]? with
    | none => simp [hd] at h
    | some d => exact ⟨d, i, hd, v, by simpa [hd] using h, rfl, rfl⟩

-- Two variables and the list of their allowed pairs of values.
private abbrev Constraint := ℕ × ℕ × List (ℕ × ℕ)

-- The row that keeps the tokens of `x` and `y`, pairs with their indices, from both being on, if
-- constraint `c` does not allow the two values together.
private def clash (c : Constraint) (x y : (ℕ × ℕ) × ℕ) : List (List ℕ) :=
  if (x.1.1 = c.1 ∧ y.1.1 = c.2.1) ∧ (x.1.2, y.1.2) ∉ c.2.2 then [[2 * x.2, 2 * y.2]] else []

-- The rows of all constraints, with an empty row for a constraint on a missing variable.
private def conflicts (D : List (List ℕ)) (C : List Constraint) : List (List ℕ) :=
  C.flatMap fun c =>
    if c.1 < D.length ∧ c.2.1 < D.length then
      (entries D).zipIdx.flatMap fun x => (entries D).zipIdx.flatMap fun y => clash c x y
    else [[]]

-- The row that asks for a token of variable `i` that is on.
private def cover (D : List (List ℕ)) (i : ℕ) : List ℕ :=
  (entries D).zipIdx.flatMap fun x => if x.1.1 = i then [2 * x.2 + 1] else []

private def toSchedule (i : BinaryCsp.BinaryCspInstance) : FixedStartTwoMachineTypesCostInstance :=
  schedule ((entries i.1).length + 1) (system ((entries i.1).length + 1) (conflicts i.1 i.2)
    ((List.range i.1.length).map (cover i.1)))

private theorem mem_conflicts {D : List (List ℕ)} {C : List Constraint} {K : List ℕ} :
    K ∈ conflicts D C ↔ ∃ c ∈ C, (¬ (c.1 < D.length ∧ c.2.1 < D.length) ∧ K = []) ∨
      (c.1 < D.length ∧ c.2.1 < D.length) ∧ ∃ t u v w, (entries D)[t]? = some (c.1, v) ∧
        (entries D)[u]? = some (c.2.1, w) ∧ (v, w) ∉ c.2.2 ∧ K = [2 * t, 2 * u] := by
  simp only [conflicts, clash, List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  split_ifs with h
  · simp only [h, and_self, not_true_eq_false, false_and, true_and, false_or, List.mem_flatMap,
      Prod.exists, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨i, v, t, ht, j, w, u, hu, hK⟩
      split_ifs at hK with hc
      · obtain ⟨⟨rfl, rfl⟩, hP⟩ := hc
        exact ⟨t, u, v, w, ht, hu, hP, by simpa using hK⟩
      · simp at hK
    · rintro ⟨t, u, v, w, ht, hu, hP, rfl⟩
      exact ⟨c.1, v, t, ht, c.2.1, w, u, hu, by simp [hP]⟩
  · simp [h]

private theorem mem_cover {D : List (List ℕ)} {i p : ℕ} :
    p ∈ cover D i ↔ ∃ t v, (entries D)[t]? = some (i, v) ∧ p = 2 * t + 1 := by
  simp only [cover, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨j, v, t, ht, hp⟩
    split_ifs at hp with hj
    · subst hj
      exact ⟨t, v, ht, by simpa using hp⟩
    · simp at hp
  · rintro ⟨t, v, ht, rfl⟩
    exact ⟨i, v, t, ht, by simp⟩

private theorem csp_of_feasible {D : List (List ℕ)} {C : List Constraint}
    (h : FixedStartTwoMachineTypesCostFeasible (toSchedule (D, C))) :
    BinaryCsp.WellFormed (D, C) ∧ BinaryCsp.BinaryCspFeasible (D, C) := by
  obtain ⟨s, hA, hB⟩ := sound (fun K hK p hp => by
    obtain ⟨c, -, ⟨-, rfl⟩ | ⟨-, t, u, v, w, -, -, -, rfl⟩⟩ := mem_conflicts.1 hK
    · simp at hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨t, rfl⟩, ⟨u, rfl⟩]) (fun K hK p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hK
    obtain ⟨t, v, -, rfl⟩ := mem_cover.1 hp
    exact ⟨t, rfl⟩) h
  have hv (i : ℕ) : ∃ v t, i < D.length → (entries D)[t]? = some (i, v) ∧ s t = true := by
    by_cases hi : i < D.length
    · obtain ⟨t, ht, hs⟩ := hB _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
      obtain ⟨t', v, he, h₂⟩ := mem_cover.1 ht
      obtain rfl : t = t' := by omega
      exact ⟨v, t, fun _ => ⟨he, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose v t hv using hv
  have hwf : BinaryCsp.WellFormed (D, C) := by
    intro c hc
    by_contra hne
    obtain ⟨i, hi, -⟩ := hA [] (mem_conflicts.2 ⟨c, hc, Or.inl ⟨hne, rfl⟩⟩)
    simp at hi
  have hget (i : ℕ) (hi : i < D.length) : ((List.range D.length).map v).getD i 0 = v i := by
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨hwf, (List.range D.length).map v, by simp, fun i hi => ?_, fun c hc => ?_⟩
  · rw [hget i hi]
    exact mem_entries.1 (List.mem_of_getElem? (hv i hi).1)
  · obtain ⟨h₁, h₂⟩ := hwf c hc
    dsimp only at h₁ h₂ ⊢
    rw [hget _ h₁, hget _ h₂]
    by_contra hP
    obtain ⟨i, hi, hs⟩ := hA _ (mem_conflicts.2 ⟨c, hc, Or.inr ⟨⟨h₁, h₂⟩, t c.1, t c.2.1, v c.1,
      v c.2.1, (hv _ h₁).1, (hv _ h₂).1, hP, rfl⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · rw [show i = t c.1 by omega, (hv _ h₁).2] at hs
      exact absurd hs (by decide)
    · rw [show i = t c.2.1 by omega, (hv _ h₂).2] at hs
      exact absurd hs (by decide)

private theorem feasible_of_csp {D : List (List ℕ)} {C : List Constraint}
    (hwf : BinaryCsp.WellFormed (D, C)) (h : BinaryCsp.BinaryCspFeasible (D, C)) :
    FixedStartTwoMachineTypesCostFeasible (toSchedule (D, C)) := by
  obtain ⟨a, -, hD, hC⟩ := h
  dsimp only at hD hC
  let s : ℕ → Bool := fun t => (entries D)[t]?.any fun e => decide (a.getD e.1 0 = e.2)
  have hlt {t : ℕ} {e : ℕ × ℕ} (h : (entries D)[t]? = some e) : t < (entries D).length + 1 :=
    Nat.lt_succ_of_lt (List.getElem?_eq_some_iff.1 h).1
  have hs {t : ℕ} {e : ℕ × ℕ} (h : (entries D)[t]? = some e) :
      s t = decide (a.getD e.1 0 = e.2) := by simp only [s, h, Option.any_some]
  refine complete s fun K hK => ?_
  simp only [system, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hK
  rcases hK with ⟨i, hi, rfl⟩ | hK | ⟨i, hi, rfl⟩ | rfl
  · refine ⟨i, hi, ?_⟩
    cases s i <;> simp
  · obtain ⟨c, hc, ⟨hne, -⟩ | ⟨-, t, u, v, w, ht, hu, hP, rfl⟩⟩ := mem_conflicts.1 hK
    · exact absurd (hwf c hc) hne
    · have hac := hC c hc
      by_cases hv : a.getD c.1 0 = v
      · have hw : a.getD c.2.1 0 ≠ w := fun hw => hP (by rwa [hv, hw] at hac)
        exact ⟨u, hlt hu, by rw [hs hu, decide_eq_false hw]; simp⟩
      · exact ⟨t, hlt ht, by rw [hs ht, decide_eq_false hv]; simp⟩
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (mem_entries.2 (hD i hi))
    exact ⟨t, hlt ht, mem_cover.2 ⟨t, _, ht, by simp [hs ht]⟩⟩
  · refine ⟨0, Nat.succ_pos _, ?_⟩
    cases s 0 <;> simp

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.BinaryNatArith

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

private theorem polyFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  PolyRaw.comp h PolyRaw.fst

private theorem polySnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  PolyRaw.comp h PolyRaw.snd

-- A map of the first component of a pair.
private theorem polyLeft {f : α → β} (h : PolyRaw f) : PolyRaw fun p : α × γ => f p.1 :=
  PolyRaw.comp PolyRaw.fst h

private theorem polyLength {l : α → List β} (h : PolyRaw l) : PolyRaw fun a => (l a).length :=
  PolyRaw.comp h PolyRaw.length

private theorem polyRange {l : α → List β} (h : PolyRaw l) :
    PolyRaw fun a => List.range (l a).length :=
  PolyRaw.comp (g := fun l : List β => List.range l.length) h PolyRaw.rangeLength

private theorem polyAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a + g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) natAdd_raw

private theorem polyMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a * g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) natMul_raw

private theorem polySub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a - g a :=
  PolyRaw.comp (PolyRaw.pair hf hg) natSub_raw

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) :=
  PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq

private theorem polyAny {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (l a).any (p a) := by
  have h := PolyRaw.listFlatMap (h := l) (f := fun a d => if p a d then [true] else []) hl
    (PolyRaw.ite hp (PolyRaw.const [true]) (PolyRaw.const []))
  refine (polyLt (PolyRaw.const 0) (polyLength h)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih => cases hd : p a d <;> simp_all [List.flatMap_cons]

private theorem polyTask {n j q : α → ℕ} {K : α → List ℕ} (hn : PolyRaw n) (hj : PolyRaw j)
    (hK : PolyRaw K) (hq : PolyRaw q) : PolyRaw fun a => task (n a) (j a) (K a) (q a) := by
  have mul (c : ℕ) {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => c * f a :=
    polyMul (PolyRaw.const c) hf
  have add (c : ℕ) {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => f a + c :=
    polyAdd hf (PolyRaw.const c)
  have hP := add 4 (mul 4 hn)
  have hb := polyMul hj hP
  have hmem : PolyRaw fun a => (K a).any fun k => decide (k = q a) :=
    polyAny hK (polyEq PolyRaw.snd (polyLeft hq))
  have hi := polySub hq (mul 2 hn)
  have h₁ := PolyRaw.pair (polyAdd hb (mul 2 hq)) (PolyRaw.pair
    (polySub (PolyRaw.ite hmem (add 4 (mul 8 hn)) (add 6 (mul 8 hn))) (mul 2 hq)) hP)
  have h₂ := PolyRaw.pair (polyAdd hb (add 2 (mul 4 hn)))
    (PolyRaw.pair (add 2 (mul 4 hi)) (add 1 (mul 4 hi)))
  have h₃ := PolyRaw.pair (polyAdd (polyMul (add 1 hj) hP) (mul 4 hn))
    (PolyRaw.const (α := α) (2, 1))
  refine (PolyRaw.ite (polyLt hq (mul 2 hn)) h₁
    (PolyRaw.ite (polyLt hq (mul 3 hn)) h₂ h₃)).congr fun a => ?_
  simp only [task, base, decide_eq_true_eq, List.any_eq_true, exists_eq_right]

private theorem polyEntries {D : α → List (List ℕ)} (hD : PolyRaw D) :
    PolyRaw fun a => entries (D a) :=
  PolyRaw.listFlatMapIdx (h := D) (f := fun _ d => d.1.map fun v => (d.2, v)) hD
    (PolyRaw.listMap (h := fun p : α × (List ℕ × ℕ) => p.2.1) (f := fun p v => (p.2.2, v))
      (polyFst PolyRaw.snd) (PolyRaw.pair (polySnd (polySnd PolyRaw.fst)) PolyRaw.snd))

private theorem polyClash {c : α → Constraint} {x y : α → (ℕ × ℕ) × ℕ} (hc : PolyRaw c)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw fun a => clash (c a) (x a) (y a) := by
  have hP : PolyRaw fun a => (c a).2.2.any fun z =>
      decide (z.1 = (x a).1.2) && decide (z.2 = (y a).1.2) :=
    polyAny (p := fun a z => decide (z.1 = (x a).1.2) && decide (z.2 = (y a).1.2))
      (polySnd (polySnd hc)) (PolyRaw.boolOp (· && ·)
        (polyEq (polyFst PolyRaw.snd) (polySnd (polyFst (polyLeft hx))))
        (polyEq (polySnd PolyRaw.snd) (polySnd (polyFst (polyLeft hy)))))
  refine (PolyRaw.ite (PolyRaw.boolOp (fun u v => u && !v)
    (PolyRaw.boolOp (· && ·) (polyEq (polyFst (polyFst hx)) (polyFst hc))
      (polyEq (polyFst (polyFst hy)) (polyFst (polySnd hc)))) hP)
    (PolyRaw.singleton (PolyRaw.cons (polyMul (PolyRaw.const 2) (polySnd hx))
      (PolyRaw.singleton (polyMul (PolyRaw.const 2) (polySnd hy))))) PolyRaw.nil).congr
    fun a => ?_
  have h : ((c a).2.2.any fun z => decide (z.1 = (x a).1.2) && decide (z.2 = (y a).1.2)) =
      decide (((x a).1.2, (y a).1.2) ∈ (c a).2.2) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨z, hz, h₁, h₂⟩ => by rw [← h₁, ← h₂]; exact hz, fun h => ⟨_, h, rfl, rfl⟩⟩
  simp only [clash, h, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]

private theorem polyConflicts {D : α → List (List ℕ)} {C : α → List Constraint}
    (hD : PolyRaw D) (hC : PolyRaw C) : PolyRaw fun a => conflicts (D a) (C a) := by
  have hN : PolyRaw fun p : α × Constraint => (D p.1).length := polyLength (polyLeft hD)
  have h₁ : PolyRaw fun p : (α × Constraint) × ((ℕ × ℕ) × ℕ) =>
      (entries (D p.1.1)).zipIdx.flatMap fun y => clash p.1.2 p.2 y :=
    PolyRaw.listFlatMapIdx (h := fun p : (α × Constraint) × ((ℕ × ℕ) × ℕ) => entries (D p.1.1))
      (f := fun p y => clash p.1.2 p.2 y) (polyEntries (polyLeft (polyLeft hD)))
      (polyClash (polySnd (polyFst PolyRaw.fst)) (polySnd PolyRaw.fst) PolyRaw.snd)
  have h₂ : PolyRaw fun p : α × Constraint =>
      (entries (D p.1)).zipIdx.flatMap fun x => (entries (D p.1)).zipIdx.flatMap fun y =>
        clash p.2 x y :=
    PolyRaw.listFlatMapIdx (h := fun p : α × Constraint => entries (D p.1))
      (f := fun p x => (entries (D p.1)).zipIdx.flatMap fun y => clash p.2 x y)
      (polyEntries (polyLeft hD)) h₁
  have h₃ := PolyRaw.ite (PolyRaw.boolOp (· && ·) (polyLt (polyFst PolyRaw.snd) hN)
    (polyLt (polyFst (polySnd PolyRaw.snd)) hN)) h₂ (PolyRaw.const [[]])
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h₃
  exact PolyRaw.listFlatMap (h := C) (f := fun a c =>
    if c.1 < (D a).length ∧ c.2.1 < (D a).length then
      (entries (D a)).zipIdx.flatMap fun x => (entries (D a)).zipIdx.flatMap fun y => clash c x y
    else [[]]) hC h₃

private theorem polyCover {D : α → List (List ℕ)} {i : α → ℕ} (hD : PolyRaw D) (hi : PolyRaw i) :
    PolyRaw fun a => cover (D a) (i a) := by
  have h := PolyRaw.ite (polyEq (polyFst (polyFst PolyRaw.snd)) (polyLeft hi))
    (PolyRaw.singleton (polyAdd (polyMul (PolyRaw.const 2) (polySnd PolyRaw.snd))
      (PolyRaw.const 1))) (PolyRaw.nil (α := α × ((ℕ × ℕ) × ℕ)))
  simp only [decide_eq_true_eq] at h
  exact PolyRaw.listFlatMapIdx (h := fun a => entries (D a))
    (f := fun a x => if x.1.1 = i a then [2 * x.2 + 1] else []) (polyEntries hD) h

private theorem polySystem {n : α → ℕ} {A B : α → List (List ℕ)} {l : α → List β}
    (hl : PolyRaw l) (hn : ∀ a, (l a).length = n a) (hA : PolyRaw A) (hB : PolyRaw B) :
    PolyRaw fun a => system (n a) (A a) (B a) := by
  have h : PolyRaw fun a => (List.range (l a).length).map fun i => [2 * i, 2 * i + 1] :=
    PolyRaw.listMap (h := fun a => List.range (l a).length) (f := fun _ i => [2 * i, 2 * i + 1])
      (polyRange hl) (PolyRaw.cons (polyMul (PolyRaw.const 2) PolyRaw.snd)
        (PolyRaw.singleton (polyAdd (polyMul (PolyRaw.const 2) PolyRaw.snd) (PolyRaw.const 1))))
  simp only [hn] at h
  exact PolyRaw.append h (PolyRaw.append hA (PolyRaw.append hB (PolyRaw.const [[0, 1]])))

private theorem cells_map (n : ℕ) (R : List (List ℕ)) : (cells n R.length).map (cell n R) =
    R.zipIdx.flatMap fun x => (List.range (3 * n + 1)).map (task n x.2 x.1) := by
  have h : R.zipIdx = (List.range R.length).map fun j => (R.getD j [], j) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    have hj : j < R.length := by simpa using h₁
    simp [List.getD_eq_getElem?_getD, hj]
  rw [h, List.flatMap_map, cells]
  change (List.flatMap _ _).map _ = _
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

private theorem polySchedule {n : α → ℕ} {R : α → List (List ℕ)} {l : α → List β}
    (hl : PolyRaw l) (hn : ∀ a, (l a).length = 3 * n a + 1) (hn' : PolyRaw n) (hR : PolyRaw R) :
    PolyRaw fun a => schedule (n a) (R a) := by
  have h₁ : PolyRaw fun a => (R a).zipIdx.flatMap fun x =>
      (List.range (l a).length).map (task (n a) x.2 x.1) :=
    PolyRaw.listFlatMapIdx (h := R) (f := fun a x =>
      (List.range (l a).length).map (task (n a) x.2 x.1)) hR
      (PolyRaw.listMap (h := fun p : α × (List ℕ × ℕ) => List.range (l p.1).length)
        (f := fun p q => task (n p.1) p.2.2 p.2.1 q) (polyRange (polyLeft hl))
        (polyTask (polyLeft (polyLeft hn')) (polySnd (polySnd PolyRaw.fst))
          (polyFst (polySnd PolyRaw.fst)) PolyRaw.snd))
  have h₂ (c : ℕ) : PolyRaw fun a => 3 * n a + c :=
    polyAdd (polyMul (PolyRaw.const 3) hn') (PolyRaw.const c)
  simp only [hn] at h₁
  refine (PolyRaw.pair h₁ (PolyRaw.pair (h₂ 1) (PolyRaw.pair (h₂ 2) (polyAdd
    (polyMul (polyMul (PolyRaw.const 2) hn') (h₂ 1)) (polyMul hn' (h₂ 2)))))).congr fun a => ?_
  rw [schedule, cells_map]

private theorem polyToSchedule : PolyRaw toSchedule := by
  have hE : PolyRaw fun i : BinaryCsp.BinaryCspInstance => entries i.1 := polyEntries PolyRaw.fst
  -- a list as long as the number of tokens
  have hl : PolyRaw fun i : BinaryCsp.BinaryCspInstance => (0, 0) :: entries i.1 :=
    PolyRaw.cons (PolyRaw.const (0, 0)) hE
  exact polySchedule (PolyRaw.cons (PolyRaw.const (0, 0))
      (PolyRaw.append hl (PolyRaw.append hl hl)))
    (fun i => by simp only [List.length_cons, List.length_append]; ring)
    (polyAdd (polyLength hE) (PolyRaw.const 1))
    (polySystem hl (fun i => List.length_cons) (polyConflicts PolyRaw.fst PolyRaw.snd)
      (PolyRaw.listMap (h := fun i : BinaryCsp.BinaryCspInstance => List.range i.1.length)
        (f := fun i => cover i.1) (polyRange PolyRaw.fst)
        (polyCover (polyFst PolyRaw.fst) PolyRaw.snd)))

/-! ### The reduction -/

-- Bit strings that encode no instance go to an instance that is not well formed.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := BinaryCsp.BinaryCspInstance) x).elim ([], 0, 0, 0) toSchedule)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list (polyCanonical_list
      polyCanonical_nat)) (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))))
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list
      FrameLoop.polyDecodable_nat)) (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
              FrameLoop.polyDecodable_nat))))))
    polyToSchedule ([], 0, 0, 0)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem wellFormed_toSchedule (i : BinaryCsp.BinaryCspInstance) :
    WellFormed (toSchedule i) := by
  refine ⟨fun t ht => ?_, by simp only [toSchedule, schedule]; omega,
    by simp only [toSchedule, schedule]; omega⟩
  obtain ⟨⟨j, q⟩, -, rfl⟩ := List.mem_map.1 ht
  simp only [cell, task]
  split_ifs <;> dsimp only <;> omega

private theorem reduce_correct (x : List Bool) :
    BinaryCsp.binaryCspDec x = fixedStartTwoMachineTypesCostDec (reduce x) := by
  simp only [BinaryCsp.binaryCspDec, fixedStartTwoMachineTypesCostDec, reduce,
    bitDecode_bitEncode]
  cases bitDecode (α := BinaryCsp.BinaryCspInstance) x with
  | none => simp [WellFormed]
  | some i => exact decide_eq_decide.2 ⟨fun h => ⟨wellFormed_toSchedule i, feasible_of_csp h.1 h.2⟩,
      fun h => csp_of_feasible h.2⟩

end Poly

/-- **SAT reduces to SCHEDULING TO MINIMIZE MACHINE COST (two machine types, fixed start times).**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Nakajima, Hakimi and Lenstra (1982), Theorem 2. -/
public theorem satDec_polyManyOneRed_fixedStartTwoMachineTypesCost :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fixedStartTwoMachineTypesCostDec :=
  BinaryCsp.satDec_polyManyOneRed_binaryCsp.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.FixedStartTwoMachineTypesCost
