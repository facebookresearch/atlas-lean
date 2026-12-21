/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.Peripheral.SampleReadyProtocol
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A polling deadline for an overwrite-newest register

We keep publications, the sole driver's atomic read completions and its Ready checks in
interleaving order. A check is a non-destructive observation between register operations.
The proof allows a read already in flight at publication time to consume the sample before
its scheduled check. Publication order, not uniqueness of values or ghost IDs, identifies
samples.
-/

@[expose] public section

namespace Cslib.Semantics.Peripheral

open OverwriteSampleRegister SampleReadyProtocol

/-- A timed trace from the empty register. `slot i` is the state just before event `i`.
`none` is a Ready check of this slot; `some` is a register operation, with all reads by the
same driver. Time is nondecreasing, so the event index breaks ties. A finite execution can
continue with checks of an empty slot. -/
structure PollingTrace (α : Type*) where
  /-- Check, publication or completed read. -/
  event : ℕ → Option (Label α)
  /-- Register state before each event. -/
  slot : ℕ → Slot α
  /-- Event times in seconds. -/
  time : ℕ → ℝ
  /-- Events are ordered by time. -/
  ordered : Monotone time
  /-- No sample is initially available. -/
  initial : slot 0 = none
  /-- Checks preserve the slot; publications and reads obey the register specification. -/
  step : ∀ i, match event i with
    | none => slot (i + 1) = slot i
    | some l => RegisterStep (slot i) l (slot (i + 1))

namespace PollingTrace

variable {α : Type*} (x : PollingTrace α)

/-- Publications strictly before event `i`, in order, including their ghost IDs. -/
def publishedBefore (i : ℕ) : List (ℕ × α) :=
  (List.range i).filterMap fun k => match x.event k with
    | some (.publish n v) => some (n, v)
    | _ => none

/-- Successful read results strictly before event `i`, in order. -/
def readsBefore (i : ℕ) : List (ℕ × α) :=
  (List.range i).filterMap fun k => match x.event k with
    | some (.read r) => r
    | _ => none

/-- After each publication a Ready check takes at most `poll` cycles and, if positive,
leads to a completed read within `load` more cycles, apart from a shared allowance of
`irq + bus` cycles. Of that allowance `d` cycles are allocated before the check and the
remainder after it. Neither the outcome of the check nor the read result is prescribed. -/
def PollingBudget (freq : ℝ) (poll load irq bus : ℕ) : Prop :=
  ∀ i n v, x.event i = some (.publish n v) →
    ∃ p > i, x.event p = none ∧ ∃ d : ℝ, 0 ≤ d ∧ d ≤ irq + (bus : ℝ) ∧
      (x.time p - x.time i) * freq ≤ poll + d ∧
      (ready (x.slot p) = true → ∃ j > p, (∃ r, x.event j = some (.read r)) ∧
        (x.time j - x.time p) * freq ≤ load + (irq : ℝ) + bus - d)

private theorem checks_preserve {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → x.event k = none) :
    x.slot b = x.slot a ∧ x.readsBefore b = x.readsBefore a := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ b hab ih =>
    obtain ⟨hs, hr⟩ := ih fun k hk hkb => h k hk (by omega)
    have he := h b hab (by omega)
    have hstep := x.step b
    rw [he] at hstep
    exact ⟨Eq.trans hstep hs, by simpa [readsBefore, List.range_succ, he] using hr⟩

variable {freq gap : ℝ} {poll load irq bus : ℕ}

/-- The first register operation after each publication is a read of that sample. -/
private theorem first_read_before (hf : 0 < freq)
    (hsep : ∀ i j n v m w, i < j → x.event i = some (.publish n v) →
      x.event j = some (.publish m w) → gap ≤ x.time j - x.time i)
    (hb : x.PollingBudget freq poll load irq bus)
    (hlt : ((poll : ℝ) + load + irq + bus) / freq < gap)
    (i n : ℕ) (v : α) (hi : x.event i = some (.publish n v)) :
    ∃ j > i, x.time j - x.time i < gap ∧ x.event j = some (.read (some (n, v))) ∧
      ∀ k, i < k → k < j → x.event k = none := by
  classical
  have hstep := x.step i
  rw [hi] at hstep
  have hs := (registerLTS_tr_publish_iff _ _ _ _).mp hstep
  obtain ⟨p, hip, _, d, _, hd, hpoll, hload⟩ := hb i n v hi
  have hbound := (div_lt_iff₀ hf).mp hlt
  have htime : x.time p - x.time i < gap := by
    apply lt_of_mul_lt_mul_right _ hf.le
    have : 0 ≤ (load : ℝ) := by positivity
    linarith
  -- Either an operation already occurred by the check, or the check sees the publication.
  have hex : ∃ j, i < j ∧ x.time j - x.time i < gap ∧ x.event j ≠ none := by
    by_cases h : ∀ k, i < k → k < p → x.event k = none
    · have hs' := (x.checks_preserve hip h).1.trans hs
      obtain ⟨j, hpj, ⟨r, hr⟩, hj⟩ := hload (by rw [hs']; rfl)
      refine ⟨j, hip.trans hpj, ?_, by simp [hr]⟩
      apply lt_of_mul_lt_mul_right _ hf.le
      linarith
    · push Not at h
      obtain ⟨k, hik, hkp, hk⟩ := h
      exact ⟨k, hik, lt_of_le_of_lt (sub_le_sub (x.ordered hkp.le) le_rfl) htime, hk⟩
  obtain ⟨hij, hj, hne⟩ := Nat.find_spec hex
  have hcheck : ∀ k, i < k → k < Nat.find hex → x.event k = none := by
    intro k hik hkj
    by_contra h
    exact Nat.find_min hex hkj ⟨hik, lt_of_le_of_lt (sub_le_sub (x.ordered hkj.le) le_rfl) hj, h⟩
  refine ⟨_, hij, hj, ?_, hcheck⟩
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hne
  cases l with
  | publish m w => exact (hj.not_ge (hsep _ _ _ _ _ _ hij hi hl)).elim
  | read r =>
    have hr := x.step (Nat.find hex)
    rw [hl] at hr
    have heq := ((registerLTS_tr_read_iff _ _ _).mp hr).1
    rw [hl, heq, (x.checks_preserve hij hcheck).1, hs]

private theorem balance (hempty : ∀ i n v, x.event i = some (.publish n v) → x.slot i = none)
    (k : ℕ) : x.readsBefore k ++ (x.slot k).toList = x.publishedBefore k := by
  induction k with
  | zero => simp [readsBefore, publishedBefore, x.initial]
  | succ k ih =>
    have hs := x.step k
    cases he : x.event k with
    | none =>
      rw [he] at hs
      change x.slot (k + 1) = x.slot k at hs
      simpa [readsBefore, publishedBefore, List.range_succ, he, hs] using ih
    | some l =>
      rw [he] at hs
      cases l with
      | publish n v =>
        have hnext := (registerLTS_tr_publish_iff _ _ _ _).mp hs
        simp only [hempty k n v he, Option.toList_none, List.append_nil] at ih
        simpa [readsBefore, publishedBefore, List.range_succ, he, hnext] using ih
      | read r =>
        obtain ⟨hr, hnext⟩ := (registerLTS_tr_read_iff _ _ _).mp hs
        cases hcurr : x.slot k <;>
          simpa [readsBefore, publishedBefore, List.range_succ, he, hnext, hr, hcurr] using ih

/-- **A polling deadline ensures every sample is read before the next.** Suppose publications
are separated by at least `gap` seconds and the sole reader meets `PollingBudget` at positive
frequency `freq`. If the total cycle budget divided by `freq` is strictly less than `gap`
(so `gap` is positive), then every publication finds an empty slot. The driver reads its exact
ID and value in less than `gap` seconds, with the successful results before that read equal to
the publications before this one. Thus the `k`-th successful read corresponds to the `k`-th
publication and its acquisition time, even if values or IDs repeat. At every cut the successful
results followed by the pending slot, if any, are exactly the publications so far.

Source: ATLAS, *A polling deadline ensures every sample is read before the next*
(`af_bc169ff72e04660d2176c112`). The article cites H. Kopetz, *Real-Time Systems: Design
Principles for Distributed Embedded Applications*, 2nd ed., 2011, Ch. 4 (not read; unverified)
and N. A. Lynch, *Distributed Algorithms*, 1996, Ch. 8 (not read; unverified). -/
theorem polling_deadline (hf : 0 < freq)
    (hsep : ∀ i j n v m w, i < j → x.event i = some (.publish n v) →
      x.event j = some (.publish m w) → gap ≤ x.time j - x.time i)
    (hb : x.PollingBudget freq poll load irq bus)
    (hlt : ((poll : ℝ) + load + irq + bus) / freq < gap) :
    (∀ i n v, x.event i = some (.publish n v) → x.slot i = none ∧
      ∃ j > i, x.time j - x.time i < gap ∧ x.event j = some (.read (some (n, v))) ∧
        x.readsBefore j = x.publishedBefore i) ∧
    ∀ k, x.readsBefore k ++ (x.slot k).toList = x.publishedBefore k := by
  have service := x.first_read_before hf hsep hb hlt
  -- While the slot is full, its next register operation is still the promised read.
  have pending (k : ℕ) : x.slot k ≠ none →
      ∃ j ≥ k, (∃ r, x.event j = some (.read r)) ∧ ∀ q, k ≤ q → q < j → x.event q = none := by
    induction k with
    | zero => exact fun h => (h x.initial).elim
    | succ k ih =>
      intro h
      have hs := x.step k
      cases he : x.event k with
      | none =>
        rw [he] at hs
        obtain ⟨j, hj, ⟨r, hr⟩, hc⟩ := ih (fun h' => h (Eq.trans hs h'))
        have hne : k ≠ j := by rintro rfl; rw [he] at hr; contradiction
        exact ⟨j, by omega, ⟨r, hr⟩, fun q hq => hc q (by omega)⟩
      | some l =>
        cases l with
        | publish n v =>
          obtain ⟨j, hj, _, hr, hc⟩ := service k n v he
          exact ⟨j, hj, ⟨_, hr⟩, hc⟩
        | read r =>
          rw [he] at hs
          exact (h ((registerLTS_tr_read_iff _ _ _).mp hs).2).elim
  have hempty (i n : ℕ) (v : α) (hi : x.event i = some (.publish n v)) : x.slot i = none := by
    by_contra h
    obtain ⟨j, hj, ⟨r, hr⟩, hc⟩ := pending i h
    rcases hj.eq_or_lt with rfl | hij
    · simp [hi] at hr
    · simpa [hi] using hc i le_rfl hij
  refine ⟨?_, x.balance hempty⟩
  intro i n v hi
  obtain ⟨j, hij, ht, hr, hc⟩ := service i n v hi
  refine ⟨hempty i n v hi, j, hij, ht, hr, ?_⟩
  rw [(x.checks_preserve hij hc).2]
  simpa [readsBefore, List.range_succ, hi, hempty i n v hi] using x.balance hempty i

end PollingTrace

end Cslib.Semantics.Peripheral
