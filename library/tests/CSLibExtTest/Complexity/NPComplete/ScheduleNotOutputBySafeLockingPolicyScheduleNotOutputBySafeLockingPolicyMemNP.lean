/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicyScheduleNotOutputBySafeLockingPolicyMemNP

/-!
# Tests for the membership in NP of SCHEDULE NOT OUTPUT BY ANY SAFE LOCKING POLICY

The tests prove acceptance or rejection by the theorem's NP verifier on three concrete schedules
(an unsafe schedule, a well-formed safe schedule, and a schedule with two equal transactions),
combining the public theorem with independently established instance verdicts.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace ScheduleNotOutputBySafeLockingPolicyScheduleNotOutputBySafeLockingPolicyMemNP

open MetaMathlibExt.Complexity.NPComplete.ScheduleNotOutputBySafeLockingPolicy
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule MultiversionSerializabilityInstance standard finalValue serial)
open MetaMathlibExt.Complexity.NPComplete.UnsafeLockingPolicy (IsSerializable)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

/-- `r₀(x) w₁(x) w₀(x)`: the write of transaction `1` lies between the read and the write of
transaction `0`, so each transaction has a step before a conflicting step of the other. -/
private abbrev sandwich : Schedule := [(0, 0, false), (1, 0, true), (0, 0, true)]

private theorem eq_or_eq_of_perm {π : List ℕ} (h : π.Perm [0, 1]) : π = [0, 1] ∨ π = [1, 0] := by
  have hl := h.length_eq
  match π, hl, h with
  | [a, b], _, h =>
    have ha : a = 0 ∨ a = 1 := by simpa using h.subset (a := a) (by simp)
    have hb : b = 0 ∨ b = 1 := by simpa using h.subset (a := b) (by simp)
    have hab : a ≠ b := by simpa using h.nodup_iff.mpr (by decide)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- Neither serial order leaves the final value of `x` that `sandwich` leaves. -/
private theorem not_isSerializable_sandwich : ¬ IsSerializable 2 sandwich := by
  rintro ⟨π, hπ, h⟩
  have h₀ := h 0
  have e : finalValue sandwich (standard sandwich) 0 = .app 0 1 [.init 0] := rfl
  rcases eq_or_eq_of_perm hπ with rfl | rfl
  · have e' : finalValue (serial sandwich [0, 1]) (standard (serial sandwich [0, 1])) 0 =
        .app 1 0 [] := rfl
    rw [e, e'] at h₀
    simp at h₀
  · have e' : finalValue (serial sandwich [1, 0]) (standard (serial sandwich [1, 0])) 0 =
        .app 0 1 [.app 1 0 []] := rfl
    rw [e, e'] at h₀
    simp at h₀

private theorem sandwich_yes :
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode ((2, sandwich) :
      MultiversionSerializabilityInstance)) = true := by
  have hw : WellFormed (2, sandwich) := by unfold WellFormed TxnOK; decide
  simp only [scheduleNotOutputBySafeLockingPolicyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨hw, fun LV M compat P _ ⟨Ls, hl, hP, σ, hσ, hS⟩ hsafe => ?_⟩
  have h := hsafe [txn sandwich 0, txn sandwich 1] hw.2.1 (by unfold TxnOK; decide) Ls hl
    (fun j hj => by
      have hj : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hj with rfl | rfl
      · exact hP 0 (by decide)
      · exact hP 1 (by decide)) σ hσ
  rw [hS] at h
  exact not_isSerializable_sandwich h

/-- `r₀(x) r₁(x) w₀(x) w₁(x)`: two equal transactions. -/
private abbrev twins : Schedule :=
  [(0, 0, false), (1, 0, false), (0, 0, true), (1, 0, true)]

/-- `twins` is malformed, since equal transactions do not form a set. -/
private theorem twins_no :
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode ((2, twins) :
      MultiversionSerializabilityInstance)) = false := by
  simp only [scheduleNotOutputBySafeLockingPolicyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  exact absurd hw.2.1 (by decide)

/-- `w₀(x) r₁(x)`: transaction `1` reads the value written by transaction `0`. -/
private abbrev handover : Schedule := [(0, 0, true), (1, 0, false)]

/-- The policy that lets the transactions `w(x)` and `r(x)` run without locks and forbids all
others. -/
private def lockFree (T : List Act) : Set (List (LockedStep Unit Unit)) :=
  {L | (T = [(0, true)] ∨ T = [(0, false)]) ∧ L = T.map .act}

private theorem not_holdsAt {L : List (LockedStep Unit Unit)} (h : ∀ s ∈ L, ∃ a, s = .act a)
    (k : ℕ) (v m : Unit) : ¬ HoldsAt L k v m := by
  rintro ⟨i, -, hi, -⟩
  obtain ⟨a, ha⟩ := h _ (List.mem_of_getElem? hi)
  cases ha

private theorem isLockingPolicy_lockFree : IsLockingPolicy lockFree := by
  rintro T L ⟨hT, rfl⟩
  have hact : ∀ s ∈ T.map (LockedStep.act (LV := Unit) (M := Unit)), ∃ a, s = .act a := by
    intro s hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
    exact ⟨a, rfl⟩
  refine ⟨by rcases hT with rfl | rfl <;> rfl, fun j v m hj => ?_, fun _ _ _ _ =>
    not_holdsAt hact _ _ _, not_holdsAt hact _⟩
  obtain ⟨a, ha⟩ := hact _ (List.mem_of_getElem? hj)
  cases ha

private theorem isLegal_of_act {Ls : List (List (LockedStep Unit Unit))} {σ : List ℕ}
    (h : ∀ L ∈ Ls, ∀ s ∈ L, ∃ a, s = .act a) (hσ : IsInterleaving (Ls.map List.length) σ) :
    IsLegal (fun _ _ => False) Ls σ := by
  refine ⟨hσ, fun p _ t t' _ v m m' hm _ => (not_holdsAt (fun s hs => ?_) _ _ _ hm).elim⟩
  rw [List.getD_eq_getElem?_getD] at hs
  cases hL : Ls[t]? with
  | none => simp [hL] at hs
  | some L => exact h L (List.mem_of_getElem? hL) s (by simpa [hL] using hs)

/-- Each transaction has a single step, so every schedule of them is serial. -/
private theorem isSSRSafe_lockFree : IsSSRSafe (fun _ _ => False) lockFree := by
  intro Ts hnd _ Ls hlen hP σ hσ
  have hTs : ∀ T ∈ Ts, T = [(0, true)] ∨ T = [(0, false)] := by
    intro T hT
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hT
    simpa [List.getD_eq_getElem?_getD, hj] using (hP j hj).1
  have hLs : Ls = Ts.map (List.map .act) := by
    refine List.ext_getElem (by simpa using hlen) fun j hj hj' => ?_
    have hT : j < Ts.length := hlen ▸ hj
    simpa [List.getD_eq_getElem?_getD, hj, hT] using (hP j hT).2
  have hle : Ts.length ≤ 2 := (hnd.subperm (l₂ := [[(0, true)], [(0, false)]]) fun T hT => by
    simpa using hTs T hT).length_le
  have hint := hσ.1
  subst hLs
  have fin : ∀ {n : ℕ} {S : Schedule}, σ.Perm (List.range n) → serial S σ = S →
      IsSerializable n S := fun h e => ⟨σ, h, fun x => by rw [e]⟩
  match Ts, hle, hnd, hTs, hint with
  | [], _, _, _, h =>
    obtain rfl : σ = [] := by simpa [IsInterleaving] using h
    exact fin (.refl _) rfl
  | [T], _, _, hT, h =>
    rcases hT T (by simp) with rfl | rfl <;>
      obtain rfl : σ = [0] := (List.perm_singleton.mp h) <;> exact fin (.refl _) rfl
  | [T, T'], _, hnd, hT, h =>
    rcases hT T (by simp) with rfl | rfl <;> rcases hT T' (by simp) with rfl | rfl
    · simp at hnd
    · have h : σ.Perm [0, 1] := h
      rcases eq_or_eq_of_perm h with rfl | rfl <;> exact fin h rfl
    · have h : σ.Perm [0, 1] := h
      rcases eq_or_eq_of_perm h with rfl | rfl <;> exact fin h rfl
    · simp at hnd

/-- `handover` is well formed, but the safe policy `lockFree` produces it. -/
private theorem handover_no : WellFormed (2, handover) ∧
    scheduleNotOutputBySafeLockingPolicyDec (bitEncode ((2, handover) :
      MultiversionSerializabilityInstance)) = false := by
  refine ⟨by unfold WellFormed TxnOK; decide, ?_⟩
  simp only [scheduleNotOutputBySafeLockingPolicyDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  refine h Unit Unit (fun _ _ => False) lockFree isLockingPolicy_lockFree
    ⟨[[.act (0, true)], [.act (0, false)]], rfl, fun t ht => ?_, [0, 1],
      isLegal_of_act (by simp) (.refl _), rfl⟩ isSSRSafe_lockFree
  have ht : t = 0 ∨ t = 1 := by change t < 2 at ht; omega
  rcases ht with rfl | rfl
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl⟩

/-- One polynomial-time verifier with polynomially bounded certificates accepts `sandwich` with
some certificate, and rejects `handover` and the malformed instance with every certificate that
obeys the bound. -/
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((2, sandwich) :
        MultiversionSerializabilityInstance)).length ∧
          V (bitEncode ((2, sandwich) : MultiversionSerializabilityInstance), w) = true) ∧
      (∀ w : List Bool, w.length ≤ p.eval (bitEncode ((2, handover) :
        MultiversionSerializabilityInstance)).length →
          V (bitEncode ((2, handover) : MultiversionSerializabilityInstance), w) = false) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode ((2, twins) :
        MultiversionSerializabilityInstance)).length →
          V (bitEncode ((2, twins) : MultiversionSerializabilityInstance), w) = false := by
  obtain ⟨p, V, hV, h⟩ := scheduleNotOutputBySafeLockingPolicy_mem_NP
  have reject : ∀ x, scheduleNotOutputBySafeLockingPolicyDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := fun x hx w hw => by
    by_contra hv
    rw [(h x).mpr ⟨w, hw, by simpa using hv⟩] at hx
    cases hx
  exact ⟨p, V, hV, (h _).mp sandwich_yes, reject _ handover_no.2, reject _ twins_no⟩

end ScheduleNotOutputBySafeLockingPolicyScheduleNotOutputBySafeLockingPolicyMemNP

end CSLibExtTest.Complexity.NPComplete
