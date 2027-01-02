/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleConformalLoopEnsemble
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-! # Boundary cases for simple loop ensembles -/

open MathlibExt.Probability.SimpleCLE MeasureTheory Set
open scoped ENNReal

variable {P : Set ℂ → Measure Config} {D U : Set ℂ}

-- The empty collection passes the geometric conditions, but not as a deterministic law.
example (D : Set ℂ) : good D ⟨∅, by simp⟩ := by simp [good]

example (hp : simpleCLE P) (hd : domain D) : P D ≠ Measure.dirac ⟨∅, by simp⟩ := by
  intro he
  have h := (hp D hd).2.2.1
  rw [he, Measure.dirac_apply' _ measurableSet_nonempty] at h
  simp at h

-- For configurations in D the revealed traces are exactly those that meet D outside U.
example {C : Config} (h : good D C) (s : Set ℂ) :
    s ∈ (outside U C).traces ↔ s ∈ C.traces ∧ (s ∩ (D \ U)).Nonempty := by
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨x, hx, hu⟩ := Set.not_subset.mp hn
    exact ⟨hs, x, hx, (h.2.1 s hs).1 hx, hu⟩
  · rintro ⟨hs, x, hx, _, hu⟩
    exact ⟨hs, fun hsub => hu (hsub hx)⟩

example {C : Config} (h : good D C) : (push id C).traces = C.traces := by
  rw [push_traces h continuousOn_id]
  simp

example (U : Set ℂ) (o : Config) (x : ℂ) : ¬ active U (fun _ : Fin 2 => x) o := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h.2 rfl)

open Classical in
-- With no condition on the outside, the same active mask still appears on both sides.
example (hp : simpleCLE P) (hd : domain D) (hu : domain U) (hs : U ⊂ D)
    (n : ℕ) (z : Fin n → ℂ) (A : Fin n → Set Config) (ha : ∀ i, MeasurableSet (A i)) :
    P D {C | active U z (outside U C) ∧ ∀ i, within (reg U (outside U C) (z i)) C ∈ A i} =
      ∫⁻ o, (if active U z o then ∏ i, P (reg U o (z i)) (A i) else 0) ∂(P D).map (outside U) := by
  have h := (hp D hd).2.2.2.2.2 U hu hs
  simpa using (h.2.2 n z A ha).2.2 univ MeasurableSet.univ
