/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ExtinctionTimeContinuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Pruned Pruned.CMJ
open scoped NNReal ENNReal

-- Each individual has one child at its death.
private noncomputable def chain (_ : List ℕ) : History := (1, fun j => if j = 0 then 1 else ∞)

-- Equality with the cutoff deletes the first child, but not the initial individual.
example : extinctionTime chain (fun _ => 1) (fun _ => 1) = 1 := by
  refine le_antisymm (sInf_le ?_) (le_sInf ?_)
  · intro a ha _
    cases a with
    | nil => simp [birthTime, chain]
    | cons j a => simp [retained] at ha
  · intro t ht
    simpa [birthTime, chain] using ht [] (by simp [retained]) (by simp [birthTime])

-- Without pruning, even the simultaneous deaths and births leave no finite zero time.
example : extinctionTime chain (fun _ => 1) (fun _ => 0) = ∞ := by
  apply top_unique
  apply le_sInf
  intro t ht
  have h (n : ℕ) : birthTime chain (List.replicate n 0) = n ∧
      retained chain (fun _ => 1) (fun _ => 0) (List.replicate n 0) ∧ (n : ℝ≥0∞) ≤ t := by
    induction n with
    | zero => simp [birthTime, retained]
    | succ n ih =>
      have hd := ht _ ih.2.1 (ih.1.trans_le ih.2.2)
      rw [ih.1] at hd
      simp [List.replicate_succ, birthTime, retained, ih.1, ih.2.1, chain, Nat.cast_succ] at hd ⊢
      exact hd
  by_contra! hlt
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
  exact hn.not_ge (h n).2.2

-- Continuity after conversion to real values, for a constant schedule.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → List ℕ → History} (hm : ∀ a, Measurable fun ω => X ω a)
    (hi : iIndepFun (fun a ω => X ω a) μ) (hn : ∀ a s, μ {ω | (X ω a).1 = s} = 0)
    (hf : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, {a | birthTime (X ω) a ≤ (t : ℝ≥0∞)}.Finite)
    (u : Ω → List ℕ → ℝ) (p : Set.Icc (0 : ℝ) 1) :
    Continuous fun t : ℝ≥0 => μ.real {ω | extinctionTime (X ω) (u ω) (fun _ => p) ≤ (t : ℝ≥0∞)} :=
  ENNReal.continuousOn_toReal.comp_continuous
    (continuousExtinction hm hi hn (fun t => hf.mono fun _ h => h t) u (fun _ => p))
    (fun _ => measure_ne_top _ _)
