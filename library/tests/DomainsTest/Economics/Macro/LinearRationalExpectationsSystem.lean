/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Macro.LinearRationalExpectationsSystem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for linear rational expectations systems

On the one-point probability space with the trivial filtration:

* with one state variable, no jump variable, no shock, zero matrices and initial state zero, the
  data satisfy the assumptions of the wanted specification, the zero processes are a
  non-explosive solution of it, and a state process that starts elsewhere is not a solution;
* with no state and no jump variable, which the wanted specification excludes, every pair of
  processes is a non-explosive solution of the general construction.
-/

namespace DomainsTest.Economics.Macro.LinearRationalExpectationsSystem

open MeasureTheory WantedExt.Economics.LinearRationalExpectationsSystemWanted

-- The one-point probability space.
private noncomputable abbrev pt : Measure Unit := Measure.dirac ()

-- The trivial filtration on the one-point space.
private abbrev triv : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊥

/-! ### One state variable, within the wanted specification's assumptions -/

-- The zero process in dimension `d`.
private def zeroProcess (d : ℕ) : Process Unit d := fun _ _ => 0

private theorem condExp_zeroProcess (d : ℕ) (m : MeasurableSpace Unit) (t : ℕ) :
    pt[zeroProcess d t | m] = 0 := by
  change pt[(0 : Unit → EuclideanSpace ℝ (Fin d)) | m] = 0
  exact condExp_zero

private theorem condExp_norm_zero (m : MeasurableSpace Unit) (f : Unit → ℝ) (hf : f = 0) :
    pt[f | m] = 0 := by
  rw [hf]; exact condExp_zero

-- The wanted specification of the scalar-state system with zero matrices and no shock.
private noncomputable def scalarSystem :=
  linearRationalExpectationsSystem Unit pt triv 1 0 0 (by norm_num) 0 0 (zeroProcess 0)
    (fun _ => measurable_const) (fun _ => integrable_zero _ _ _)
    (fun _ => by simp [zeroProcess])
    ⟨0, le_rfl, ae_of_all _ fun _ t j =>
      (congrFun (condExp_norm_zero _ _ (by funext; simp [zeroProcess])) _).le⟩
    0 measurable_const (integrable_zero _ _ _)

/-- The zero processes are a non-explosive solution of the scalar-state system. -/
example : scalarSystem.1.2 (zeroProcess 1) (zeroProcess 0) := by
  refine (scalarSystem.2.2 _ _).2 ⟨(scalarSystem.2.1 _ _).2 ?_, ?_⟩
  · refine ⟨fun _ => measurable_const, fun _ => measurable_const,
      fun _ => integrable_zero _ _ _, fun _ => integrable_zero _ _ _,
      fun _ => by simp [zeroProcess], ae_of_all _ fun _ => rfl, ae_of_all _ fun ω t => ?_,
      ae_of_all _ fun ω t => ?_⟩
    · rw [condExp_zeroProcess]; rfl
    · rw [condExp_zeroProcess]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
      simp only [Fin.append_left]
      simp [zeroProcess]
  · refine ae_of_all _ fun ω => ⟨0, le_rfl, fun t => ?_⟩
    rw [condExp_norm_zero _ _ (by funext; simp [zeroProcess])]
    rfl

/-- A state process that does not start at the initial state is not a solution. -/
example : ¬ scalarSystem.1.1 (fun _ _ => EuclideanSpace.single 0 1) (zeroProcess 0) := by
  intro h
  obtain ⟨ω, hω⟩ := ((scalarSystem.2.1 _ _).1 h).2.2.2.2.2.1.exists
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hω
  simp at this

/-! ### No state and no jump variable, outside the wanted specification's assumptions -/

private theorem eq_of_dim_zero {d : ℕ} (hd : d = 0) (x y : EuclideanSpace ℝ (Fin d)) : x = y := by
  subst hd
  ext i
  exact i.elim0

/-- With no state and no jump variable, every pair of processes is a non-explosive solution of the
general construction. -/
example (A : Matrix (Fin (0 + 0)) (Fin (0 + 0)) ℝ) (B : Matrix (Fin (0 + 0)) (Fin 0) ℝ)
    (z : Process Unit 0) (x₀ : Unit → EuclideanSpace ℝ (Fin 0)) (X : Process Unit 0)
    (P : Process Unit 0) :
    (rationalExpectationsPredicates Unit pt triv 0 0 0 A B z x₀).2 X P := by
  have hX : ∀ t, X t = 0 := fun t => funext fun _ => eq_of_dim_zero rfl _ _
  have hP : ∀ t, P t = 0 := fun t => funext fun _ => eq_of_dim_zero rfl _ _
  have hnorm : ∀ t, (fun η => ‖X t η‖ + ‖P t η‖) = 0 := fun t => by
    funext η; simp [hX t, hP t]
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
      ae_of_all _ fun _ => eq_of_dim_zero rfl _ _, ae_of_all _ fun _ _ => eq_of_dim_zero rfl _ _,
      ae_of_all _ fun _ _ => funext fun i => i.elim0⟩,
    ae_of_all _ fun _ => ⟨0, le_rfl, fun t => ?_⟩⟩
  · rw [hX t]; exact measurable_const
  · rw [hP t]; exact measurable_const
  · rw [hX t]; exact integrable_zero _ _ _
  · rw [hP t]; exact integrable_zero _ _ _
  · rw [hnorm t]; exact integrable_zero _ _ _
  · rw [condExp_norm_zero _ _ (hnorm t)]
    rfl

end DomainsTest.Economics.Macro.LinearRationalExpectationsSystem
