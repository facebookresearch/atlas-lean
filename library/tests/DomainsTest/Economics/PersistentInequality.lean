/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.PersistentInequality

@[expose] public section

/-! Tests for `Domains.Economics.PersistentInequality`: a steady state of an economy with a single
profession whose technology turns each worker into `a` units of the good and one successor, and
may also dispose of the good, and dominated and undominated professions at given prices. -/

namespace DomainsTest.Economics.PersistentInequality

open MeasureTheory Domains.Economics.PersistentInequality Economy
open scoped NNReal

/-- The single profession: the only point of `ℝ⁰`. -/
abbrev Pt : Set (EuclideanSpace ℝ (Fin 0)) := Set.univ

/-- The population of mass one at the single profession. -/
noncomputable def unitPop : FiniteMeasure Pt := ⟨Measure.dirac ⟨0, trivial⟩, inferInstance⟩

/-- An economy with a single profession whose technology turns `m` workers into `m * a` units of
the good and `m` successors, and may dispose of `n` units of the good. -/
noncomputable def oneProfession (u : ℝ → ℝ) (δ a : ℝ) : Economy (d := 0) Pt where
  u := u
  δ := δ
  T := {z | ∃ m n : ℝ≥0, z = (m • unitPop, (m : ℝ) * a - n, m • unitPop)}

lemma integral_smul_unitPop (m : ℝ≥0) (f : Pt → ℝ) :
    ∫ h, f h ∂((m • unitPop : FiniteMeasure Pt) : Measure Pt) = (m : ℝ) * f ⟨0, trivial⟩ := by
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  change (m : ℝ≥0) • ∫ h, f h ∂(Measure.dirac (⟨0, trivial⟩ : Pt)) = _
  rw [integral_dirac, NNReal.smul_def, smul_eq_mul]

/-- With wage `a + x₀` and training cost `x₀`, the single-profession economy has the steady state
in which everyone works in the single profession and consumes `a ≥ 0`; disposing of the good would
lower profit. -/
example (u : ℝ → ℝ) (δ a x₀ : ℝ) (ha : 0 ≤ a) :
    (oneProfession u δ a).IsSteadyState unitPop a (fun _ => a + x₀) (fun _ => x₀) where
  initial := rfl
  measurable _ := ⟨measurable_const, measurable_const⟩
  bounded := ⟨|a + x₀| + |x₀|, fun _ _ =>
    ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩⟩
  firms _ := by
    refine ⟨⟨1, 0, by simp⟩, ?_⟩
    rintro z ⟨m, n, rfl⟩
    have h1 : unitPop = (1 : ℝ≥0) • unitPop := (one_smul _ _).symm
    simp only [profit]
    rw [integral_smul_unitPop, integral_smul_unitPop, h1, integral_smul_unitPop,
      integral_smul_unitPop]
    simp
    ring_nf
    linarith [NNReal.coe_nonneg n]
  dynasties := by
    refine ⟨fun _ _ => ⟨0, trivial⟩, fun _ _ => a, fun i => ⟨⟨rfl, fun _ => ⟨ha, by ring⟩⟩, ?_⟩,
      fun _ => ⟨integrable_const _, by simp⟩, ?_⟩
    · rintro h' c' ⟨-, hc'⟩
      have : c' = fun _ => a := funext fun s => by
        have := (hc' s).2
        linarith
      subst this
      exact le_rfl
    · intro t B _
      by_cases hB : (⟨0, trivial⟩ : Pt) ∈ B
      · have hB' : B = Set.univ := Set.eq_univ_of_forall fun p => by
          rwa [Subsingleton.elim p ⟨0, trivial⟩]
        subst hB'
        simp [unitPop]
      · have hB' : B = ∅ := Set.eq_empty_of_forall_notMem fun p hp => hB (by
          rwa [Subsingleton.elim p ⟨0, trivial⟩] at hp)
        subst hB'
        simp

/-- A profession with the same training cost as another and a lower wage is dominated. -/
example : IsDominated (H := (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
    (fun p => (p : EuclideanSpace ℝ (Fin 1)) 0) (fun _ => 0) ⟨0, trivial⟩ :=
  ⟨⟨EuclideanSpace.single 0 1, trivial⟩, le_rfl, by simp, Or.inr (by simp)⟩

/-- The single profession is never dominated. -/
example (w x : Pt → ℝ) : ¬ IsDominated w x ⟨0, trivial⟩ := by
  rintro ⟨g, -, -, hlt⟩
  obtain rfl : g = ⟨0, trivial⟩ := Subsingleton.elim _ _
  exact hlt.elim (lt_irrefl _) (lt_irrefl _)

end DomainsTest.Economics.PersistentInequality
