/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolvableSubnormalSeries
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.PUnit

/-! # Tests for solvability by abelian-factor subnormal series -/

open MathlibExt.GroupTheory

-- In a trivial group the top and bottom subgroups already agree at stage zero.
example : Nonempty (AbelianSubnormalSeries PUnit 0) := by
  exact ⟨{
    term := fun _ => ⊥
    first_eq_top := (Subgroup.eq_top_iff' _).mpr fun x => by
      rw [Subsingleton.elim x 1]
      exact one_mem _
    last_eq_bot := rfl
    step_le := Fin.elim0
    step_normal := Fin.elim0
    factor_comm := fun i => Fin.elim0 i
  }⟩

-- The nontrivial abelian group ℤ cannot have a zero-length series.
example (S : AbelianSubnormalSeries (Multiplicative ℤ) 0) : False := by
  have h : (⊤ : Subgroup (Multiplicative ℤ)) = ⊥ := S.first_eq_top.symm.trans S.last_eq_bot
  exact top_ne_bot h

-- Its first commutator subgroup is trivial, independently of the criterion.
private theorem int_derived_first : Subgroup.derivedSeries (Multiplicative ℤ) 1 = ⊥ := by
  rw [Subgroup.derivedSeries_one, commutator_eq_bot_iff]
  infer_instance

-- Construct the length-one series directly, including the relative normality and the quotient.
private def intSeries : AbelianSubnormalSeries (Multiplicative ℤ) 1 where
  term := Fin.cases ⊤ fun _ => ⊥
  first_eq_top := rfl
  last_eq_bot := rfl
  step_le i := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact bot_le
  step_normal i := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    exact (Subgroup.normal_bot : (⊥ : Subgroup (Multiplicative ℤ)).Normal).comap _
  factor_comm i := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    infer_instance

-- The public criterion uses the series to prove solvability and bounds its first term.
example : Group.IsSolvable (Multiplicative ℤ) ∧
    Subgroup.derivedSeries (Multiplicative ℤ) 1 ≤ intSeries.term (Fin.last 1) := by
  have h := isSolvable_iff_exists_abelianSubnormalSeries (Multiplicative ℤ)
  exact ⟨h.1.mpr ⟨1, ⟨intSeries⟩⟩, h.2.1 1 intSeries (Fin.last 1)⟩

-- The shortest-length clause also gives the actual truncation of the derived series as a witness.
example : ∃ S : AbelianSubnormalSeries (Multiplicative ℤ) 1,
    ∀ i, S.term i = Subgroup.derivedSeries (Multiplicative ℤ) i :=
  (isSolvable_iff_exists_abelianSubnormalSeries (Multiplicative ℤ)).2.2 1 int_derived_first
