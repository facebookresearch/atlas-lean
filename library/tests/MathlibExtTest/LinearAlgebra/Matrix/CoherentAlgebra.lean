/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CoherentAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

open Matrix Matrix.Coherent

namespace MathlibExtTest.LinearAlgebra.Matrix.CoherentAlgebra

-- Directed cyclic differences give three colors; transposition exchanges the two nonzero
-- differences. A walk with specified steps has exactly one possible middle point or none.
private abbrev V := ZMod 3
private def diffColor (p : V × V) := p.2 - p.1
private abbrev cyclic : Setoid (V × V) := Setoid.ker diffColor

private lemma count_steps (p u v : V × V) :
    intersectionCount cyclic (Quotient.mk cyclic u) (Quotient.mk cyclic v) p =
      if diffColor p = diffColor u + diffColor v then 1 else 0 := by
  classical
  unfold intersectionCount
  have mid (k : V) : (Quotient.mk cyclic (p.1, k) = Quotient.mk cyclic u ∧
      Quotient.mk cyclic (k, p.2) = Quotient.mk cyclic v) ↔
      diffColor p = diffColor u + diffColor v ∧ k = p.1 + diffColor u := by
    simp only [Quotient.eq, cyclic, Setoid.ker_def, diffColor]
    constructor
    · rintro ⟨h, g⟩
      exact ⟨by linear_combination (norm := abel) h + g, by linear_combination (norm := abel) h⟩
    · rintro ⟨h, rfl⟩
      exact ⟨by abel, by linear_combination (norm := abel) h⟩
  simp only [mid]; split_ifs with h <;> simp [h]
  have single (z : V) : Finset.univ.filter (fun x ↦ x = z) = {z} := by ext; simp
  rw [single, Finset.card_singleton]

private lemma cyclic_is_configuration : IsCoherentConfiguration cyclic := by
  constructor
  · intro p q h
    change p.2 - p.1 = q.2 - q.1 at h
    calc p.1 = p.2 ↔ p.2 - p.1 = 0 := by rw [sub_eq_zero, eq_comm]
         _ ↔ q.2 - q.1 = 0 := by rw [h]
         _ ↔ _ := by rw [sub_eq_zero, eq_comm]
  · intro p q h
    change p.2 - p.1 = q.2 - q.1 at h
    change p.1 - p.2 = q.1 - q.2; rw [← neg_sub p.2, ← neg_sub q.2, h]
  · intro a b p q h
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a; obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    rw [count_steps, count_steps, show diffColor p = diffColor q from h]

example : IsCoherentAlgebra (Submodule.span ℂ (Set.range (relationMatrix cyclic))) ∧
    ¬ cyclic.r (0, 1) (1, 0) := by
  refine ⟨(isCoherentConfiguration_iff_span cyclic).mp cyclic_is_configuration, ?_⟩
  change diffColor (0, 1) ≠ diffColor (1, 0); decide

-- Coloring the diagonal separately and both path edges alike is not enough. At (0,0) there
-- is one two-edge return walk, but at (1,1) there are two, even though these positions agree.
private def pathColor (p : Fin 3 × Fin 3) : ℕ :=
  if p.1 = p.2 then 0 else if p.1 = 1 ∨ p.2 = 1 then 1 else 2
private abbrev pathSetoid : Setoid (Fin 3 × Fin 3) := Setoid.ker pathColor

example : ¬ IsCoherentAlgebra (Submodule.span ℂ (Set.range (relationMatrix pathSetoid))) := by
  intro h
  have e := (isCoherentConfiguration_iff_span pathSetoid).mpr h
  let c := Quotient.mk pathSetoid (0, 1)
  have same : pathSetoid.r (0, 0) (1, 1) := by change pathColor (0, 0) = pathColor (1, 1); decide
  have bad := e.intersections c c same
  simp only [intersectionCount, Finset.card_filter, Fin.sum_univ_three, c, Quotient.eq,
    pathSetoid, Setoid.ker_def] at bad
  norm_num [pathColor] at bad

-- In the full two-by-two algebra each ordered pair is distinguished by its matrix unit. In
-- particular the diagonal splits into two classes, as a nonhomogeneous configuration permits.
example : let R : Setoid (Fin 2 × Fin 2) := ⊥
    IsCoherentConfiguration R ∧ Submodule.span ℂ (Set.range (relationMatrix R)) = ⊤ ∧
      ¬ R.r (0, 0) (1, 1) := by
  intro R
  classical
  have cell (i j : Fin 2) : relationMatrix R (Quotient.mk R (i, j)) = single i j 1 := by
    ext a b
    change (if Quotient.mk R (a, b) = Quotient.mk R (i, j) then 1 else 0) = _
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst i; subst j; simp
    all_goals
      have ne : Quotient.mk R (a, b) ≠ Quotient.mk R (i, j) := by
        intro e; have pair : (a, b) = (i, j) := Quotient.exact e; cases pair; contradiction
      simp_all [single_apply]; grind
  have coherent : IsCoherentConfiguration R := by
    constructor
    · intro p q h; change p = q at h; subst q; rfl
    · intro p q h; exact congrArg Prod.swap (show p = q from h)
    · intro a b p q h; exact congrArg (intersectionCount R a b) (show p = q from h)
  refine ⟨coherent, top_unique (fun A _ ↦ ?_), by change (0, 0) ≠ ((1, 1) : Fin 2 × Fin 2); decide⟩
  rw [matrix_eq_sum_single A]
  apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem; intro j _
  rw [show single i j (A i j) = A i j • single i j (1 : ℂ) by simp, ← cell]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

end MathlibExtTest.LinearAlgebra.Matrix.CoherentAlgebra
