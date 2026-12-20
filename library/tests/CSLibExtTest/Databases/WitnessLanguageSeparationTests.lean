/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.WitnessLanguageSeparation
import Mathlib.Data.Fintype.Prod

/-!
# Strict language separation examples

Over the natural numbers, no expression of level E₁ has the data language of the first witness
`(a₀↓x₀(b₀[x₀=]))*`. Over a single datum the binding-free `(a₀ b₀)*` has it, so the separation
needs infinitely many data values. The general form also covers an infinite alphabet and a set of
data values that is not countable.
-/

namespace Cslib.Databases.REWB.Test

open scoped Computability

private def opening (_ : ℕ) := true
private def closing (_ : ℕ) := false

-- No expression of level E₁ has the data language of the first witness over `ℕ`.
example : ¬ ∃ r : Expr Bool, InLevel (.e 0) r ∧
    r.language ℕ = (witness opening closing 0).language ℕ :=
  witness_language_separation opening closing 0 (by decide)

-- Over the single datum of `Unit`, the binding-free `(a₀ b₀)*`, of level F₀ and so of level E₁,
-- has the data language of the first witness: the separation needs infinitely many data values.
example : ∃ r : Expr Bool, InLevel (.e 0) r ∧
    r.language Unit = (witness opening closing 0).language Unit := by
  refine ⟨.star (.seq (.letter true) (.letter false)),
    .ofF (.star (.seq (.letter true) (.letter false))), ?_⟩
  rw [Expr.language_of_closed _ (by simp [Expr.freeVars]) (fun _ => none),
    Expr.language_of_closed _ (witness_freeVars ..) (fun _ => none)]
  change ((Expr.seq (.letter true) (.letter false)).denote _)∗ =
    ((Expr.bind true 0 (.guard false (.equal 0))).denote _)∗
  congr 1
  ext w
  constructor
  · intro hw
    obtain ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩ := Language.mem_mul.mp hw
    exact ⟨d, [(false, e)], rfl, e, rfl, by simp [Condition.Holds]⟩
  · rintro ⟨d, v, rfl, e, rfl, -⟩
    exact Language.mem_mul.mpr ⟨[(true, d)], ⟨d, rfl⟩, [(false, e)], ⟨e, rfl⟩, rfl⟩

private def letterA (n : ℕ) : Fin 4 := if n = 0 then 0 else 1
private def letterB (n : ℕ) : Fin 4 := if n = 0 then 2 else 3

-- The second witness, of level F₂, has no equivalent expression of level E₂ over `ℕ`.
example : ¬ ∃ r : Expr (Fin 4), InLevel (.e 1) r ∧
    r.language ℕ = (witness letterA letterB 1).language ℕ :=
  witness_language_separation letterA letterB 1 (by decide)

-- At every level, with the infinite alphabet `ℕ`: the witness with `a n = 2 * n` and
-- `b n = 2 * n + 1` has level Fₖ₊₁, but no expression of level Eₖ₊₁ has its data language.
example (k : ℕ) : ∃ r : Expr ℕ, InLevel (.f (k + 1)) r ∧
    ¬ ∃ s : Expr ℕ, InLevel (.e k) s ∧ s.language ℕ = r.language ℕ := by
  refine ⟨witness (2 * ·) (2 * · + 1) k, witness_inLevel .., ?_⟩
  refine witness_language_separation_of_infinite _ _ k ?_
  rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h <;> simp [Fin.ext_iff] at h ⊢ <;> omega

-- `Set ℕ` is not countable, by Cantor's theorem.
example : ¬ Countable (Set ℕ) := fun ⟨⟨f, hf⟩⟩ => Function.cantor_injective f hf

-- The general form applies to the data values `Set ℕ`, which the source's hypotheses exclude.
example : ¬ ∃ r : Expr ℕ, InLevel (.e 1) r ∧
    r.language (Set ℕ) = (witness (2 * ·) (2 * · + 1) 1).language (Set ℕ) :=
  witness_language_separation_of_infinite _ _ 1 (by decide)

end Cslib.Databases.REWB.Test
