/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.RegexWithBinding

/-!
# Lexical scope and iteration examples

The examples distinguish binding a single value around a repetition from rebinding on every
repetition. They also distinguish a shared initial valuation from independent choices per factor.
-/

namespace Cslib.Databases.REWB.Test

open scoped Computability

private abbrev E := Expr Bool
private abbrev ν₀ := fun _ : ℕ => (none : Option ℕ)

-- Boolean combinations test one datum against the named entries of the same valuation.
example : (Condition.conj (.neg (.equal 0)) (.disj (.equal 1) (.unequal 0))).Holds
    (fun x => some (x + 2)) 3 := by simp [Condition.Holds]

-- A single free value is chosen for both factors. Exactly equal data can pass both guards.
example (d e : ℕ) : [(true, d), (true, e)] ∈
    (Expr.seq (.guard true (.equal 0)) (.guard true (.equal 0))).language ℕ ↔ d = e := by
  constructor
  · rintro ⟨ν, _, h⟩
    obtain ⟨_, ⟨x, rfl, hx⟩, _, ⟨y, rfl, hy⟩, hxy⟩ := Language.mem_mul.mp h
    have heq : x = y := Option.some.inj (hx.symm.trans hy)
    have hde : d = y ∧ e = y := by
      simpa [heq] using (congrArg (List.map Prod.snd) hxy).symm
    exact hde.1.trans hde.2.symm
  · rintro rfl
    let ν := fun _ : ℕ => some d
    refine ⟨ν, fun _ _ => ⟨d, rfl⟩, Language.mem_mul.mpr ?_⟩
    exact ⟨[(true, d)], ⟨d, rfl, rfl⟩, [(true, d)], ⟨d, rfl, rfl⟩, rfl⟩

-- In particular, an undefined free variable does not license an inequality test.
example : ¬ (Expr.guard true (.unequal 7)).Compatible ν₀ := by
  simp [Expr.Compatible, Expr.freeVars, Condition.vars, ν₀]

private def innerOuter : E :=
  .bind true 0 (.seq (.bind false 0 (.guard false (.equal 0))) (.guard true (.equal 0)))

-- The inner guard sees the inner value, while the last guard sees the restored outer value.
example : [(true, 3), (false, 7), (false, 7), (true, 3)] ∈ innerOuter.language ℕ := by
  refine ⟨ν₀, by simp [Expr.Compatible, innerOuter, Expr.freeVars, Condition.vars], ?_⟩
  refine ⟨3, _, rfl, Language.mem_mul.mpr ?_⟩
  refine ⟨[(false, 7), (false, 7)], ?_, [(true, 3)], ?_, rfl⟩
  · exact ⟨7, _, rfl, 7, rfl, by simp [Condition.Holds]⟩
  · exact ⟨3, rfl, by simp [Condition.Holds]⟩

private def pairStep : E := .bind true 0 (.guard false (.equal 0))
private theorem pair_mem (d : ℕ) : [(true, d), (false, d)] ∈ pairStep.denote ν₀ :=
  ⟨d, _, rfl, d, rfl, by simp [Condition.Holds]⟩

-- Two iterations can bind different data, including when no initial value is defined.
example : [(true, 3), (false, 3), (true, 7), (false, 7)] ∈ pairStep.star.denote ν₀ := by
  apply Language.mem_kstar.mpr
  refine ⟨[[(true, 3), (false, 3)], [(true, 7), (false, 7)]], rfl, ?_⟩
  intro w hw
  have hw' : w = [(true, 3), (false, 3)] ∨ w = [(true, 7), (false, 7)] := by simpa using hw
  rcases hw' with rfl | rfl <;> exact pair_mem _

-- A binder *outside* a repetition with zero repetitions still has to consume its own letter.
example : ([] : List (Bool × ℕ)) ∉
    (Expr.bind true 0 (.star (.guard false (.equal 0)))).denote ν₀ := by
  rintro ⟨_, _, h, _⟩
  cases h

-- The other example of Definition 2.2 binds once outside the star. Every following
-- letter must carry the initial datum, including when the suffix is empty.
example (d : ℕ) (v : List (Bool × ℕ)) :
    (true, d) :: v ∈ (Expr.bind true 0 (.star (.guard false (.equal 0)))).language ℕ ↔
      ∀ p ∈ v, p = (false, d) := by
  let r : E := .bind true 0 (.star (.guard false (.equal 0)))
  change _ ∈ r.language ℕ ↔ _
  rw [r.language_of_closed (by simp [r, Expr.freeVars, Condition.vars]) ν₀]
  constructor
  · rintro ⟨e, u, h, hu⟩
    obtain ⟨hed, hvu⟩ := List.cons.inj h
    obtain rfl := (congrArg Prod.snd hed : d = e)
    subst u
    intro p hp
    obtain ⟨ha, hd⟩ := Expr.mem_star_guard.mp hu p hp
    exact Prod.ext ha (by simpa [Condition.Holds] using hd.symm)
  · intro h
    refine ⟨d, v, rfl, Expr.mem_star_guard.mpr ?_⟩
    intro p hp
    rw [h p hp]
    simp [Condition.Holds]

private def opening (_ : ℕ) := true
private def closing (_ : ℕ) := false

-- The first witness is the iterated pair, not a single binder around an iteration.
example : witness opening closing 0 = pairStep.star := rfl

-- This excludes the *written expression* from E₁. It does not exclude another expression
-- from E₁ with equal language, the substantially stronger semantic separation statement.
example : ¬ InLevel (.e 0) (witness opening closing 0) := by
  change ¬ InLevel (.e 0) pairStep.star
  intro h
  cases h with
  | ofF hf => cases hf with | star hs => cases hs

example : InLevel (.f 2) (witness opening closing 1) := witness_inLevel ..
example (k : ℕ) : (witness opening closing k).language ℕ = (witness opening closing k).denote ν₀ :=
  Expr.language_of_closed _ (witness_freeVars ..) _

-- A one-edge data graph returns the endpoints only at the matching letter.
example : (Expr.letter true).query (fun (i : Fin 2) l j => i = 0 ∧ j = 1 ∧ l = (true, 6)) 0 1 := by
  refine ⟨[(true, 6)], ⟨ν₀, by simp [Expr.Compatible, Expr.freeVars], ⟨6, rfl⟩⟩,
    .cons (by decide) (.nil _)⟩

end Cslib.Databases.REWB.Test
