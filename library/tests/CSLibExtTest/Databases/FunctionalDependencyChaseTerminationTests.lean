/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyChaseTermination
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.SetLike.Fintype

/-!
# Tests for termination and uniqueness of the functional-dependency chase

One binary relation holds the rows `(0, x₁)`, `(0, x₂)`, `(0, x₃)`, with constant key `0` and
variables ordered by index, under the dependency from the first column to the second. Its chase
can start with different replacements, and every chase sequence ends at the single row `(0, x₁)`.
A second atom set has two constants in the second column, so every chase sequence of it fails.
-/

namespace Cslib.Databases.FDChaseTerminationTests

open FDChase

private abbrev schema : RelationalSchema where
  Name := Unit
  Attr _ := Fin 2

private abbrev Term := ℕ ⊕ ℕ
private abbrev Row := Fin 2 → Term
private abbrev Atoms := AtomSet schema ℕ ℕ

private def atoms (r : Set Row) (hr : r.Finite) : Atoms where
  val _ := r
  property _ := hr

private def key : FD (Fin 2) := ⟨{0}, {1}⟩

private def deps : (R : schema.Name) → Set (FD (schema.Attr R)) := fun _ => {key}

private def row (t : Term) : Row := ![.inl 0, t]

private def three : Atoms :=
  atoms {row (.inr 1), row (.inr 2), row (.inr 3)}
    (((Set.finite_singleton _).insert _).insert _)

private def one : Atoms := atoms {row (.inr 1)} (Set.finite_singleton _)

-- A family of dependencies on a schema is finite: the theorem assumes no finiteness of `deps`.
example (S : RelationalSchema) (F : (R : S.Name) → Set (FD (S.Attr R))) (R : S.Name) :
    (F R).Finite := by
  have : Finite (FD (S.Attr R)) :=
    Finite.of_injective (fun f => (f.lhs, f.rhs)) fun f g h => by
      cases f; cases g; cases h; rfl
  exact Set.toFinite _

private theorem step_of_rows {I : Atoms} {a b : Term} (ha : row a ∈ I.val ())
    (hb : row b ∈ I.val ()) (hne : a ≠ b) : Step deps I (replacementOf a b) := by
  refine step_iff.mpr ⟨(), key, rfl, (1 : Fin 2), by decide, row a, ha, row b, hb, ?_, hne, rfl⟩
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  rfl

private theorem replace_comp_row (p : ℕ × Term) (t : Term) :
    replace p ∘ row t = row (replace p t) := by
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

private theorem one_saturated : ¬ ∃ p, Step deps one p := by
  rintro ⟨p, hp⟩
  obtain ⟨_, _, _, i, _, u, hu, v, hv, _, hne, _⟩ := step_iff.mp hp
  exact hne (congrFun ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm) i)

private theorem step_two_one : Step deps three (some (2, .inr 1)) :=
  step_of_rows (a := .inr 2) (b := .inr 1) (.inr (.inl rfl)) (.inl rfl) (by decide)

private theorem step_three_two : Step deps three (some (3, .inr 2)) :=
  step_of_rows (a := .inr 3) (b := .inr 2) (.inr (.inr rfl)) (.inr (.inl rfl)) (by decide)

private theorem image_image : mapTerms (replace (3, .inr 1)) (mapTerms (replace (2, .inr 1)) three)
    = one := by
  apply AtomSet.ext
  funext _
  rw [mapTerms_val, mapTerms_val]
  change (fun t => replace (3, .inr 1) ∘ t) '' ((fun t => replace (2, .inr 1) ∘ t) ''
    {row (.inr 1), row (.inr 2), row (.inr 3)}) = {row (.inr 1)}
  simp [Set.image_insert_eq, replace_comp_row, replace_inr]

/-- The sequence that replaces `x₂` by `x₁` and then `x₃` by `x₁`. -/
private def viaOne : Sequence deps three where
  replacements := [(2, .inr 1), (3, .inr 1)]
  outcome := some one
  run := by
    refine .next step_two_one (.next ?_ (image_image ▸ .nil _))
    refine step_of_rows (a := .inr 3) (b := .inr 1) ?_ ?_ (by decide)
    · exact ⟨row (.inr 3), .inr (.inr rfl), by simp [replace_comp_row, replace_inr]⟩
    · exact ⟨row (.inr 1), .inl rfl, by simp [replace_comp_row, replace_inr]⟩
  saturated := by
    rintro _ ⟨⟩
    exact one_saturated

-- Every chase sequence ends at the row with the least variable, whatever it replaces first.
private theorem outcome_three (s : Sequence deps three) : s.outcome = some one :=
  (terminates_with_unique_result deps three).2.2.1 s viaOne

-- The run that starts by replacing `x₃` by `x₂` extends to a sequence other than `viaOne`, with
-- the same outcome and the same image under its chase homomorphism.
example : ∃ (s : Sequence deps three) (h : s.outcome = some one),
    s.replacements ≠ viaOne.replacements ∧
      mapTerms (s.hom h) three = mapTerms (viaOne.hom rfl) three := by
  obtain ⟨-, hext, -, himage, -⟩ := terminates_with_unique_result deps three
  obtain ⟨s, t, hs, -⟩ := hext _ _ (.next step_three_two (.nil _))
  refine ⟨s, outcome_three s, ?_, himage s viaOne one one _ _⟩
  rw [hs]
  exact fun h => absurd (congrArg Prod.fst (List.cons.inj h).1) (by decide)

-- Client: the public existence and uniqueness result supplies the hypothesis of `result`.
example : result (existsUnique_outcome deps three) = some one :=
  result_eq_outcome _ viaOne

example (states : ℕ → Atoms) (replacements : ℕ → ℕ × Term) :
    ¬ InfiniteRun deps three states replacements :=
  fun h => (terminates_with_unique_result deps three).1 ⟨states, replacements, h⟩

example : (RelationalSchema.Instance.activeDomain
      (mapTerms (replace (2, .inr 1)) three).val).ncard <
    (RelationalSchema.Instance.activeDomain three.val).ncard :=
  ((terminates_with_unique_result deps three).2.2.2.2 three _ step_two_one).2

private def clash : Atoms :=
  atoms {row (.inl 1), row (.inl 2)} ((Set.finite_singleton _).insert _)

private def failing : Sequence deps clash where
  replacements := []
  outcome := none
  run := .fail (step_of_rows (a := .inl 1) (b := .inl 2) (.inl rfl) (.inr rfl) (by decide))
  saturated := by simp

-- Distinct constants in the dependent column make every chase sequence fail.
example (s : Sequence deps clash) : s.outcome = none :=
  (terminates_with_unique_result deps clash).2.2.1 s failing

example : result (existsUnique_outcome deps clash) = none :=
  result_eq_outcome _ failing

end Cslib.Databases.FDChaseTerminationTests
