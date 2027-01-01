/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.ProjectionModels
import Mathlib.Algebra.BigOperators.Fin

/-! Projection extensions over the natural numbers, with every projection constantly `0`. Neither
essential uninterpretedness nor the restriction to terms that are not variables can be dropped from
the third claim of `projectionExtension_agrees`. -/

open TypedFirstOrder Cslib.Logic.EssentiallyUninterpreted

namespace ProjectionModelsTests

private def sig : Signature Unit where
  Functions _ _ := Bool
  Relations _ := Unit

private abbrev Names (_ : Unit) := Unit
private abbrev Tm := Term sig Names [] ()

-- The function symbol `true` and every relation symbol are uninterpreted; `false` is interpreted.
private def symbols : FreeSymbols sig where
  function f := f = true
  relation _ := True

private abbrev x : Tm := .free ()
private abbrev app (f : Bool) (t : Tm) : Tm := .app (dom := [()]) f (fun _ => t)
private abbrev system (t : Tm) : List (Clause sig Names) :=
  [[(true, .rel (d := [()]) () (fun _ => t))]]

-- A function symbol adds its arguments, so a constant is `0`; a relation says that all are `0`.
private def natModel : Interpretation (seededSignature sig) where
  Carrier _ := ℕ
  nonempty_carrier _ := ⟨0⟩
  function {d _} _ v := ∑ i : Fin d.length, (v i : ℕ)
  RelMap _ v := ∀ i, v i = (0 : ℕ)

private theorem groundValue_eq_zero {s} (g : Ground sig s) :
    groundValue natModel g = (0 : ℕ) := by
  induction g with
  | free e => exact e.elim
  | bound i => nomatch i
  | @app d _ f ts ih =>
    change ∑ i : Fin d.length, (groundValue natModel (ts i) : ℕ) = 0
    exact Finset.sum_eq_zero fun i _ => ih i

private abbrev zero (F : List (Clause sig Names)) :
    ∀ s, Slot F s → natModel.Carrier s → natModel.Carrier s := fun _ _ _ => (0 : ℕ)

private theorem zero_isProjectionFamily {F : List (Clause sig Names)} (a : Seeds F) :
    IsProjectionFamily symbols a natModel (zero F) where
  mem_image j _ hj :=
    let ⟨g, hg⟩ := relevantDomains_nonempty symbols a j hj
    ⟨g, hg, groundValue_eq_zero g⟩
  apply_groundValue _ g _ _ := (groundValue_eq_zero g).symm
  variable_eq _ _ _ _ _ _ := rfl

private noncomputable abbrev extension (F : List (Clause sig Names)) :
    Interpretation (seededSignature sig) :=
  projectionExtension symbols natModel (zero F)

-- `P` holds of `0` only, but of every number after projection. So the projection extension
-- satisfies the clause `P(x)`, which fails in the original interpretation.
example (v : ∀ s, Names s → ℕ) : (system x)[0].Holds (originalReduct (extension (system x))) v :=
  ⟨_, List.mem_cons_self, iff_of_true rfl
    ((projectionExtension_relMap natModel (zero (system x)) (U := symbols) trivial _).mpr
      fun _ => rfl)⟩

example : ¬ (system x)[0].Holds (originalReduct natModel) (fun _ _ => (5 : ℕ)) := by
  rintro ⟨l, hl, h⟩
  obtain rfl := List.mem_singleton.mp hl
  have h₀ : (5 : ℕ) = 0 := h.mp rfl (0 : Fin 1)
  omega

private theorem app_site (f : Bool) :
    (⟨(), some (.rel (d := [()]) () 0), app f x⟩ : Site sig Names) ∈ (system (app f x))[0].sites :=
  ⟨_, List.mem_cons_self, (0 : Fin 1), self_mem_termSites _ _⟩

private theorem isEssentiallyUninterpreted :
    IsEssentiallyUninterpreted symbols (system (app true x)) := by
  intro C hC s y p hy
  obtain rfl := List.mem_singleton.mp hC
  obtain ⟨l, hl, hy⟩ := hy
  obtain rfl := List.mem_singleton.mp hl
  obtain ⟨_, h | ⟨_, h | h⟩⟩ := hy
  · cases h
  · cases h
    exact ⟨_, rfl, rfl⟩
  · exact h.elim

private theorem termValue_app (f : Bool) (n : ℕ) :
    termValue natModel (fun _ _ => n) (app f x) = n := by
  change ∑ _ : Fin 1, n = n
  simp

-- For the uninterpreted symbol, `f(x)` at `5` in the extension is `f(x)` at `0` before it.
example (a : Seeds (system (app true x))) :
    termValue (extension (system (app true x))) (fun _ _ => (5 : ℕ)) (app true x) = (0 : ℕ) :=
  ((projectionExtension_agrees isEssentiallyUninterpreted a natModel _
    (zero_isProjectionFamily a)).2.2 0 _ _ _ (app_site true) (by rintro _ ⟨⟩) _).trans
      (termValue_app true 0)

example : termValue natModel (fun _ _ => (5 : ℕ)) (app true x) = (5 : ℕ) := termValue_app true 5

-- Without essential uninterpretedness the third claim fails: in `P(h(x))` with `h` interpreted,
-- `h(x)` keeps its value `5` in the extension, while its value at the projected assignment is `0`.
example : termValue (extension (system (app false x))) (fun _ _ => (5 : ℕ)) (app false x) ≠
    termValue natModel (fun s y => zero (system (app false x)) s (.var 0 y) (5 : ℕ))
      (app false x) := by
  have h₁ : termValue (extension (system (app false x))) (fun _ _ => (5 : ℕ)) (app false x) =
      (5 : ℕ) :=
    (projectionExtension_function_of_not natModel (zero (system (app false x))) (U := symbols)
      (d := [()]) (f := false) (by rintro ⟨⟩) (fun _ => (5 : ℕ))).trans (termValue_app false 5)
  intro h
  have h₀ : (5 : ℕ) = 0 := h₁.symm.trans (h.trans (termValue_app false 0))
  omega

-- The third claim fails for a variable, whose value is not projected.
example : termValue (extension (system x)) (fun _ _ => (5 : ℕ)) x ≠
    termValue natModel (fun s y => zero (system x) s (.var 0 y) (5 : ℕ)) x := by
  intro h
  have h₀ : (5 : ℕ) = 0 := h
  omega

end ProjectionModelsTests
