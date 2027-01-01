/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Modal.OneVariable

/-! # Tests for the one-variable first-order modal logics Q¹K and Q¹S5 -/

namespace Cslib.Modal.OneVariable

open Cslib.Modal.OneVariable.Formula

/-- Two worlds, of which `true` is accessible only from `false` and `false` from none, and two
individuals; the predicate symbol `0` holds only of `true`, at the world `true`. -/
private def twoWorlds : KripkeModel Bool (ℕ × Bool) where
  nonempty_world := ⟨false⟩
  rel w v := w = false ∧ v = true
  valuation w p := w = true ∧ p = (0, true)

-- The quantifier shadows the free variable: `∃x p(x) ∧ ¬p(x)` is satisfiable.
example : Satisfies twoWorlds true false (.conj (.ex (.atom 0)) (.neg (.atom 0))) :=
  ⟨⟨true, rfl, rfl⟩, fun h => Bool.noConfusion (congrArg Prod.snd h.2)⟩

-- At a world without successors every `□φ` is true and every `◇φ` is false.
example (d : Bool) (φ : Formula) : Satisfies twoWorlds true d φ.box :=
  satisfies_box.mpr fun _ h => Bool.noConfusion h.1

example (d : Bool) (φ : Formula) : ¬ Satisfies twoWorlds true d (.dia φ) :=
  fun ⟨_, h, _⟩ => Bool.noConfusion h.1

-- `φ → ◇φ` belongs to Q¹S5 but `⊤ → ◇⊤` does not belong to Q¹K.
example (φ : Formula) : φ.imp (.dia φ) ∈ q1S5 := fun _ _ _ _ hM w _ =>
  satisfies_imp.mpr fun h => ⟨w, hM w w, h⟩

example : top.imp (.dia top) ∉ q1K := fun h =>
  have ⟨_, hv, _⟩ := satisfies_imp.mp (h Bool Bool twoWorlds true true) trivial
  Bool.noConfusion hv.1

-- All worlds share one domain, so `◇∃x φ` and `∃x ◇φ` are equivalent.
example (φ : Formula) : (dia (ex φ)).imp (ex (dia φ)) ∈ q1K := fun _ _ _ _ _ _ =>
  satisfies_imp.mpr fun ⟨v, hv, e, he⟩ => ⟨e, v, hv, he⟩

example (φ : Formula) : (ex (dia φ)).imp (dia (ex φ)) ∈ q1K := fun _ _ _ _ _ _ =>
  satisfies_imp.mpr fun ⟨e, v, hv, he⟩ => ⟨v, hv, e, he⟩

-- The signature of an interpolant is exactly the given one, even when a smaller one would do.
example : IsUniformInterpolant q1K ∅ top top :=
  ⟨rfl, fun _ _ _ _ _ _ => satisfies_imp.mpr id, fun _ _ h => h⟩

example : ¬ IsUniformInterpolant q1K {0} top top := fun h =>
  Finset.empty_ne_singleton 0 h.1

-- `p₀(x) ∧ p₁(x)` is not a conservative extension of `¬p₀(x)`, which it does not entail.
example : (conj (.atom 0) (.atom 1), neg (.atom 0)) ∉ conservativeExtensionProblem q1K := by
  intro h
  let M : KripkeModel Unit (ℕ × Unit) := ⟨⟨()⟩, fun _ _ => False, fun _ _ => True⟩
  exact satisfies_imp.mp (h.1 Unit Unit M () ()) ⟨trivial, trivial⟩ trivial

-- `p₀(x) ∧ p₁(x)` is a conservative extension of `p₀(x)`.
example : (conj (.atom 0) (.atom 1), atom 0) ∈ conservativeExtensionProblem q1K := by
  refine ⟨fun _ _ _ _ _ _ => satisfies_imp.mpr And.left, fun χ hχ h W D _ M w d => ?_⟩
  -- Make the symbol `1` true everywhere, which does not change the truth of `χ`.
  let N : KripkeModel W (ℕ × D) := ⟨M.nonempty_world, M.rel, fun w p => p.1 = 1 ∨ M.valuation w p⟩
  have hN : ∀ φ : Formula, φ.sig ⊆ {0} → ∀ w d, Satisfies N w d φ ↔ Satisfies M w d φ := by
    intro φ
    induction φ with
    | atom p =>
      intro hp w d
      have hp : p = 0 := by simpa [sig] using hp
      subst hp
      exact or_iff_right Nat.zero_ne_one
    | top => exact fun _ _ _ => Iff.rfl
    | neg φ ih => exact fun hs w d => not_congr (ih hs w d)
    | conj φ ψ ih₁ ih₂ =>
      exact fun hs w d => and_congr (ih₁ (Finset.union_subset_left hs) w d)
        (ih₂ (Finset.union_subset_right hs) w d)
    | ex φ ih => exact fun hs w _ => exists_congr fun e => ih hs w e
    | dia φ ih => exact fun hs _ d => exists_congr fun v => and_congr_right fun _ => ih hs v d
  refine satisfies_imp.mpr fun h₀ => (hN χ hχ w d).1 ?_
  exact satisfies_imp.mp (h W D N w d) ⟨.inr h₀, .inl rfl⟩

end Cslib.Modal.OneVariable
