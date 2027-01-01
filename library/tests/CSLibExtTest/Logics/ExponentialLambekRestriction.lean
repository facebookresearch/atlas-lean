/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.ExponentialLambekRestriction

namespace Cslib.ExponentialLambekRestrictionTest

open MathlibExt.Logic.LambekCalculusWithRelevantModalityWanted
open Cslib.ExponentialLambekRestriction

-- Every sequent derivable in `EL⁻` or in its fragment has a nonempty antecedent.
private theorem antecedent_ne_nil {b : Bool} {Γ : List Formula} {A : Formula}
    (d : Derivable b Γ A) : Γ ≠ [] := by
  induction d with
  | ax => simp
  | overL => simp
  | overR h =>
    obtain ⟨X, hX, -⟩ := h
    exact List.ne_nil_of_mem hX
  | underL => simp
  | underR _ h =>
    obtain ⟨X, hX, -⟩ := h
    exact List.ne_nil_of_mem hX
  | bangL => simp
  | weak => simp
  | contr => simp
  | perm₁ => simp
  | perm₂ => simp

-- In the fragment, every type of a derivable sequent is built by `/` and `!` alone.
private theorem overOnly_of_derivable_false {Γ : List Formula} {A : Formula}
    (d : Derivable false Γ A) : OverOnly A ∧ ∀ B ∈ Γ, OverOnly B := by
  induction d with
  | ax A h => exact ⟨h rfl, by simpa using h rfl⟩
  | overL _ _ ih₁ ih₂ =>
    refine ⟨ih₂.1, fun B hB => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hB
    rcases hB with (hB | rfl | hB) | hB
    · exact ih₂.2 _ (by simp [hB])
    · exact ⟨ih₂.2 _ (by simp), ih₁.1⟩
    · exact ih₁.2 _ hB
    · exact ih₂.2 _ (by simp [hB])
  | overR _ _ ih =>
    exact ⟨⟨ih.1, ih.2 _ (by simp)⟩, fun B hB => ih.2 _ (by simp [hB])⟩
  | underL h => exact absurd h (by decide)
  | underR h => exact absurd h (by decide)
  | bangL _ _ ih =>
    refine ⟨ih.1, fun B hB => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hB
    rcases hB with hB | rfl | hB
    · exact ih.2 _ (by simp [hB])
    · simp only [OverOnly]
      exact ih.2 _ (by simp)
    · exact ih.2 _ (by simp [hB])
  | weak h _ ih =>
    refine ⟨ih.1, fun B hB => ?_⟩
    rcases List.mem_cons.mp hB with rfl | hB
    · exact h rfl
    · exact ih.2 _ hB
  | contr _ ih =>
    refine ⟨ih.1, fun B hB => ih.2 B ?_⟩
    simp only [List.mem_cons] at hB ⊢
    rcases hB with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | perm₁ _ ih =>
    refine ⟨ih.1, fun B hB => ih.2 B ?_⟩
    simp only [List.mem_append, List.mem_cons] at hB ⊢
    rcases hB with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  | perm₂ _ ih =>
    refine ⟨ih.1, fun B hB => ih.2 B ?_⟩
    simp only [List.mem_append, List.mem_cons] at hB ⊢
    rcases hB with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

-- Lemma 3.1 of the source: when every type of the antecedent is a bang-formula, the succedent is
-- a bang-formula of the antecedent.
private theorem bang_succedent {b : Bool} {Γ : List Formula} {A : Formula}
    (d : Derivable b Γ A) (h : ∀ X ∈ Γ, ∃ Y, X = .bang Y) : A ∈ Γ ∧ ∃ Y, A = .bang Y := by
  induction d with
  | ax A _ => exact ⟨List.mem_singleton_self A, h A (List.mem_singleton_self A)⟩
  | @overL Γ Δ₁ Δ₂ A B C _ _ _ _ =>
    obtain ⟨Y, hY⟩ := h (.over B A) (by simp)
    cases hY
  | @overR Γ A B hne _ _ =>
    obtain ⟨X, hX, hX'⟩ := hne
    obtain ⟨Y, rfl⟩ := h X hX
    exact absurd rfl (hX' Y)
  | @underL Γ Δ₁ Δ₂ A B C _ _ _ _ _ =>
    obtain ⟨Y, hY⟩ := h (.under A B) (by simp)
    cases hY
  | @underR Γ A B _ hne _ _ =>
    obtain ⟨X, hX, hX'⟩ := hne
    obtain ⟨Y, rfl⟩ := h X hX
    exact absurd rfl (hX' Y)
  | @bangL Δ₁ Δ₂ A B hne _ _ =>
    obtain ⟨X, hX, hX'⟩ := hne
    have hX₂ : X ∈ Δ₁ ++ Cslib.RelevantLambek.Formula.bang A :: Δ₂ := by
      rcases List.mem_append.mp hX with hX | hX
      · exact List.mem_append_left _ hX
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hX)
    obtain ⟨Y, rfl⟩ := h X hX₂
    exact absurd rfl (hX' Y)
  | @weak Δ A B _ _ ih =>
    have r := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
    exact ⟨List.mem_cons_of_mem _ r.1, r.2⟩
  | @contr Δ A B _ ih =>
    have sub : ∀ X, X ∈ (.bang A :: .bang A :: Δ : List Formula) →
        X ∈ (.bang A :: Δ : List Formula) :=
      fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.mem_cons_self ..
        · exact hX
    have r := ih fun X hX => h X (sub X hX)
    exact ⟨sub _ r.1, r.2⟩
  | @perm₁ Δ₁ Δ₂ A B C _ ih =>
    have hp := List.Perm.append_left Δ₁ (List.Perm.swap (Cslib.RelevantLambek.Formula.bang A) B Δ₂)
    have r := ih fun X hX => h X (hp.mem_iff.mp hX)
    exact ⟨hp.mem_iff.mp r.1, r.2⟩
  | @perm₂ Δ₁ Δ₂ A B C _ ih =>
    have hp := List.Perm.append_left Δ₁ (List.Perm.swap A (Cslib.RelevantLambek.Formula.bang B) Δ₂)
    have r := ih fun X hX => h X (hp.mem_iff.mp hX)
    exact ⟨hp.mem_iff.mp r.1, r.2⟩

-- The non-bang conditions say more than non-emptiness. `!p₀ → p₀ / p₀` would follow by `(→ /)`
-- from `!p₀, p₀ → p₀` if `(→ /)` only asked for a nonempty antecedent, and `!p₀ → p₀` by
-- `(! →)` from `p₀ → p₀` if `(! →)` had no side condition; neither is derivable.
example (b : Bool) : ¬ Derivable b [.bang (.atom 0)] (.over (.atom 0) (.atom 0)) ∧
    ¬ Derivable b [.bang (.atom 0)] (.atom 0) := by
  have h : ∀ X ∈ ([.bang (.atom 0)] : List Formula), ∃ Y, X = .bang Y :=
    fun X hX => ⟨.atom 0, List.mem_singleton.mp hX⟩
  refine ⟨fun d => ?_, fun d => ?_⟩
  · obtain ⟨-, Y, hY⟩ := bang_succedent d h
    cases hY
  · obtain ⟨-, Y, hY⟩ := bang_succedent d h
    cases hY

-- No sequent with an empty antecedent is derivable, here `→ p₀ / p₀`.
example : ¬ Derivable true [] (.over (.atom 0) (.atom 0)) :=
  fun d => antecedent_ne_nil d rfl

-- `(! →)` applies when the rest of the antecedent holds a non-bang-formula:
-- `!(p₀ / p₁), p₁ → p₀`, inside the fragment.
example : Derivable false [.bang (.over (.atom 0) (.atom 1)), .atom 1] (.atom 0) :=
  .bangL (Δ₁ := []) (Δ₂ := [.atom 1]) ⟨.atom 1, by simp, fun Y h => by cases h⟩
    (.overL (Γ := [.atom 1]) (Δ₁ := []) (Δ₂ := []) (.ax _ fun _ => trivial)
      (.ax _ fun _ => trivial))

-- Weakening at the left end: `!p₀, p₁ → p₁`, inside the fragment.
example : Derivable false [.bang (.atom 0), .atom 1] (.atom 1) :=
  .weak (fun _ => trivial) (.ax _ fun _ => trivial)

-- Permutation then contraction: from `!p₀, p₁, !p₀ → p₁` to `!p₀, p₁ → p₁`.
example (d : Derivable true [.bang (.atom 0), .atom 1, .bang (.atom 0)] (.atom 1)) :
    Derivable true [.bang (.atom 0), .atom 1] (.atom 1) :=
  .contr (.perm₁ (Δ₁ := [.bang (.atom 0)]) (Δ₂ := []) d)

-- The axiom `p₀ \ p₀ → p₀ \ p₀` of `EL⁻` is not derivable in the fragment: every sequent
-- derivable in the fragment uses `/` and `!` alone.
example :
    Derivable true [.under (.atom 0) (.atom 0)] (.under (.atom 0) (.atom 0)) ∧
      ¬ Derivable false [.under (.atom 0) (.atom 0)] (.under (.atom 0) (.atom 0)) :=
  ⟨.ax _ fun h => absurd h (by decide), fun d => (overOnly_of_derivable_false d).1⟩

end Cslib.ExponentialLambekRestrictionTest
