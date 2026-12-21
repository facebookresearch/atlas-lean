/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.Cmin
import MathlibExt.Logic.FormalInconsistency

/-! # Tests and edge-case checks for the Hilbert calculus Cmin -/

namespace MathlibExt.Logic.Cmin.Tests

open MathlibExt.Logic.LKSoundness
open MathlibExt.Logic.Cmin

private def p0 : PForm := .atom 0
private def p1 : PForm := .atom 1

-- Every schema (Min1)-(Min11) is an axiom and a theorem, including the exact (Min2) order.
example (a b : PForm) : IsTheorem (.impl a (.impl b a)) := .ax (.min1 a b)
example (a b c : PForm) :
    IsTheorem (.impl (.impl a b) (.impl (.impl a (.impl b c)) (.impl a c))) :=
  .ax (.min2 a b c)
example (a b : PForm) : IsTheorem (.impl a (.impl b (.conj a b))) := .ax (.min3 a b)
example (a b : PForm) : IsTheorem (.impl (.conj a b) a) := .ax (.min4 a b)
example (a b : PForm) : IsTheorem (.impl (.conj a b) b) := .ax (.min5 a b)
example (a b : PForm) : IsTheorem (.impl a (.disj a b)) := .ax (.min6 a b)
example (a b : PForm) : IsTheorem (.impl b (.disj a b)) := .ax (.min7 a b)
example (a b c : PForm) :
    IsTheorem (.impl (.impl a c) (.impl (.impl b c) (.impl (.disj a b) c))) :=
  .ax (.min8 a b c)
example (a b : PForm) : IsTheorem (.disj a (.impl a b)) := .ax (.min9 a b)
example (a : PForm) : IsTheorem (.disj a (.neg a)) := .ax (.min10 a)
example (a : PForm) : IsTheorem (.impl (.neg (.neg a)) a) := .ax (.min11 a)

-- Non-axioms are rejected by IsAxiom, including A → A and the explosion schema A → (¬A → B).
example : ¬ IsAxiom (.impl p0 p0) := by
  rintro h
  cases h

example : ¬ IsAxiom (.impl p0 (.impl (.neg p0) p1)) := by
  rintro h
  cases h

-- Classical soundness of all 11 schemas and MP confirms non-triviality and catches schema typos.
private theorem eval_true_of_isAxiom (v : ℕ → Bool) {a : PForm} (h : IsAxiom a) :
    a.eval v = true := by
  cases h with
  | min1 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min2 a b c =>
    simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> cases c.eval v <;> rfl
  | min3 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min4 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min5 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min6 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min7 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min8 a b c =>
    simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> cases c.eval v <;> rfl
  | min9 a b => simp only [PForm.eval]; cases a.eval v <;> cases b.eval v <;> rfl
  | min10 a => simp only [PForm.eval]; cases a.eval v <;> rfl
  | min11 a => simp only [PForm.eval]; cases a.eval v <;> rfl

private theorem eval_true_of_derives (v : ℕ → Bool) {Γ : Set PForm} {a : PForm}
    (hΓ : ∀ b ∈ Γ, b.eval v = true) (h : Derives Γ a) : a.eval v = true := by
  induction h with
  | hyp hb => exact hΓ _ hb
  | ax ha => exact eval_true_of_isAxiom v ha
  | mp _ _ iha ihab =>
    simp only [PForm.eval, iha, Bool.not_true, Bool.false_or] at ihab
    exact ihab

-- No uniform substitution on premises: {p0} does not derive p1, and ∅ does not derive p0.
example : ¬ Derives {p0} p1 := by
  intro h
  have hv := eval_true_of_derives (fun n => decide (n = 0))
    (by
      intro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      rfl) h
  cases hv

example : ¬ IsTheorem p0 := by
  intro h
  have hv := eval_true_of_derives (fun _ => false) (Γ := ∅) (fun _ hb => False.elim hb) h
  cases hv

-- Degenerate case: the empty sequence is never a derivation, even for an axiom or premise.
example (Γ : Set PForm) (a : PForm) : ¬ IsDerivation Γ [] a := by
  rintro ⟨hlast, _⟩
  cases hlast

-- Degenerate case: a singleton sequence [a] is a derivation of a iff a ∈ Γ or IsAxiom a.
example (Γ : Set PForm) (a : PForm) :
    IsDerivation Γ [a] a ↔ a ∈ Γ ∨ IsAxiom a := by
  constructor
  · rintro ⟨_, hstep⟩
    rcases hstep ⟨0, by simp⟩ with hmem | hax | ⟨j, _, hj, _, _⟩
    · exact Or.inl hmem
    · exact Or.inr hax
    · exact absurd hj (Nat.not_lt_zero _)
  · rintro (hmem | hax)
    · refine ⟨rfl, fun i => Or.inl ?_⟩
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simpa [hi] using hmem
    · refine ⟨rfl, fun i => Or.inr (Or.inl ?_)⟩
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simpa [hi] using hax

-- A sequence ending with the wrong formula is not a derivation of p0.
example : ¬ IsDerivation {p0, p1} [p0, p1] p0 := by
  rintro ⟨hlast, _⟩
  simp [p0, p1] at hlast

-- A sequence that places an unjustified conclusion before its premises is rejected.
example : ¬ IsDerivation {p0, .impl p0 p1} [p1, p0, .impl p0 p1] (.impl p0 p1) := by
  rintro ⟨_, hstep⟩
  rcases hstep ⟨0, by decide⟩ with hmem | hax | ⟨j, _, hj, _, _⟩
  · simp [p0, p1] at hmem
  · cases hax
  · exact absurd hj (Nat.not_lt_zero _)

-- Both premise orders for modus ponens (A before A → B, and A → B before A) are valid derivations.
example : IsDerivation {p0, .impl p0 p1} [p0, .impl p0 p1, p1] p1 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl (by simp)
  | 1 => exact Or.inl (by simp)
  | 2 => exact Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp, by simp, rfl⟩)

example : IsDerivation {p0, .impl p0 p1} [.impl p0 p1, p0, p1] p1 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl (by simp)
  | 1 => exact Or.inl (by simp)
  | 2 => exact Or.inr (Or.inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by simp, by simp, rfl⟩)

-- Every modus ponens step in a derivation necessarily uses two distinct indices (j ≠ k).
private theorem ne_impl_left : ∀ a b : PForm, a ≠ .impl a b
  | .impl a₁ a₂, b, h => by
    injection h with h₁ _
    exact ne_impl_left a₁ a₂ h₁

example {s : List PForm} {i j k : Fin s.length}
    (heq : s[k] = .impl s[j] s[i]) : j ≠ k := by
  rintro rfl
  exact ne_impl_left s[j] s[i] heq

-- Explicit 5-line finite-sequence derivation of p0 → p0 from ∅.
example : IsDerivation ∅
    [ .impl p0 (.impl p0 p0),
      .impl (.impl p0 (.impl p0 p0))
        (.impl (.impl p0 (.impl (.impl p0 p0) p0)) (.impl p0 p0)),
      .impl (.impl p0 (.impl (.impl p0 p0) p0)) (.impl p0 p0),
      .impl p0 (.impl (.impl p0 p0) p0),
      .impl p0 p0 ]
    (.impl p0 p0) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact Or.inr (Or.inl (.min1 p0 p0))
  | 1 => exact Or.inr (Or.inl (.min2 p0 (.impl p0 p0) p0))
  | 2 => exact Or.inr (Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by simp, by simp, rfl⟩)
  | 3 => exact Or.inr (Or.inl (.min1 p0 (.impl p0 p0)))
  | 4 => exact Or.inr (Or.inr ⟨⟨3, by decide⟩, ⟨2, by decide⟩, by simp, by simp, rfl⟩)

-- Equivalence with finite-sequence derivations, empty premises, and deduction metatheorem.
example : ∃ s, IsDerivation ∅ s (.impl p0 p0) :=
  (derives_iff_exists_isDerivation ∅ (.impl p0 p0)).mp (Derives.imp_self ∅ p0)

example (a b : PForm) : Derives {a} b ↔ IsTheorem (.impl a b) := by
  simpa [IsTheorem] using (Derives.deduction (Γ := ∅) (a := a) (b := b))

-- Integration check with MathlibExt.Logic.FormalInconsistency.paraconsistent_iff_not_explosive.
example : MathlibExt.Logic.FormalInconsistency.Paraconsistent Derives PForm.neg ↔
    ¬ ∀ Γ : Set PForm, MathlibExt.Logic.FormalInconsistency.ExplosiveTheory Derives PForm.neg Γ :=
  MathlibExt.Logic.FormalInconsistency.paraconsistent_iff_not_explosive Derives PForm.neg
    (fun _ _ h => Derives.hyp h)
    (fun _ _ _ _ ha hb => Derives.cut ha hb)

end MathlibExt.Logic.Cmin.Tests
