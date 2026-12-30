/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra

/-!
# Weak and strong satisfiability coincide under collapse

This module proves `satWeak_eq_satStrong_of_closedUnderCollapse`: weak and strong
satisfiability coincide on every class of partial Boolean structures that is closed under
collapse and omits the trivial structure, by way of the fact that morphisms commute with
meaningful substitution.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, LICS 2026, LIPIcs 380, 37:1–37:25, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1,
Definitions 2.3, 2.4 and 3.2 and Proposition 3.3.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

open MathlibExt.QuantumInformation.PartialBooleanAlgebra

universe u

/-- **Morphisms commute with meaningful substitution.** If `f` is a morphism from `P` to `Q`
and `φ` evaluates to `some a` under `α` in `P`, then `φ` evaluates to `some (f a)` under
`f ∘ α` in `Q`. -/
private theorem eval_hom_comp {A B : Type u} {P : PartialBooleanStructure A}
    {Q : PartialBooleanStructure B} {f : A → B} (h : P.IsHom Q f) (α : ℕ → A)
    (φ : PBAFormula) :
    ∀ (a : A), P.eval α φ = some a → Q.eval (f ∘ α) φ = some (f a) := by
  induction φ with
  | var i =>
    intro a ha
    simp only [PartialBooleanStructure.eval, Function.comp_apply] at ha ⊢
    obtain rfl : α i = a := Option.some_inj.mp ha
    rfl
  | top =>
    intro a ha
    simp only [PartialBooleanStructure.eval] at ha ⊢
    obtain rfl : P.one = a := Option.some_inj.mp ha
    rw [h.map_one]
  | neg φ ih =>
    intro a ha
    simp only [PartialBooleanStructure.eval] at ha ⊢
    rw [Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    rw [ih _ ha₀, Option.map_some, h.map_neg]
  | or φ ψ ih1 ih2 =>
    intro a ha
    simp only [PartialBooleanStructure.eval, Option.bind_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, b₀, hb₀, hdite⟩ := ha
    have hcom : P.commeas a₀ b₀ := by
      by_contra hnc
      rw [dite_eq_right hnc] at hdite
      cases hdite
    rw [dite_eq_left hcom] at hdite
    obtain rfl : P.join a₀ b₀ hcom = a := Option.some_inj.mp hdite
    simp only [PartialBooleanStructure.eval, ih1 _ ha₀, ih2 _ hb₀, Option.bind_some,
      dite_eq_left (h.map_commeas hcom)] at ⊢
    exact congrArg _ (h.map_join _ _ _).symm
  | and φ ψ ih1 ih2 =>
    intro a ha
    simp only [PartialBooleanStructure.eval, Option.bind_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, b₀, hb₀, hdite⟩ := ha
    have hcom : P.commeas a₀ b₀ := by
      by_contra hnc
      rw [dite_eq_right hnc] at hdite
      cases hdite
    rw [dite_eq_left hcom] at hdite
    obtain rfl : P.meet a₀ b₀ hcom = a := Option.some_inj.mp hdite
    simp only [PartialBooleanStructure.eval, ih1 _ ha₀, ih2 _ hb₀, Option.bind_some,
      dite_eq_left (h.map_commeas hcom)] at ⊢
    exact congrArg _ (h.map_meet _ _ _).symm

/-- **Weak and strong satisfiability coincide under collapse.** If a class of partial Boolean
structures is closed under collapse and every member has distinct zero and one, its weakly and
strongly satisfiable propositional formulas form the same set. Dawar and Shah state Proposition 3.3
for isomorphism-closed classes of partial Boolean algebras; the general statement for arbitrary
classes of partial Boolean structures containing a representative of each required collapse
quotient (without assuming `IsPartialBooleanAlgebra`) is derived here.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, LICS 2026, LIPIcs 380, 37:1–37:25, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1,
Definitions 2.3, 2.4 and 3.2 and Proposition 3.3. -/
public theorem satWeak_eq_satStrong_of_closedUnderCollapse
    (C : Set (Σ A : Type u, PartialBooleanStructure A))
    (hcol : ClosedUnderCollapse C)
    (hnt : ∀ X ∈ C, X.2.zero ≠ X.2.one) :
    satWeak C = satStrong C := by
  apply Set.eq_of_subset_of_subset
  · intro φ hφ
    simp only [satWeak, Set.mem_ofPred_eq, PartialBooleanStructure.WeaklySatisfies] at hφ
    obtain ⟨X, hXmem, α, a, hα, hane⟩ := hφ
    obtain ⟨Y, hYmem, υ, hquot⟩ := hcol X hXmem a hane
    obtain ⟨-, hhom, hresp, -⟩ := hquot
    have hυa : υ a = Y.2.one := by
      have h1 := hresp a X.2.one ⟨rfl, rfl⟩
      rwa [hhom.map_one] at h1
    have heval := eval_hom_comp hhom α φ a hα
    rw [hυa] at heval
    exact ⟨Y, hYmem, υ ∘ α, heval⟩
  · intro φ hφ
    simp only [satWeak, satStrong, Set.mem_ofPred_eq,
      PartialBooleanStructure.StronglySatisfies, PartialBooleanStructure.WeaklySatisfies] at hφ ⊢
    obtain ⟨X, hXmem, α, hα⟩ := hφ
    exact ⟨X, hXmem, α, X.2.one, hα, Ne.symm (hnt X hXmem)⟩

end MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse
