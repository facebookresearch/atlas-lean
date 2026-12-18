/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LinearLogic.CLL.SecondOrder

/-!
# Tests for second-order propositions of classical linear logic

- **Fixtures.** Four equations computed by `decide`: the dual of a universal proposition,
  substitution into a dual variable, impredicative instantiation, and substitution under a binder
  without capture.
- **Laws on instances.** Duality, lifting, substitution and occurrence on concrete propositions,
  computed by `decide`; and the one-way law for "why not" propositions.
- **The embedding.** `ofCLL` on concrete cslib propositions, its commutation with cslib duality,
  and membership in the variable-free fragment.
- **Statement pins** for every theorem of `CSLibExt.Logics.LinearLogic.CLL.SecondOrder`.

Tests that go through a theorem of the module are proved by applying it; every other fact is
proved by computation.
-/

@[expose] public section

namespace Cslib.Logic.CLL.SecondOrderTests

open Cslib.Logic.CLL.SecondOrder
open Cslib.Logic.CLL.SecondOrder.SOProposition

/-- Second-order propositions over natural-number atoms. -/
abbrev P := SOProposition ℕ

/-! ### Fixtures -/

/-- The dual of `∀X.(X ⊗ X⊥)` is `∃X.(X⊥ ⅋ X)`. -/
theorem dual_all_fixture :
    (all (tensor (tvar 0) (tvarDual 0)) : P).dual = ex (parr (tvarDual 0) (tvar 0)) := by
  decide

/-- Substituting `A` for `X` turns `X⊥` into `A⊥`, here for `A = a₁ ⊗ Y`. -/
theorem subst_tvarDual_fixture :
    (tvarDual 0 : P).subst (tensor (atom 1) (tvar 2)) = parr (atomDual 1) (tvarDual 2) := by
  decide

/-- Impredicative instantiation: the body `∀Y.(Y ⊗ X)` at `X := ∀Z.Z` is `∀Y.(Y ⊗ ∀Z.Z)`. -/
theorem subst_impredicative_fixture :
    (all (tensor (tvar 0) (tvar 1)) : P).subst (all (tvar 0)) =
      all (tensor (tvar 0) (all (tvar 0))) := by
  decide

/-- No capture: the body `∀Y.X` at `X := W`, for a free `W`, is `∀Y.W`. Outside the binder `W`
has index `0`, under it index `1`, so the bound `Y` (index `0`) does not capture it. -/
theorem subst_no_capture_fixture :
    (all (tvar 1) : P).subst (tvar 0) = all (tvar 1) := by
  decide

/-! ### Laws on instances -/

/-- Duality is an involution, on an instance with a quantifier and an exponential. -/
example : (ex (tensor (tvar 0) (bang (atomDual 3))) : P).dual.dual =
    ex (tensor (tvar 0) (bang (atomDual 3))) := by
  decide

/-- Duality preserves substitution, on an instance: `(X ⊗ ʔX⊥){A/X}⊥ = (X ⊗ ʔX⊥)⊥{A/X}` for
`A = a₂ ⊕ Y`. -/
example : ((tensor (tvar 0) (quest (tvarDual 0)) : P).subst (oplus (atom 2) (tvar 1))).dual =
    (tensor (tvar 0) (quest (tvarDual 0)) : P).dual.subst (oplus (atom 2) (tvar 1)) := by
  decide

/-- Lifting skips bound variables: under `∀`, index `0` stays and the free index `1` moves. -/
example : (all (tensor (tvar 0) (tvar 1)) : P).liftAt 0 = all (tensor (tvar 0) (tvar 2)) := by
  decide

/-- Substituting at the cutoff of a lift undoes it, on an instance. -/
example : ((all (tensor (tvar 0) (tvar 3)) : P).liftAt 1).substAt 1 (atom 7) =
    all (tensor (tvar 0) (tvar 3)) := by
  decide

/-- Two lifts commute, on an instance. -/
example : ((.with (tvar 1) (tvarDual 4) : P).liftAt 3).liftAt 1 =
    ((.with (tvar 1) (tvarDual 4) : P).liftAt 1).liftAt 4 := by
  decide

/-- Two substitutions commute, on an instance with a binder. -/
example : ((ex (tensor (tvar 1) (tvar 2)) : P).subst (tvar 3)).substAt 1 (bang one) =
    ((ex (tensor (tvar 1) (tvar 2)) : P).substAt 2 ((bang one).liftAt 0)).subst
      ((tvar 3 : P).substAt 1 (bang one)) := by
  decide

/-- Occurrence counts depth: under a binder the variable at depth `0` has index `1`. -/
example : (all (tvar 1) : P).occursFree 0 = true ∧ (all (tvar 0) : P).occursFree 0 = false := by
  decide

/-- A lift at cutoff `0`, directly: `∀Z.Z` has no free variable. -/
example : (all (tvar 0) : P) ∈ Set.range (liftAt 0) :=
  ⟨all (tvar 0), by decide⟩

/-- A free variable at depth `0` is not a lift at cutoff `0`, through `mem_range_liftAt_iff`. -/
example : (tvar 0 : P) ∉ Set.range (liftAt 0) := fun h =>
  absurd (mem_range_liftAt_iff.mp h) (by decide)

/-- "Why not" propositions are kept by substitution, but not reflected: substituting `ʔ1` for a
variable makes one. -/
example : (tvar 0 : P).isQuest = false ∧ ((tvar 0 : P).substAt 0 (quest one)).isQuest = true ∧
    ((quest (tvar 0) : P).substAt 0 (atom 5)).isQuest = true := by
  decide

/-! ### The embedding -/

/-- `ofCLL` sends each cslib connective to the connective of the same name. -/
example : ofCLL (.bang (.tensor (.atom 1) .one) : Cslib.Logic.CLL.Proposition ℕ) =
    (bang (tensor (atom 1) one) : P) := by
  decide

/-- `ofCLL` commutes with cslib duality, on an instance with both exponentials. -/
example : ofCLL (.tensor (.atom 1) (.quest .bot) : Cslib.Logic.CLL.Proposition ℕ).dual =
    (ofCLL (.tensor (.atom 1) (.quest .bot) : Cslib.Logic.CLL.Proposition ℕ)).dual := by
  decide

/-- An embedded proposition has no variables or quantifiers. -/
example : (ofCLL (.parr (.atom 1) (.bang .top) : Cslib.Logic.CLL.Proposition ℕ)).IsCLL := by
  simp [ofCLL, IsCLL]

/-- A quantified proposition is not in the image of the embedding. -/
example : ¬ (all (tvar 0) : P).IsCLL := by
  simp [IsCLL]

/-- Lifting and substitution fix an embedded proposition, on an instance. -/
example : (ofCLL (.oplus (.atomDual 2) .zero : Cslib.Logic.CLL.Proposition ℕ)).liftAt 3 =
      ofCLL (.oplus (.atomDual 2) .zero) ∧
    (ofCLL (.oplus (.atomDual 2) .zero : Cslib.Logic.CLL.Proposition ℕ)).substAt 0 (tvar 4) =
      ofCLL (.oplus (.atomDual 2) .zero) := by
  decide

/-! ### Statement pins -/

/-- Pin: duality is an involution. -/
theorem dual_dual_pin {Atom : Type*} (a : SOProposition Atom) : a.dual.dual = a :=
  dual_dual a

/-- Pin: duality is injective. -/
theorem dual_inj_pin {Atom : Type*} (a b : SOProposition Atom) : a.dual = b.dual ↔ a = b :=
  dual_inj a b

/-- Pin: lifting commutes with duality. -/
theorem liftAt_dual_pin {Atom : Type*} (c : ℕ) (b : SOProposition Atom) :
    b.dual.liftAt c = (b.liftAt c).dual :=
  liftAt_dual c b

/-- Pin: duality preserves substitution. -/
theorem substAt_dual_pin {Atom : Type*} (c : ℕ) (b A : SOProposition Atom) :
    (b.substAt c A).dual = b.dual.substAt c A :=
  substAt_dual c b A

/-- Pin: substituting at the cutoff of a lift undoes the lift. -/
theorem substAt_liftAt_pin {Atom : Type*} (c : ℕ) (A b : SOProposition Atom) :
    (b.liftAt c).substAt c A = b :=
  substAt_liftAt c A b

/-- Pin: for `c ≤ d`, lifting at `d` and then at `c` equals lifting at `c` and then at
`d + 1`. -/
theorem liftAt_liftAt_of_le_pin {Atom : Type*} {c d : ℕ} (h : c ≤ d) (b : SOProposition Atom) :
    (b.liftAt d).liftAt c = (b.liftAt c).liftAt (d + 1) :=
  liftAt_liftAt_of_le h b

/-- Pin: for `c ≤ d`, substituting `A` at `d` and then lifting at `c` equals lifting the
body at `c` and substituting `A.liftAt c` at `d + 1`. -/
theorem liftAt_substAt_of_le_pin {Atom : Type*} {c d : ℕ} (h : c ≤ d)
    (b A : SOProposition Atom) :
    (b.substAt d A).liftAt c = (b.liftAt c).substAt (d + 1) (A.liftAt c) :=
  liftAt_substAt_of_le h b A

/-- Pin: for `d ≤ c`, lifting the body at `c + 1` and then substituting `A.liftAt c` at
`d` equals substituting `A` at `d` and then lifting at `c`. -/
theorem substAt_liftAt_of_le_pin {Atom : Type*} {c d : ℕ} (h : d ≤ c)
    (b A : SOProposition Atom) :
    (b.liftAt (c + 1)).substAt d (A.liftAt c) = (b.substAt d A).liftAt c :=
  substAt_liftAt_of_le h b A

/-- Pin: for `d ≤ c`, substituting `a` at `d` and then `A` at `c` equals substituting
`A.liftAt d` at `c + 1`, then `a.substAt c A` at `d`. -/
theorem substAt_substAt_of_le_pin {Atom : Type*} {c d : ℕ} (h : d ≤ c)
    (b a A : SOProposition Atom) :
    (b.substAt d a).substAt c A = (b.substAt (c + 1) (A.liftAt d)).substAt d (a.substAt c A) :=
  substAt_substAt_of_le h b a A

/-- Pin: the lifts at cutoff `c` are the propositions where depth `c` does not occur. -/
theorem mem_range_liftAt_iff_pin {Atom : Type*} {c : ℕ} {b : SOProposition Atom} :
    b ∈ Set.range (liftAt c) ↔ b.occursFree c = false :=
  mem_range_liftAt_iff

/-- Pin: the embedding commutes with duality. -/
theorem ofCLL_dual_pin {Atom : Type*} (a : Cslib.Logic.CLL.Proposition Atom) :
    ofCLL a.dual = (ofCLL a).dual :=
  ofCLL_dual a

/-- Pin: the embedding is injective. -/
theorem ofCLL_injective_pin {Atom : Type*} : Function.Injective (ofCLL (Atom := Atom)) :=
  ofCLL_injective

/-- Pin: the image of the embedding. -/
theorem isCLL_iff_pin {Atom : Type*} {b : SOProposition Atom} : b.IsCLL ↔ ∃ a, ofCLL a = b :=
  isCLL_iff

/-- Pin: lifting fixes embedded propositions. -/
theorem liftAt_ofCLL_pin {Atom : Type*} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom) :
    (ofCLL a).liftAt c = ofCLL a :=
  liftAt_ofCLL c a

/-- Pin: substitution fixes embedded propositions. -/
theorem substAt_ofCLL_pin {Atom : Type*} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom)
    (A : SOProposition Atom) : (ofCLL a).substAt c A = ofCLL a :=
  substAt_ofCLL c a A

/-- Pin: lifting preserves and reflects "why not" propositions. -/
theorem isQuest_liftAt_pin {Atom : Type*} (c : ℕ) (b : SOProposition Atom) :
    (b.liftAt c).isQuest = b.isQuest :=
  isQuest_liftAt c b

/-- Pin: substitution preserves "why not" propositions. -/
theorem isQuest_substAt_pin {Atom : Type*} {b : SOProposition Atom} (h : b.isQuest = true)
    (c : ℕ) (A : SOProposition Atom) : (b.substAt c A).isQuest = true :=
  isQuest_substAt h c A

end Cslib.Logic.CLL.SecondOrderTests
