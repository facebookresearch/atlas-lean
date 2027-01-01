/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.EffectiveExistentialAtomicity

/-!
# An existential Scott family in the empty language

On a singleton, one true formula per arity suffices. Each has a single witness position.
The code has the arity as its first component and a constant second component.
-/

namespace FirstOrder.Language

private instance singletonStructure : Language.empty.Structure Unit := Language.emptyStructure

private def presentation : Language.empty.ExistentialPresentation where
  functionArity := by
    apply (Computable.const (α := ℕ) (none : Option ℕ)).of_eq
    intro i
    cases h : Encodable.decode₂ (Σ n, Language.empty.Functions n) i with
    | none => rfl
    | some s => exact isEmptyElim s.2
  relationArity := by
    apply (Computable.const (α := ℕ) (none : Option ℕ)).of_eq
    intro i
    cases h : Encodable.decode₂ (Σ n, Language.empty.Relations n) i with
    | none => rfl
    | some s => exact isEmptyElim s.2
  code := ExistentialFormula.syntaxCode
  effective := ⟨id, Computable.id, fun _ => rfl⟩

private def truth (n : ℕ) : Language.empty.ExistentialFormula :=
  ⟨n, 1, ⊤, BoundedFormula.IsQF.top⟩

private theorem scott : IsExistentialScottFamily (Set.range truth) Unit := by
  constructor
  · intro n a
    refine ⟨1, ⊤, BoundedFormula.IsQF.top, ⟨n, rfl⟩, ?_⟩
    exact Formula.realize_iExs.mpr ⟨fun _ => (), Formula.realize_top.mpr trivial⟩
  · intro p _ a b _ _
    exact ⟨Equiv.refl _ _, fun _ => Subsingleton.elim _ _⟩

example : IsEffectivelyExistentiallyAtomic presentation Unit := by
  refine ⟨Set.range truth, ?_, scott⟩
  let k := (presentation.code (truth 0)).unpair.2
  have code (n : ℕ) : presentation.code (truth n) = Nat.pair n k := by
    simp only [k, presentation, truth, ExistentialFormula.syntaxCode, Function.Embedding.coeFn_mk,
      Encodable.encode_sigma_val, Encodable.encode_nat, Nat.unpair_pair]
    rfl
  have h : PrimrecPred fun i : ℕ => i.unpair.2 = k :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const k)
  apply h.computablePred.to_re.of_eq
  intro i
  constructor
  · intro hi
    refine ⟨truth i.unpair.1, ⟨_, rfl⟩, ?_⟩
    rw [code, ← hi, Nat.pair_unpair]
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [code, Nat.unpair_pair]

example : ∃ p ∈ Set.range truth, p.arity = 0 := by
  obtain ⟨m, θ, h, hm, _⟩ := scott.1 0 Fin.elim0
  exact ⟨⟨0, m, θ, h⟩, hm, rfl⟩

private instance boolStructure : Language.empty.Structure Bool := Language.emptyStructure

-- The same family cannot separate a repeated pair from a distinct pair on two elements.
example : ¬ IsExistentialScottFamily (Set.range truth) Bool := by
  intro h
  have he := h.eq_iff_eq (p := truth 2) ⟨2, rfl⟩
    (a := fun _ => false) (b := fun i => i.val == 0)
    (u := fun _ => true) (v := fun _ => true)
    (Formula.realize_top.mpr trivial) (Formula.realize_top.mpr trivial) (0 : Fin 2) (1 : Fin 2)
  exact Bool.noConfusion (he.mp rfl : true = false)

end FirstOrder.Language
