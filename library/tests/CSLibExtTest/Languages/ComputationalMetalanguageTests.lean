/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.ComputationalMetalanguage
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic

/-!
# Tests for the computational metalanguage and its interpretation

The components of `computationalMetalanguage` are the equational theory, the interpretation of
terms and the relation of an equation holding, as its specification states. The interpretations
of `[e]_T` and of `let_T` follow the two clauses of the definition. Over a
signature with one base type, a constant `zero` and a unary symbol `succ`, take the interpretation
in `Type` with the identity monad, `ℕ` for the base type, `0` for `zero` and `Nat.succ` for
`succ`. It sends `let_T x ⇐ [zero(*)]_T in [succ(x)]_T` to `zero` followed by `succ`, and the
instance of rule (T.β) for this term holds in it.
-/

namespace Cslib.Languages.ComputationalMetalanguageTests

open CategoryTheory Limits Cslib.Languages.ComputationalMetalanguage

section General

variable {C : Type*} [Category C] [HasTerminal C] [HasBinaryProducts C] {S : Signature}
  (I : Interpretation S C)

-- The components of `computationalMetalanguage`.
example {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ) :
    (computationalMetalanguage S C).1.eqv e₁ e₂ ↔ Term.Eqv e₁ e₂ :=
  Iff.rfl

example {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e : Term S Γ τ) :
    (computationalMetalanguage S C).1.term I e = I.term e :=
  rfl

example {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ) :
    (computationalMetalanguage S C).1.holds I e₁ e₂ ↔ I.term e₁ = I.term e₂ :=
  Iff.rfl

-- The specification: an equation holds exactly when its sides have the same interpretation.
example {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ) :
    (computationalMetalanguage S C).1.holds I e₁ e₂ ↔ I.term e₁ = I.term e₂ := by
  rw [(computationalMetalanguage S C).2.2.2 I e₁ e₂, (computationalMetalanguage S C).2.2.1 I e₁,
    (computationalMetalanguage S C).2.2.1 I e₂]

-- The interpretation of `[e]_T` is that of `e` followed by the unit.
example {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e : Term S Γ τ) :
    I.term (.ret e) = I.term e ≫ I.monad.η.app _ :=
  rfl

-- The interpretation of `let_T x ⇐ e₁ in e₂` pairs the identity with that of `e₁`, then applies
-- the strength and the extension of the interpretation of `e₂`.
example {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (e₁ : Term S Γ (.T τ₁))
    (e₂ : Term S (τ₁ :: Γ) (.T τ₂)) :
    I.term (.letT e₁ e₂) =
      prod.lift (𝟙 _) (I.term e₁) ≫ I.strength _ _ ≫ I.monad.map (I.term e₂) ≫
        I.monad.μ.app _ :=
  rfl

end General

/-- Function symbols over one base type: a constant `zero` and a unary symbol `succ`. -/
private inductive NatFun : Ty Unit → Ty Unit → Type
  | zero : NatFun .one (.base ())
  | succ : NatFun (.base ()) (.base ())

/-- The signature with one base type and the symbols `zero` and `succ`. -/
private abbrev natSig : Signature := ⟨Unit, NatFun⟩

/-- The interpretation in `Type` with the identity monad and the identity strength: `ℕ` for the
base type, `0` for `zero` and `Nat.succ` for `succ`. -/
private noncomputable def natInterp : Interpretation natSig Type where
  monad := Monad.id Type
  strength A B := 𝟙 (A ⨯ B)
  isStrongMonad := by
    refine ((IsStrongMonad Type).2 (Monad.id Type) (fun A B => 𝟙 (A ⨯ B))).2
      ⟨fun f g => ?_, fun A => ?_, fun A B D => ?_, fun A B => ?_, fun A B => ?_⟩ <;>
      simp [Monad.id]
    · exact (prod.leftUnitor_hom A).symm
    · erw [prod.map_id_id, Category.comp_id]
    · exact prod.map_id_id
  base _ := ℕ
  fn := fun {_ _} f => match f with
    | .zero => TypeCat.ofHom fun _ => (0 : ℕ)
    | .succ => TypeCat.ofHom Nat.succ

/-- `let_T x ⇐ [zero(*)]_T in [succ(x)]_T`, in the empty context. -/
private def oneTerm : Term natSig [] (.T (.base ())) :=
  .letT (.ret (.app NatFun.zero .star)) (.ret (.app NatFun.succ (.var .zero)))

/-- The term denotes `zero` followed by `succ`. -/
private theorem term_oneTerm : natInterp.term oneTerm =
    terminal.from _ ≫ natInterp.fn NatFun.zero ≫ natInterp.fn NatFun.succ := by
  simp only [oneTerm, Interpretation.term]
  show prod.lift (𝟙 _) ((terminal.from _ ≫ natInterp.fn NatFun.zero) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      ((prod.snd ≫ natInterp.fn NatFun.succ) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id, Category.id_comp, prod.lift_snd_assoc]
  exact Category.assoc _ _ _

-- The instance of rule (T.β) for this term is derivable in the equational theory.
example : Term.Eqv oneTerm (.ret (.app NatFun.succ (.app NatFun.zero .star))) :=
  Term.Eqv.T_beta _ _

-- The instance of rule (T.β) for this term holds in the interpretation.
example : (computationalMetalanguage natSig Type).1.holds natInterp oneTerm
    (.ret (.app NatFun.succ (.app NatFun.zero .star))) := by
  change natInterp.term _ = natInterp.term _
  rw [term_oneTerm]
  simp only [Interpretation.term]
  show _ = ((terminal.from _ ≫ natInterp.fn NatFun.zero) ≫ natInterp.fn NatFun.succ) ≫ 𝟙 _
  simp only [Category.comp_id]
  exact (Category.assoc _ _ _).symm

end Cslib.Languages.ComputationalMetalanguageTests
