/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.UnitPairs

/-!
# Transporting identities of operations

Operations are represented by a function on source sections and a natural map on target sections
agreeing on the unit. An equality of the source functions gives an equality of the target maps.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage
open SheafOfModules.InverseImage
variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {X Y P P₁ P₂ P₃ : Sheaf J (Type 1)} {X' Y' Q Q₁ Q₂ Q₃ : Sheaf K (Type 1)}

/-- A target operation with a source formula for its values on presented sections. -/
structure Word (c : UnitPair F X X') (t : UnitPair F Y Y') where
  /-- The operation on original sections. -/
  src : ∀ U, X.obj.obj U → Y.obj.obj U
  /-- The natural operation on target sections. -/
  tgt : X' ⟶ Y'
  /-- On original sections the two operations commute with the carrier units. -/
  fac : ∀ U x, tgt.hom.app (F.op.obj U) (c.unit.hom.app U x) = t.unit.hom.app U (src U x)

namespace Word
variable {c : UnitPair F X X'} {t : UnitPair F Y Y'} {p : UnitPair F P Q}
  {p₁ : UnitPair F P₁ Q₁} {p₂ : UnitPair F P₂ Q₂} {p₃ : UnitPair F P₃ Q₃}

/-- The identity operation on a presented carrier. -/
def var (c : UnitPair F X X') : Word c c := ⟨fun _ x => x, 𝟙 _, fun _ _ => rfl⟩

/-- Substitute an operation into a unary operation. -/
def comp (g : Word p t) (f : Word c p) : Word c t :=
  ⟨fun U x => g.src U (f.src U x), f.tgt ≫ g.tgt, fun U x =>
    (congrArg (g.tgt.hom.app _) (f.fac U x)).trans (g.fac U _)⟩

/-- Operations with equal values on every source section have equal target maps. -/
theorem eq_tgt (a b : Word c t) (h : ∀ U x, a.src U x = b.src U x) : a.tgt = b.tgt :=
  c.hom_ext _ _ fun U x => (a.fac U x).trans ((congrArg (t.unit.hom.app U) (h U x)).trans
      (b.fac U x).symm)

/-- A source identity between operations holds on every section of their target carriers. -/
theorem evalEq (a b : Word c t) (h : ∀ U x, a.src U x = b.src U x) (V : Dᵒᵖ)
    (x : X'.obj.obj V) : a.tgt.hom.app V x = b.tgt.hom.app V x :=
  congrArg (fun f : X' ⟶ Y' => f.hom.app V x) (a.eq_tgt b h)

variable [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- Pair the outputs of two operations on the same inputs. -/
def pair (a : Word c p₁) (b : Word c p₂) : Word c (p₁.prod p₂) :=
  ⟨fun U x => (a.src U x, b.src U x), lift a.tgt b.tgt, fun U x => Prod.ext (a.fac U x) (b.fac U x)⟩

/-- The first projection from a product of presentations. -/
def fst (p₁ : UnitPair F P₁ Q₁) (p₂ : UnitPair F P₂ Q₂) : Word (p₁.prod p₂) p₁ :=
  ⟨fun _ x => x.1, CartesianMonoidalCategory.fst _ _, fun _ _ => rfl⟩

/-- The second projection from a product of presentations. -/
def snd (p₁ : UnitPair F P₁ Q₁) (p₂ : UnitPair F P₂ Q₂) : Word (p₁.prod p₂) p₂ :=
  ⟨fun _ x => x.2, CartesianMonoidalCategory.snd _ _, fun _ _ => rfl⟩

/-- Substitute two operations into a binary operation. -/
def binary (op : Word (p₁.prod p₂) t) (a : Word c p₁) (b : Word c p₂) : Word c t :=
  op.comp (a.pair b)

end Word
end SheafOfModules.InverseImage
