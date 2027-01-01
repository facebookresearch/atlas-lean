/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSource.CochainBraiding
import Mathlib.Tactic.Ring

/-!
# Homogeneous tensors in module-valued cochain complexes

For cochain complexes over a commutative ring, homogeneous elements carry their integer degrees.
Their pure tensors respect cochain maps, associators and unitors. Braiding elements of degrees
`p` and `q` introduces the sign `(-1)^(p*q)`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.HomogeneousTensor

open _root_.CategoryTheory MonoidalCategory HomologicalComplex
open MathlibExt.DGSource

universe u
variable {k : Type u} [CommRing k]

variable {X Y Z W : CochainComplex (ModuleCat.{u} k) ℤ}

/-- A homogeneous element of a cochain complex together with its degree. -/
abbrev Elem (X : CochainComplex (ModuleCat.{u} k) ℤ) := Σ i, (X.X i : Type u)

/-- Evaluate a cochain map in the degree of a homogeneous element. -/
def act (f : X ⟶ Y) (x : Elem X) : Elem Y := ⟨x.1, f.f x.1 x.2⟩

/-- The pure tensor of two homogeneous elements, in the sum of their degrees. -/
def pair (x : Elem X) (y : Elem Y) : Elem (X ⊗ Y) :=
  ⟨x.1 + y.1, (ιTensorObj X Y x.1 y.1 _ rfl).hom (x.2 ⊗ₜ[k] y.2)⟩

/-- The element `1` of the tensor unit, in degree zero. -/
def unitElem : Elem (𝟙_ (CochainComplex (ModuleCat.{u} k) ℤ)) :=
  ⟨0, (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv 1⟩

/-- Multiply by `(-1)^i` without changing the degree of the element. -/
def sign (i : ℤ) (x : Elem X) : Elem X := ⟨x.1, i.negOnePow • x.2⟩

/-- If the degrees of `x` and `y` sum to `i`, their pair is the pure tensor in degree `i`. -/
lemma pair_at (x : Elem X) (y : Elem Y) {i : ℤ} (h : x.1 + y.1 = i) :
    pair x y = ⟨i, (ιTensorObj X Y x.1 y.1 i h).hom (x.2 ⊗ₜ[k] y.2)⟩ := by subst i; rfl

/-- The tensor product of two cochain maps acts separately on the factors of a pure tensor. -/
lemma act_pair (f : X ⟶ Z) (g : Y ⟶ W) (x : Elem X) (y : Elem Y) :
    act (f ⊗ₘ g) (pair x y) = pair (act f x) (act g y) :=
  congrArg (Sigma.mk (β := fun i => ↥((Z ⊗ W).X i)) _)
    (ι_tensorHom_apply f g _ _ _ rfl x.2 y.2)

/-- The inverse associator changes the bracketing of three homogeneous factors. -/
lemma act_associator_inv (x : Elem X) (y : Elem Y) (z : Elem Z) :
    act (α_ X Y Z).inv (pair x (pair y z)) = pair (pair x y) z := by
  rw [pair_at (pair x y) z (show (pair x y).1 + z.1 = x.1 + (y.1 + z.1) from add_assoc ..)]
  apply congrArg (Sigma.mk (β := fun i => ↥(((X ⊗ Y) ⊗ Z).X i)) _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_ι_associator_inv X Y Z x.1 y.1 z.1 _ _ _ rfl rfl (add_assoc ..) rfl))
    (x.2 ⊗ₜ[k] (y.2 ⊗ₜ[k] z.2))

/-- The inverse left unitor inserts the degree-zero unit on the left. -/
lemma act_leftUnitor_inv (x : Elem X) : act (λ_ X).inv x = pair (unitElem (k := k)) x := by
  rw [pair_at _ x (zero_add x.1)]
  simp only [act, unitElem, leftUnitor_inv_f, leftUnitor'_inv, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  rfl

/-- The inverse right unitor inserts the degree-zero unit on the right. -/
lemma act_rightUnitor_inv (x : Elem X) : act (ρ_ X).inv x = pair x (unitElem (k := k)) := by
  rw [pair_at x _ (add_zero x.1)]
  simp only [act, unitElem, rightUnitor_inv_f, rightUnitor'_inv, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rfl

/-- Exchanging two homogeneous factors multiplies their tensor by the Koszul sign. -/
lemma act_braiding (x : Elem X) (y : Elem Y) :
    act (β_ X Y).hom (pair x y) = sign (x.1 * y.1) (pair y x) := by
  rw [pair_at y x (add_comm y.1 x.1)]
  have h := ι_koszulBraidingHom (ModuleCat.{u} k) X Y x.1 y.1 _ rfl
  rw [koszulBraidingSummand_def] at h
  rw [braiding_eq_koszulBraiding, koszulBraiding_hom]
  apply congrArg (Sigma.mk (β := fun i => ↥((Y ⊗ X).X i)) _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (x.2 ⊗ₜ[k] y.2)

/-- Evaluating a composite is successive evaluation of its factors. -/
lemma act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Elem X) :
    act (f ≫ g) x = act g (act f x) := rfl

/-- The identity cochain map fixes every homogeneous element. -/
lemma act_id (x : Elem X) : act (𝟙 X) x = x := rfl

/-- Transporting the second factor of a pure tensor transports the tensor. -/
lemma act_eqToHom_pair (e : Y = Z) (x : Elem X) (y : Elem Y) :
    act (eqToHom (congrArg (X ⊗ ·) e)) (pair x y) = pair x (act (eqToHom e) y) := by
  subst Z; rfl

/-- Cochain maps preserve multiplication by a parity sign. -/
lemma act_sign (f : X ⟶ Y) (i : ℤ) (x : Elem X) :
    act f (sign i x) = sign i (act f x) :=
  congrArg (Sigma.mk (β := fun i => ↥(Y.X i)) x.1) (map_zsmul_unit _ _ _)

/-- The sign of exponent zero fixes each element. -/
lemma sign_zero (x : Elem X) : sign 0 x = x := by simp [sign]

/-- Successive signs add their exponents. -/
lemma sign_add (a b : ℤ) (x : Elem X) :
    sign a (sign b x) = sign (a + b) x := by
  rw [show sign a (sign b x) = ⟨x.1, a.negOnePow • b.negOnePow • x.2⟩ from rfl]
  exact congrArg (Sigma.mk (β := fun i => ↥(X.X i)) x.1)
    ((smul_smul a.negOnePow b.negOnePow x.2).trans (by rw [Int.negOnePow_add]))

/-- Exponents that differ by an even integer give the same sign on every element. -/
lemma sign_eq_of_eq_add_two_mul (a b m : ℤ) (h : a = b + 2 * m) (x : Elem X) :
    sign a x = sign b x := by
  have e : a.negOnePow = b.negOnePow := (Int.negOnePow_eq_iff a b).mpr ⟨m, by rw [h]; ring⟩
  simp only [sign, e]

/-- Two families of maps agree on a homogeneous element if their values in its degree coincide. -/
def agrees {T : ℤ → ModuleCat.{u} k}
    (F G : ∀ i, X.X i ⟶ T i) (x : Elem X) : Prop := F x.1 x.2 = G x.1 x.2

end MathlibExt.Algebra.Homology.HomogeneousTensor
