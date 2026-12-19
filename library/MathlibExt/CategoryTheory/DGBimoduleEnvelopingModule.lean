/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
import MathlibExt.CategoryTheory.DGSource.DGTensorProduct

/-!
# Uncurrying a DG bimodule

The map on Hom complexes evaluates the first action at the source of the second arrow,
then composes with the second action. Graded naturality gives exactly the interchange sign
in composition over the opposite enveloping category.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite HomologicalComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels

universe u

namespace WantedExt.AlgebraicGeometry.DGBimoduleEnvelopingModelsWanted

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [CommRing k] {C D : DGCat k}

private abbrev indexLeft (X : (enveloping C D)ᵒᵖ) : C := X.unop.1.unop
private abbrev indexRight (X : (enveloping C D)ᵒᵖ) : Dᵒᵖ := op X.unop.2

private def componentMap (F G : RightModule k D) (y : Dᵒᵖ) :
    dgHomComplex k F G ⟶
      dgHomComplex k (F.toEnrichedFunctor.obj y) (G.toEnrichedFunctor.obj y) where
  f n := ModuleCat.ofHom (DGFunctor.dgApp k n y)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun t ↦ (DGFunctor.dgApp_dgDifferential k t y).symm

private abbrev value (M : Bimodule k C D) (X : (enveloping C D)ᵒᵖ) : Cochains k :=
  (M.toEnrichedFunctor.obj (indexLeft X)).toEnrichedFunctor.obj (indexRight X)

private def action (M : Bimodule k C D) (X Y : (enveloping C D)ᵒᵖ) :
    dgHomComplex k X Y ⟶ dgHomComplex k (value M X) (value M Y) :=
  let F := M.toEnrichedFunctor.obj (indexLeft X)
  let G := M.toEnrichedFunctor.obj (indexLeft Y)
  HomologicalComplex.tensorHom (M.toEnrichedFunctor.map (indexLeft X) (indexLeft Y) ≫
    componentMap (D := D) F G (indexRight X))
    (G.toEnrichedFunctor.map (indexRight X) (indexRight Y)) ≫
      eComp (Cochains k) (value M X) (G.toEnrichedFunctor.obj (indexRight X)) (value M Y)

private theorem action_tensor (M : Bimodule k C D) {x x' : C} {y y' : Dᵒᵖ} {p q r : ℤ}
    (a : DGHom k p x x') (b : DGHom k q y y') (h : p + q = r) :
    ((action M (moduleIndex C D x y) (moduleIndex C D x' y')).f r).hom
        (tensorArrow (C := C) (D := D) a b h) =
      dgComp k (DGFunctor.dgApp k p y (M.toEnrichedFunctor.dgMap p a))
        ((M.toEnrichedFunctor.obj x').toEnrichedFunctor.dgMap q b) h := by
  simp only [EnrichedFunctor.dgMap_apply]
  rw [← dgCompMap_tmul, dgCompMap_def]
  let F := M.toEnrichedFunctor.obj x
  let G := M.toEnrichedFunctor.obj x'
  exact congrArg (fun z ↦ ((eComp (Cochains k) (F.toEnrichedFunctor.obj y)
    (G.toEnrichedFunctor.obj y) (G.toEnrichedFunctor.obj y')).f r).hom z)
    (ι_tensorHom_apply (M.toEnrichedFunctor.map x x' ≫ componentMap (D := D) F G y)
      (G.toEnrichedFunctor.map y y') p q r h a b)

private abbrev rawArrow {x x' : C} {y y' : Dᵒᵖ} {p q r : ℤ}
    (a : DGHom k p x x') (b : DGHom k q y y') (h : p + q = r) :=
  dgTensorHom k (X := (op x', y'.unop)) (Y := (op x, y.unop)) a b h

private theorem tensorArrow_eq_raw {x x' : C} {y y' : Dᵒᵖ} {p q r : ℤ}
    (a : DGHom k p x x') (b : DGHom k q y y') (h : p + q = r) :
    tensorArrow (C := C) (D := D) a b h = rawArrow (C := C) (D := D) a b h :=
  (dgTensorHom_def k (X := (op x', y'.unop)) (Y := (op x, y.unop)) a b h).symm

private theorem tensor_smul_left {A B : Type u} [DGCategory k A] [DGCategory k B]
    {X Y : A × B} {p q r : ℤ} (s : ℤˣ) (a : DGHom k p X.1 Y.1) (b : DGHom k q X.2 Y.2)
    (h : p + q = r) : dgTensorHom k (X := X) (Y := Y) (s • a) b h =
      s • dgTensorHom k (X := X) (Y := Y) a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  exact smul_dgTensorHom (X := X) (Y := Y) _ a b h

private theorem tensor_smul_right {A B : Type u} [DGCategory k A] [DGCategory k B]
    {X Y : A × B} {p q r : ℤ} (s : ℤˣ) (a : DGHom k p X.1 Y.1) (b : DGHom k q X.2 Y.2)
    (h : p + q = r) : dgTensorHom k (X := X) (Y := Y) a (s • b) h =
      s • dgTensorHom k (X := X) (Y := Y) a b h := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  exact dgTensorHom_smul (X := X) (Y := Y) _ a b h

private theorem comp_tensor {x x' x'' : C} {y y' y'' : Dᵒᵖ} {p q p' q' r s t : ℤ}
    (a : DGHom k p x x') (b : DGHom k q y y') (a' : DGHom k p' x' x'')
    (b' : DGHom k q' y' y'') (h : p + q = r) (h' : p' + q' = s) (ht : r + s = t) :
    dgComp k (tensorArrow (C := C) (D := D) a b h) (tensorArrow a' b' h') ht =
      (q * p').negOnePow • tensorArrow (dgComp k a a' (add_comm _ _))
        (dgComp k b b' (add_comm _ _)) (by omega) := by
  subst r s
  simp only [tensorArrow_eq_raw]
  change dgComp (C := (Cᵒᵖ × D)ᵒᵖ) k (X := op (op x, y.unop))
      (Y := op (op x', y'.unop)) (Z := op (op x'', y''.unop))
      (rawArrow (C := C) (D := D) a b rfl) (rawArrow (C := C) (D := D) a' b' rfl) ht =
    (q * p').negOnePow • rawArrow (C := C) (D := D) (dgComp k a a' (add_comm p p'))
      (dgComp k b b' (add_comm q q')) (by omega : (p' + p) + (q' + q) = t)
  have signs : (((p + q) * (p' + q') + (q' * p) + (p' * p))).negOnePow =
      (q * p' + q * q').negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨p * p' + p * q', by ring⟩
  rcases y with ⟨y⟩
  rcases y' with ⟨y'⟩
  rcases y'' with ⟨y''⟩
  simp only [rawArrow, dgComp_op, dgComp_dgTensorHom]
  rw [tensor_smul_left (X := (op x'', y'')) (Y := (op x, y))]
  erw [dgComp_op (C := D.carrier) k (X := y) (Y := y') (Z := y'') b b' (add_comm q q')]
  rw [tensor_smul_right (X := (op x'', y'')) (Y := (op x, y))]
  simp only [smul_smul, ← Int.negOnePow_add, ← add_assoc, signs]

private theorem action_comp_tensor (M : Bimodule k C D) {x x' x'' : C} {y y' y'' : Dᵒᵖ}
    {p q p' q' r s t : ℤ} (a : DGHom k p x x') (b : DGHom k q y y')
    (a' : DGHom k p' x' x'') (b' : DGHom k q' y' y'')
    (h : p + q = r) (h' : p' + q' = s) (ht : r + s = t) :
    ((action M (moduleIndex C D x y) (moduleIndex C D x'' y'')).f t).hom
        (dgComp k (tensorArrow a b h) (tensorArrow a' b' h') ht) =
      dgComp k (((action M _ _).f r).hom (tensorArrow (C := C) (D := D) a b h))
        (((action M _ _).f s).hom (tensorArrow (C := C) (D := D) a' b' h')) ht := by
  rw [comp_tensor, map_zsmul_unit, action_tensor, action_tensor, action_tensor,
    EnrichedFunctor.dgMap_dgComp, DGFunctor.dgApp_dgComp, EnrichedFunctor.dgMap_dgComp]
  let η := M.toEnrichedFunctor.dgMap p a
  let θ := M.toEnrichedFunctor.dgMap p' a'
  let A := DGFunctor.dgApp k p y η
  let B := (M.toEnrichedFunctor.obj x').toEnrichedFunctor.dgMap q b
  let A' := DGFunctor.dgApp k p' y' θ
  let B' := (M.toEnrichedFunctor.obj x'').toEnrichedFunctor.dgMap q' b'
  rw [dgComp_assoc k A B (dgComp k A' B' h') h rfl (n := t) (by omega),
    ← dgComp_assoc k B A' B' rfl h' (n := q + s) (by omega),
    DGFunctor.dgComp_dgMap_dgApp k θ b rfl (add_comm _ _), units_smul_dgComp,
    dgComp_units_smul]
  rw [dgComp_assoc k A (DGFunctor.dgApp k p' y θ) _ (add_comm p p')
      (show p' + (q' + q) = q + s by omega) (n := t) (by omega),
    dgComp_assoc k (DGFunctor.dgApp k p' y θ) _ B' (add_comm p' q)
      (add_comm q q') (n := q + s) (by omega)]

private theorem tensor_induction (x x' : C) (y y' : Dᵒᵖ) {n : ℤ}
    {P : DGHom k n (moduleIndex C D x y) (moduleIndex C D x' y') → Prop}
    (pure : ∀ p q (h : p + q = n) (a : DGHom k p x x') (b : DGHom k q y y'),
      P (tensorArrow (C := C) (D := D) a b h))
    (add : ∀ f g, P f → P g → P (f + g))
    (f : DGHom k n (moduleIndex C D x y) (moduleIndex C D x' y')) : P f :=
  dgTensorHom_induction k (X := (op x', y'.unop)) (Y := (op x, y.unop)) (motive := P)
    (fun p q h a b ↦ Eq.mp (congrArg P (tensorArrow_eq_raw (C := C) (D := D) a b h))
      (pure p q h a b)) add f

private theorem action_id (M : Bimodule k C D) (X : (enveloping C D)ᵒᵖ) :
    ((action M X X).f 0).hom (dgId k X) = dgId k (value M X) := by
  rcases X with ⟨⟨⟨x⟩, y⟩⟩
  have hi : dgId k (moduleIndex C D x (op y)) = tensorArrow (C := C) (D := D)
      (dgId k x) (dgId k (op y)) (add_zero 0) := by
    rw [tensorArrow_eq_raw]
    change dgId k (op (op x, y)) = rawArrow (C := C) (D := D)
      (dgId k x) (dgId k (op y)) (add_zero 0)
    simp only [rawArrow, dgId_op, dgId_tensor]
  change ((action M (moduleIndex C D x (op y)) (moduleIndex C D x (op y))).f 0).hom
    (dgId k (moduleIndex C D x (op y))) = _
  rw [hi, action_tensor, EnrichedFunctor.dgMap_dgId, EnrichedFunctor.dgMap_dgId,
    DGFunctor.dgApp_dgId, dgId_dgComp]

private def uncurriedModule (M : Bimodule k C D) : RightModule k (enveloping C D) :=
  ⟨EnrichedFunctor.ofDGMap (value M) (fun {X Y} n ↦ ((action M X Y).f n).hom)
    (fun {X Y} n f ↦ (congrArg (fun g : (dgHomComplex k X Y).X n ⟶
      (dgHomComplex k (value M X) (value M Y)).X (n + 1) ↦ g.hom f)
        ((action M X Y).comm n (n + 1))).symm) (action_id M) (by
      intro X Y Z r s t f g ht
      rcases X with ⟨⟨⟨x⟩, y⟩⟩
      rcases Y with ⟨⟨⟨x'⟩, y'⟩⟩
      rcases Z with ⟨⟨⟨x''⟩, y''⟩⟩
      induction f using tensor_induction (C := C) (D := D) x x' (op y) (op y') with
      | pure p q h a b =>
        induction g using tensor_induction (C := C) (D := D) x' x'' (op y') (op y'') with
        | pure p' q' h' a' b' => exact action_comp_tensor M a b a' b' h h' ht
        | add f g hf hg => simp only [dgComp_add, map_add, hf, hg]
      | add f g hf hg => simp only [add_dgComp, map_add, hf, hg])⟩

/-- **The enveloping module of a DG bimodule.** For a commutative ring $k$, DG categories $C$ and
$D$ over $k$ and a DG bimodule $M$, given as a DG functor from $C$ to right DG $D$-modules: a right
DG module over the enveloping DG category $C^{\mathrm{op}} \otimes D$ whose value at $(x, y)$ is
$M(x)(y)$, and whose action of each homogeneous pure tensor $a \otimes b$, with $a : x \to x'$ in
$C$ of degree $p$ and $b : y \to y'$ in $D^{\mathrm{op}}$ of degree $q$, is the action of $a$ at $y$
followed by the action of $b$ on $M(x')$ (`EnvelopingModuleModel M`). -/
def dg_bimodule_enveloping_module (k : Type u) [CommRing k]
    (C D : DGCat k) (M : Bimodule k C D) : EnvelopingModuleModel M where
  module := uncurriedModule M
  value_eq _ _ := rfl
  action_eq _ _ _ _ _ _ _ a b h := by
    apply heq_of_eq
    rw [EnrichedFunctor.dgMap_apply]
    exact action_tensor M a b h

end WantedExt.AlgebraicGeometry.DGBimoduleEnvelopingModelsWanted
