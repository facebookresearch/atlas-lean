/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Components
public import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Powers
public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme

/-!
# The diagonal action on the finite power times the torsor

On a constant component, permute the source coordinates by the inverse permutation and act
on the torsor coordinate. The finite coproduct description extends these maps to the
whole constant group scheme.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
  MotivicFinitePowerCycles MotivicPowerQuotientModels MotivicFinitePermutationModels
open scoped MonObj

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
variable {k H : Type} [Field k] [Group H] [Finite H]
  [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : SmoothProductSystem k) (U : FreeQuotient (k := k) (H := H)) {n : ℕ}
  (r : H →* Equiv.Perm (Fin n)) (X : SmoothScheme k)
/-- The original finite power times the torsor as a scheme over the field. -/
abbrev source := (powerTotal P U (n := n) X).scheme
local notation "D" => source P U (n := n) X
local notation "pt" => (constantPoint (k := k) (H := H))
local notation "CG" => (constantScheme (k := k) (H := H))
local notation "u₀" => (totalU P U (n := n) X)

/-- The evaluation points exhibit the finite split group scheme as a coproduct. -/
def componentColimit : IsColimit (pointsFan pt) :=
  IsColimit.ofIsoColimit (coproductIsCoproduct (fun _ : H => Spec (.of k))) <|
    Cofan.ext (Scheme.constantIsoSpec k H) (fun h => ι_sigmaSpec.{0, 0} (fun _ : H => .of k) h)

section
omit [Finite H]
/-- The group homomorphism taking each label to its evaluation point. -/
def pointHom : H →* (𝟙_ (Over (Spec (.of k))) ⟶ CG) :=
  MonoidHom.mk' pt fun a b => (C.multiplication a b).symm

/-- The projection from the original product to the total space of the specified torsor. -/
def v : D ⟶ U.torsor.total := u₀ ≫ U.totalIso.hom

local notation "v₀" => (v P U (n := n) X)
local notation "x₀" => (sourceCoordinate P U (n := n) X)

/-- The endomorphism for a single constant group component. -/
def diag (h : H) : D ⟶ D :=
  pair P (tuple P X n (fun i => x₀ ((r h).symm i)))
    ((constPoint pt D h • v₀) ≫ U.totalIso.inv)

@[reassoc]
private theorem diag_x (h : H) (j : Fin n) : diag P U r X h ≫ x₀ j = x₀ ((r h).symm j) := by
  let a := tuple P X n (fun i => x₀ ((r h).symm i))
  let b := (constPoint pt D h • v₀) ≫ U.totalIso.inv
  let f : D ⟶ (powerObj P X n).scheme := (P.geometry (powerObj P X n) U.total).fst
  let pr : (powerObj P X n).scheme ⟶ X.scheme := powerProjection P X n j
  exact ((Category.assoc (pair P a b) f pr).symm.trans
    (congrArg (· ≫ pr) (pairFirst P a b))).trans (tupleProj P X n _ j)

private theorem diag_v (h : H) : diag P U r X h ≫ v₀ = constPoint pt D h • v₀ := by
  let a := tuple P X n (fun i => x₀ ((r h).symm i))
  let b := (constPoint pt D h • v₀) ≫ U.totalIso.inv
  exact ((Category.assoc (pair P a b) u₀ U.totalIso.hom).symm.trans
    (congrArg (· ≫ U.totalIso.hom) (pairSecond P a b))).trans (by simp [b])

private theorem diagExt {T : Over (Spec (.of k))} {a b : T ⟶ D}
    (hx : ∀ j, a ≫ x₀ j = b ≫ x₀ j) (hv : a ≫ v₀ = b ≫ v₀) : a = b := by
  apply pairExt P
  · apply tupleExt P X n
    intro j
    erw [Category.assoc, Category.assoc]
    exact hx j
  · apply (cancel_mono U.totalIso.hom).mp
    erw [Category.assoc, Category.assoc]
    exact hv

omit [Finite H] in
private theorem constOne (T : Over (Spec (.of k))) : constPoint pt T 1 = 1 := by
  change toUnit T ≫ pointHom 1 = _
  rw [map_one, ← MonObj.one_eq_one, Hom.one_def]

/-- The identity component acts trivially on the power and the torsor. -/
theorem diag_one : diag P U r X 1 = 𝟙 D := by
  apply diagExt P U X
  · intro j
    simp only [diag_x, map_one, Category.id_comp]
    rfl
  · rw [diag_v, constOne, one_smul, Category.id_comp]

/-- Multiplication of group labels composes the corresponding left actions. -/
theorem diag_mul (h g : H) : diag P U r X (h * g) = diag P U r X g ≫ diag P U r X h := by
  apply diagExt P U X
  · intro j
    simp only [Category.assoc, diag_x, map_mul]
    rfl
  · rw [Category.assoc, diag_v, diag_v, ModObj.comp_smul, diag_v, ← mul_smul]
    apply congrArg (· • v₀)
    change toUnit D ≫ pointHom (h * g) = (diag P U r X g ≫ toUnit D ≫ pt h) * _
    rw [comp_toUnit_assoc, map_mul, MonObj.comp_mul]
    rfl

/-- The permutation action on the finite power combined with the given action on the torsor. -/
@[instance_reducible]
def diagonalAction : ModObj CG D :=
  assembleAction pt componentColimit (diag P U r X) (diag_one P U r X) (diag_mul P U r X)
    ((pointHom (k := k) (H := H)).map_one.trans (MonObj.one_eq_one _).symm)
    (fun h g => (C.multiplication h g).symm)

end
local notation "v₀" => (v P U (n := n) X)
local notation "x₀" => (sourceCoordinate P U (n := n) X)

/-- The torsor projection of the product is equivariant for the diagonal action. -/
theorem equivariant : letI _act := diagonalAction P U r X
    γ[CG,D] ≫ v₀ = (CG ◁ v₀) ≫ γ[CG,U.torsor.total] := by
  let act := diagonalAction P U r X
  apply partsExt pt componentColimit
  intro h
  change part pt D h ≫ assemble pt componentColimit (diag P U r X) ≫ v₀ = _
  rw [part_assemble_assoc, diag_v]
  change _ = lift (constPoint pt D h) (𝟙 D) ≫ (CG ◁ v₀) ≫ γ[CG,U.torsor.total]
  rw [lift_whiskerLeft_assoc, Category.id_comp]
  rfl

/-- On each constant component the diagonal action permutes every source coordinate. -/
theorem coordinateLaw (T : Over (Spec (.of k))) (h : H) (a : T ⟶ D) (j : Fin n) :
    letI _act := diagonalAction P U r X
    (componentPoint T h • a) ≫ sourceCoordinate P U (n := n) X j =
      a ≫ sourceCoordinate P U (n := n) X ((r h).symm j) := by
  change (lift (constPoint pt T h) a ≫ assemble pt componentColimit (diag P U r X)) ≫ x₀ j = _
  rw [lift_assemble, Category.assoc, diag_x]

/-- On each constant component the diagonal action induces the original torsor action. -/
theorem torsorLaw (T : Over (Spec (.of k))) (h : H) (a : T ⟶ D) :
    letI _act := diagonalAction P U r X
    (componentPoint T h • a) ≫ totalU P U (n := n) X =
      U.actPoint T (componentPoint T h) (a ≫ totalU P U (n := n) X) := by
  change (lift (constPoint pt T h) a ≫ assemble pt componentColimit (diag P U r X)) ≫
    u₀ = _
  rw [lift_assemble]
  apply (cancel_mono U.totalIso.hom).mp
  change ((a ≫ diag P U r X h) ≫ u₀) ≫ U.totalIso.hom =
    ((constPoint pt T h • ((a ≫ u₀) ≫ U.totalIso.hom)) ≫ U.totalIso.inv) ≫ U.totalIso.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change a ≫ diag P U r X h ≫ v₀ = constPoint pt T h • (a ≫ v₀)
  rw [diag_v, ModObj.comp_smul]
  exact congrArg (· • (a ≫ v₀)) (comp_toUnit_assoc a (pt h))

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
