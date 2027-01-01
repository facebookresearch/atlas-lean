/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Coordinates
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.FiniteFrames

/-!
# Descent with normalization after base change

Suppose chart data are supplied on principal localizations whose elements span the unit ideal
and remain inhabited under further base change. Scalar rules compatible with all chart
transitions agree on the pairwise overlaps and descend, with the same normalization after
arbitrary base change. The vector statement applies to finite projective modules; the
isomorphism statement requires compatibility of both maps and inverses.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

open CategoryTheory MathlibExt.AlgebraicGeometry DeterminantScalarTensorModels
open scoped TensorProduct ChangeOfRings
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

/-- The ring of a standard principal affine open, bundled as a commutative ring. -/
abbrev awayRing {R : CommRingCat.{0}} (r : R) := CommRingCat.of (Localization.Away r)
/-- The canonical ring morphism into the localization at powers of an element. -/
def toAway {R : CommRingCat.{0}} (r : R) : R ⟶ awayRing r := CommRingCat.ofHom (algebraMap R
    (Localization.Away r))

universe u
variable {R : CommRingCat.{0}} (P : ∀ {A : CommRingCat.{0}}, (R ⟶ A) → Type u)

/-- Every inhabitant of the chart data type gives inhabited chart data after any further ring map.
-/
abbrev HasPush := ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B), P a → Nonempty (P (a ≫ g))

/-- Descend a scalar rule on charts; the resulting scalar satisfies the rule after every base
change. -/
theorem descendScalars (push : HasPush P) (s : Set R) (hs : Ideal.span s = ⊤) (ps : ∀ r : s, P
    (toAway r.val))
    (v : ∀ {A : CommRingCat.{0}} (a : R ⟶ A), P a → A)
    (nat : ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (p : P a) (q : P (a ≫ g)),
      v (a ≫ g) q = g.hom (v a p)) : ∃ x : R, ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (p : P a),
        a.hom x = v a p := by
  have law {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (b : R ⟶ B) (sq : a ≫ g = b)
      (p : P a) (q : P b) :
      v b q = g.hom (v a p) := by subst b; exact nat a g p q
  let ys (r : s) : Localization.Away r.val := v (toAway r.val) (ps r)
  have compat (r t : s) : IsLocalization.Away.awayToAwayRight (P := Localization.Away
      (r.val * t.val)) r.val t.val (ys r) =
      IsLocalization.Away.awayToAwayLeft t.val r.val (ys t) := by
    let L : awayRing r.val ⟶ awayRing (r.val * t.val) := CommRingCat.ofHom (overlapL r.val
        t.val).toRingHom
    let H : awayRing t.val ⟶ awayRing (r.val * t.val) := CommRingCat.ofHom (overlapR r.val
        t.val).toRingHom
    have hl : toAway r.val ≫ L = toAway (r.val * t.val) := CommRingCat.hom_ext (RingHom.ext
        (overlapL r.val t.val).commutes)
    have hh : toAway t.val ≫ H = toAway (r.val * t.val) := CommRingCat.hom_ext (RingHom.ext
        (overlapR r.val t.val).commutes)
    have q := (hl ▸ push (toAway r.val) L (ps r)).some
    exact (law _ L _ hl (ps r) q).symm.trans (law _ H _ hh (ps t) q)
  obtain ⟨x, hx, _⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs ys compat
  refine ⟨x, ?_⟩
  intro A a p
  have span' : Ideal.span (a.hom '' s) = ⊤ := by rw [← Ideal.map_span, hs, Ideal.map_top]
  apply Localization.algebraMap_injective_of_span_eq_top _ span'
  funext z
  obtain ⟨z, r, hr, rfl⟩ := z
  let f : A ⟶ awayRing (a.hom r) := toAway (a.hom r)
  have hu : IsUnit ((a ≫ f).hom r) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
      (a.hom r)) (a.hom r)
  let j : awayRing r ⟶ awayRing (a.hom r) := CommRingCat.ofHom (IsLocalization.Away.lift r hu)
  have eq : toAway r ≫ j = a ≫ f := CommRingCat.hom_ext (IsLocalization.Away.lift_comp r hu)
  let q := (push a f p).some
  change (a ≫ f).hom x = f.hom (v a p)
  exact (congrArg (fun k : R ⟶ awayRing (a.hom r) ↦ k.hom x) eq.symm).trans
    ((congrArg j.hom (hx ⟨r, hr⟩)).trans ((law _ j _ eq (ps ⟨r, hr⟩) q).symm.trans (nat a f p q)))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

open CategoryTheory MathlibExt.AlgebraicGeometry DeterminantScalarTensorModels
open scoped TensorProduct ChangeOfRings
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R A B : CommRingCat.{0}} (M : ModuleCat.{0} R)

/-- Extend an original linear functional to scalar values on the native module extension. -/
def nativeEval (a : R ⟶ A) (l : M →ₗ[R] R) : (ModuleCat.extendScalars a.hom).obj M →ₗ[A] A := by
  letI alg := a.hom.toAlgebra
  exact Module.Dual.baseChange A l

/-- On the image of an original vector the extended functional applies the ring map to its
original value. -/
@[simp] theorem nativeEval_unit (a : R ⟶ A) (l : M →ₗ[R] R) (x : M) :
    nativeEval M a l (vector a M x) = a.hom (l x) := by
  let alg := a.hom.toAlgebra
  change Module.Dual.baseChange A l ((1 : A) ⊗ₜ[R] x) = _
  rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one]
  rfl

/-- Evaluation of an extended functional commutes with the native scalar tower map. -/
theorem nativeEval_tower (a : R ⟶ A) (g : A ⟶ B) (l : M →ₗ[R] R) (y : (ModuleCat.extendScalars
    a.hom).obj M) :
    nativeEval M (a ≫ g) l (towerMap a g M y) = g.hom (nativeEval M a l y) := by
  let alg := a.hom.toAlgebra
  refine (TensorProduct.isBaseChange R M A).inductionOn y (motive := fun y ↦
    nativeEval M (a ≫ g) l (towerMap a g M y) = g.hom (nativeEval M a l y)) ?_ ?_ ?_
  · intro x
    exact (congrArg (nativeEval M (a ≫ g) l) (towerMap_unit a g M x)).trans
      ((nativeEval_unit M (a ≫ g) l x).trans (congrArg g.hom (nativeEval_unit M a l x)).symm)
  · intro t z hz
    change (ModuleCat.extendScalars a.hom).obj M at z
    change nativeEval M (a ≫ g) l (towerMap a g M (t • z)) = g.hom (nativeEval M a l (t • z))
    simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul, map_mul, hz]
  · intro z w hz hw
    change (ModuleCat.extendScalars a.hom).obj M at z w
    change nativeEval M (a ≫ g) l (towerMap a g M (z + w)) = g.hom (nativeEval M a l (z + w))
    simp only [map_add, hz, hw]

/-- The original finite dual-frame formula reconstructs every scalar-extended vector. -/
theorem native_frame {n : ℕ} (v : Fin n → M) (l : Fin n → Module.Dual R M) (hl : ∀ x, ∑ i,
    l i x • v i = x)
    (a : R ⟶ A) (y : (ModuleCat.extendScalars a.hom).obj M) :
    ∑ i, nativeEval M a (l i) y • vector a M (v i) = y := by
  let alg := a.hom.toAlgebra
  change ∑ i, Module.Dual.baseChange A (l i) y • ((1 : A) ⊗ₜ[R] v i) = y
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using frame_base v l hl A y

universe u
variable (P : ∀ {A : CommRingCat.{0}}, (R ⟶ A) → Type u)

/-- A scalar-compatible vector rule on charts descends to a vector in the original finite
projective module, normalized on every chart. -/
theorem descendVectors [Module.Finite R M] [Module.Projective R M] (push : HasPush P) (s : Set R)
    (hs : Ideal.span s = ⊤)
    (ps : ∀ r : s, P (toAway r.val)) (y : ∀ {A : CommRingCat.{0}} (a : R ⟶ A), P a →
      (ModuleCat.extendScalars a.hom).obj M)
    (nat : ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (p : P a) (q : P (a ≫ g)),
      y (a ≫ g) q = towerMap a g M (y a p)) :
    ∃ x : M, ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (p : P a), vector a M x = y a p := by
  obtain ⟨n, v, l, hl⟩ := exists_frame R M
  have coeff (i : Fin n) := descendScalars P push s hs ps (fun a p ↦ nativeEval M a (l i)
      (y a p)) (by
    intro A B a g p q
    rw [nat a g p q, nativeEval_tower])
  let r (i : Fin n) := (coeff i).choose
  refine ⟨∑ i, r i • v i, ?_⟩
  intro A a p
  change unitSemi a M (∑ i, r i • v i) = _
  rw [map_sum]
  convert native_frame M v l hl a (y a p) using 1
  exact Finset.sum_congr rfl fun i _ ↦ (map_smulₛₗ ..).trans (congrArg (· • vector a M (v i))
    ((coeff i).choose_spec a p))

/-- Equality of vectors in a finite projective module can be tested on principal localizations
whose elements span the unit ideal. -/
theorem cover_ext [Module.Finite R M] [Module.Projective R M] (s : Set R) (hs : Ideal.span s = ⊤)
    (x y : M) (h : ∀ r : s, vector (toAway r.val) M x = vector (toAway r.val) M y) : x = y := by
  obtain ⟨n, v, l, hl⟩ := exists_frame R M
  have eq (i : Fin n) : l i x = l i y := by
    apply Localization.algebraMap_injective_of_span_eq_top _ hs
    funext r
    exact (nativeEval_unit M (toAway r.val) (l i) x).symm.trans
      ((congrArg (nativeEval M (toAway r.val) (l i)) (h r)).trans (nativeEval_unit M (toAway r.val)
        (l i) y))
  simpa only [eq, hl] using (hl x).symm

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

open CategoryTheory MathlibExt.AlgebraicGeometry DeterminantScalarTensorModels
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

universe u
variable {R : CommRingCat.{0}} (M N : ModuleCat.{0} R) (P : ∀ {A : CommRingCat.{0}},
    (R ⟶ A) → Type u)
  (push : HasPush P) (s : Set R) (hs : Ideal.span s = ⊤) (ps : ∀ r : s, P (toAway r.val))

include push hs ps in
/-- Compatible chartwise linear maps into extensions of a finite projective module descend to a
linear map with the same chart restrictions. -/
theorem descendLinear [Module.Finite R N] [Module.Projective R N]
    (f : ∀ {A : CommRingCat.{0}} (a : R ⟶ A), P a → (ModuleCat.extendScalars a.hom).obj M →ₗ[A]
      (ModuleCat.extendScalars a.hom).obj N)
    (hf : ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (p : P a) (q : P (a ≫ g)) (x : M),
      f (a ≫ g) q (vector (a ≫ g) _ x) = towerMap a g N (f a p (vector a M x))) :
    ∃ F : M ⟶ N, ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (p : P a), ((ModuleCat.extendScalars
      a.hom).map F).hom = f a p := by
  have hx (x : M) := descendVectors N P push s hs ps (fun a p ↦ f a p (vector a M x))
      (fun a g p q ↦ hf a g p q x)
  let val (x : M) := (hx x).choose
  have norm {A : CommRingCat.{0}} (a : R ⟶ A) (p : P a) (x : M) : unitSemi a N (val x) = f a p
      (unitSemi a M x) :=
    (hx x).choose_spec a p
  let F : M →ₗ[R] N :=
    { toFun := val
      map_add' := fun x y ↦ cover_ext N s hs _ _ fun r ↦ by
        change unitSemi _ N _ = unitSemi _ N _
        rw [map_add, norm _ (ps r), norm _ (ps r), norm _ (ps r), map_add, map_add]
      map_smul' := fun c x ↦ cover_ext N s hs _ _ fun r ↦ by
        change unitSemi _ N _ = unitSemi _ N _
        rw [map_smulₛₗ, norm _ (ps r), norm _ (ps r), map_smulₛₗ, map_smul]
        rfl }
  refine ⟨ModuleCat.ofHom F, fun a p ↦ ?_⟩
  exact congrArg ModuleCat.Hom.hom (ModuleCat.ExtendScalars.hom_ext (f := a.hom) (M := M)
    (N := (ModuleCat.extendScalars a.hom).obj N)
    (α := (ModuleCat.extendScalars a.hom).map (ModuleCat.ofHom F))
    (β := ModuleCat.ofHom (X := (ModuleCat.extendScalars a.hom).obj M)
      (Y := (ModuleCat.extendScalars a.hom).obj N) (f a p)) (fun x ↦ norm a p x))

include push hs ps in
/-- An isomorphism of finite projective modules descends from chartwise isomorphisms when both the
maps and inverses are compatible on original vectors. -/
theorem descendIso [Module.Finite R M] [Module.Projective R M] [Module.Finite R N]
    [Module.Projective R N]
    (f : ∀ {A : CommRingCat.{0}} (a : R ⟶ A), P a → ((ModuleCat.extendScalars a.hom).obj M ≅
      (ModuleCat.extendScalars a.hom).obj N))
    (hf : ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (p : P a) (q : P (a ≫ g)) (x : M),
      (f (a ≫ g) q).hom (vector (a ≫ g) _ x) = towerMap a g N ((f a p).hom (vector a M x)))
    (hg : ∀ {A B : CommRingCat.{0}} (a : R ⟶ A) (g : A ⟶ B) (p : P a) (q : P (a ≫ g)) (x : N),
      (f (a ≫ g) q).inv (vector (a ≫ g) _ x) = towerMap a g M ((f a p).inv (vector a N x))) :
    ∃ e : M ≅ N, ∀ {A : CommRingCat.{0}} (a : R ⟶ A) (p : P a), (ModuleCat.extendScalars
      a.hom).mapIso e = f a p := by
  obtain ⟨F, hF⟩ := descendLinear M N P push s hs ps (fun a p ↦ (f a p).hom.hom) hf
  obtain ⟨G, hG⟩ := descendLinear N M P push s hs ps (fun a p ↦ (f a p).inv.hom) hg
  have fg (x : M) : G (F x) = x := by
    apply cover_ext M s hs
    intro r
    let a := toAway r.val
    have e₁ := DFunLike.congr_fun (hF a (ps r)) (vector a M x)
    have e₂ := DFunLike.congr_fun (hG a (ps r)) (vector a N (F x))
    exact e₂.trans ((congrArg (f a (ps r)).inv e₁).trans ((f a (ps r)).hom_inv_id_apply _))
  have gf (x : N) : F (G x) = x := by
    apply cover_ext N s hs
    intro r
    let a := toAway r.val
    have e₁ := DFunLike.congr_fun (hG a (ps r)) (vector a N x)
    have e₂ := DFunLike.congr_fun (hF a (ps r)) (vector a M (G x))
    exact e₂.trans ((congrArg (f a (ps r)).hom e₁).trans ((f a (ps r)).inv_hom_id_apply _))
  refine ⟨⟨F, G, ModuleCat.hom_ext (LinearMap.ext fg), ModuleCat.hom_ext (LinearMap.ext gf)⟩, ?_⟩
  exact fun a p ↦ Iso.ext (ModuleCat.hom_ext (hF a p))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
