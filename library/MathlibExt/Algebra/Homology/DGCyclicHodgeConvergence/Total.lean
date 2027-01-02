/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicMixedModels

/-!
# The direct-sum total of a chain of cochain complexes

The summand in length `l` and total degree `r` has internal degree `r + l`.
The internal differential carries the length sign. Homogeneous transformations
carry the product of length and degree in the exponent of their sign.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

set_option backward.isDefEq.respectTransparency false

universe u

/-- A sequence of cochain complexes with square-zero length-lowering chain maps. -/
structure Columns (k : Type u) [CommRing k] where
  /-- The cochain complexes indexed by length. -/
  term : ℕ → Cochains k
  /-- The horizontal boundary. -/
  lower : ∀ l, term (l + 1) ⟶ term l
  /-- The horizontal boundary squares to zero. -/
  square : ∀ l, lower (l + 1) ≫ lower l = 0

namespace Columns

variable {k : Type u} [CommRing k] (X : Columns k) {i j r s t : ℤ}

/-- The summand of fixed length in a total degree. -/
abbrev Piece (r : ℤ) (l : ℕ) : Type u := (X.term l).X (r + l)

/-- The direct sum over lengths in total degree `r`. -/
abbrev Values (r : ℤ) := DirectSum ℕ (X.Piece r)

/-- Inclusion with an explicit equality between internal and shifted total degrees. -/
def inc (r : ℤ) (l : ℕ) (e : i = r + l) : (X.term l).X i →ₗ[k] X.Values r :=
  (DirectSum.lof k ℕ (X.Piece r) l).comp (degreeCast (X.term l) e)

/-- The horizontal part of the total differential out of a fixed length. -/
def down (r : ℤ) : (l : ℕ) → X.Piece r l →ₗ[k] X.Values (r + 1)
  | 0 => 0
  | l + 1 => (X.inc (r + 1) l (by omega)).comp ((X.lower l).f (r + ↑(l + 1))).hom

/-- The signed internal differential and the horizontal boundary on the direct sum. -/
def diff (r : ℤ) : X.Values r →ₗ[k] X.Values (r + 1) :=
  DirectSum.toModule k ℕ _ (fun l ↦ (l : ℤ).negOnePow •
    ((X.inc (r + 1) l (by omega)).comp ((X.term l).d (r + l) (r + l + 1)).hom) + X.down r l)

private lemma diff_inc_zero (r : ℤ) (e : i = r + ↑(0 : ℕ)) (x : (X.term 0).X i) :
    X.diff r (X.inc r 0 e x) =
      X.inc (r + 1) 0 (by omega : i + 1 = _) (((X.term 0).d i (i + 1)).hom x) := by
  subst i
  change X.diff r (DirectSum.lof k ℕ (X.Piece r) 0 x) = _
  simp [diff, down]
  rfl

private lemma diff_inc_succ (r : ℤ) (l : ℕ) (e : i = r + ↑(l + 1)) (x : (X.term (l + 1)).X i) :
    X.diff r (X.inc r (l + 1) e x) =
      (↑(l + 1) : ℤ).negOnePow • X.inc (r + 1) (l + 1) (by omega : i + 1 = _)
        (((X.term (l + 1)).d i (i + 1)).hom x) +
      X.inc (r + 1) l (by omega : i = _) (((X.lower l).f i).hom x) := by
  subst i
  change X.diff r (DirectSum.lof k ℕ (X.Piece r) (l + 1) x) = _
  simp only [diff, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, down]

private lemma dd (l : ℕ) (x : (X.term l).X i) :
    ((X.term l).d (i + 1) (i + 1 + 1)).hom (((X.term l).d i (i + 1)).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d]
  rfl

private lemma dl (l : ℕ) (x : (X.term (l + 1)).X i) :
    ((X.term l).d i (i + 1)).hom (((X.lower l).f i).hom x) =
    ((X.lower l).f (i + 1)).hom (((X.term (l + 1)).d i (i + 1)).hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Hom.comm]
  rfl

private lemma ll (l : ℕ) (x : (X.term (l + 2)).X i) :
    ((X.lower l).f i).hom (((X.lower (l + 1)).f i).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← comp_f, X.square]
  rfl

/-- The differential on the direct sum squares to zero. -/
lemma square_diff (r : ℤ) : X.diff (r + 1) ∘ₗ X.diff r = 0 := by
  refine DirectSum.linearMap_ext k fun l ↦ LinearMap.ext fun x ↦ ?_
  change X.diff (r + 1) (X.diff r (X.inc r l rfl x)) = 0
  cases l with
  | zero => rw [diff_inc_zero, diff_inc_zero, dd, map_zero]
  | succ l =>
    rw [diff_inc_succ, map_add, map_zsmul_unit, diff_inc_succ, dd, map_zero,
      smul_zero, zero_add]
    cases l with
    | zero =>
      rw [diff_inc_zero, dl]
      rw [show (↑(0 + 1 : ℕ) : ℤ).negOnePow = -1 from rfl, Units.smul_def,
        Units.val_neg, Units.val_one, neg_one_zsmul, neg_add_cancel]
    | succ l =>
      have e : (↑(l + 1 + 1) : ℤ).negOnePow = -(↑(l + 1) : ℤ).negOnePow := by
        rw [Nat.cast_succ (l + 1), Int.negOnePow_succ]
      rw [diff_inc_succ, ll, map_zero, add_zero, dl, e, Units.smul_def, Units.val_neg,
        neg_smul, Units.smul_def, neg_add_cancel]

/-- The direct-sum cochain total with length sign on the internal differential. -/
def total : Cochains k :=
  CochainComplex.of (fun r ↦ ModuleCat.of k (X.Values r))
    (fun r ↦ ModuleCat.ofHom (X.diff r))
    (fun r ↦ ModuleCat.hom_ext (X.square_diff r))

/-- Total differential on length zero, with any compatible degree indices. -/
lemma d_zero (e : i = r + ↑(0 : ℕ)) (h : r + 1 = s) (b : i + 1 = j) (x : (X.term 0).X i) :
    (X.total.d r s).hom (X.inc r 0 e x) =
      X.inc s 0 (by omega : j = _) (((X.term 0).d i j).hom x) := by
  subst s j
  simp only [total, CochainComplex.of_d]
  exact X.diff_inc_zero r e x

/-- The signed internal and horizontal parts of the total differential at positive length. -/
lemma d_succ (l : ℕ) (e : i = r + ↑(l + 1)) (h : r + 1 = s) (b : i + 1 = j)
    (x : (X.term (l + 1)).X i) :
    (X.total.d r s).hom (X.inc r (l + 1) e x) =
      (↑(l + 1) : ℤ).negOnePow • X.inc s (l + 1) (by omega : j = _)
        (((X.term (l + 1)).d i j).hom x) +
      X.inc s l (by omega : i = _) (((X.lower l).f i).hom x) := by
  subst s j
  simp only [total, CochainComplex.of_d]
  exact X.diff_inc_succ r l e x

/-- Equality on the length summands suffices for equality of linear maps on a total term,
by `DirectSum.linearMap_ext`. -/
lemma total_ext {P : ModuleCat.{u} k} {f g : X.total.X r ⟶ P}
    (h : ∀ (l : ℕ) (x : X.Piece r l), f.hom (X.inc r l rfl x) = g.hom (X.inc r l rfl x)) :
    f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext k (fun l ↦ LinearMap.ext (h l)))

variable {X} {Y Z : Columns k}

/-- A family of degree `t` cochains on the columns, extended to the total with the
sign for crossing the length shift. -/
def transform (f : ∀ l, Cochain (X.term l) (Y.term l) t) : Cochain X.total Y.total t :=
  Cochain.mk fun r s (e : r + t = s) ↦ ModuleCat.ofHom
    (DirectSum.toModule k ℕ (Y.Values s) fun l ↦ (t * l).negOnePow •
      ((Y.inc s l (by omega : r + l + t = _)).comp ((f l).v (r + l) (r + l + t) rfl).hom))

/-- The extension of a family of homogeneous cochains evaluated at a summand. -/
lemma transform_inc (f : ∀ l, Cochain (X.term l) (Y.term l) t) (l : ℕ)
    (e : i = r + l) (h : r + t = s) (b : i + t = j) (x : (X.term l).X i) :
    ((transform f).v r s h).hom (X.inc r l e x) =
      (t * l).negOnePow • Y.inc s l (by omega : j = _) (((f l).v i j b).hom x) := by
  subst j i
  change ((transform f).v r s h).hom (DirectSum.lof k ℕ (X.Piece r) l x) = _
  rw [transform, Cochain.mk_v, ModuleCat.hom_ofHom]
  erw [DirectSum.toModule_lof]
  rfl

/-- Extension from the columns to the total is linear at each cochain degree. -/
def transformMap (X Y : Columns k) (t : ℤ) :
    (∀ l, Cochain (X.term l) (Y.term l) t) →ₗ[k] Cochain X.total Y.total t where
  toFun := transform
  map_add' f g := by
    refine Cochain.ext _ _ fun r s h ↦ X.total_ext fun l x ↦ ?_
    rw [Cochain.add_v, ModuleCat.hom_add, LinearMap.add_apply, transform_inc _ _ _ _ rfl,
      transform_inc _ _ _ _ rfl, transform_inc _ _ _ _ rfl, Pi.add_apply, Cochain.add_v,
      ModuleCat.hom_add, LinearMap.add_apply, map_add, smul_add]
  map_smul' c f := by
    refine Cochain.ext _ _ fun r s h ↦ X.total_ext fun l x ↦ ?_
    rw [RingHom.id_apply, Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply,
      transform_inc _ _ _ _ rfl, transform_inc _ _ _ _ rfl, Pi.smul_apply, Cochain.smul_v,
      ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, smul_comm]

/-- The sign for the sum of two degrees is the product of their signs. Consequently
the extensions on the total preserve composition. -/
lemma transform_comp {a b : ℤ} (f : ∀ l, Cochain (X.term l) (Y.term l) a)
    (g : ∀ l, Cochain (Y.term l) (Z.term l) b) (h : a + b = t) :
    transform (X := X) (Y := Z) (fun l ↦ (f l).comp (g l) h) =
      (transform f).comp (transform g) h := by
  refine Cochain.ext _ _ fun r s e ↦ X.total_ext fun l x ↦ ?_
  rw [Cochain.comp_v _ _ h r (r + a) s rfl (by omega), ModuleCat.hom_comp, LinearMap.comp_apply,
    transform_inc _ _ _ _ rfl, transform_inc f _ _ _ rfl, map_zsmul_unit,
    transform_inc g _ _ _ (by omega : r + l + a + b = r + l + t),
    Cochain.comp_v _ _ h (r + l) (r + l + a) (r + l + t) rfl (by omega),
    ModuleCat.hom_comp, LinearMap.comp_apply, smul_smul, ← Int.negOnePow_add, ← add_mul, h]

/-- Extending the identity on every length gives the identity of the total. -/
lemma transform_id (X : Columns k) :
    transform (X := X) (Y := X) (fun l ↦ Cochain.ofHom (𝟙 (X.term l))) =
      Cochain.ofHom (𝟙 X.total) := by
  refine Cochain.ext _ _ fun r s h ↦ ?_
  obtain rfl : s = r := by omega
  refine X.total_ext fun l x ↦ ?_
  rw [transform_inc _ _ _ _ (add_zero _), zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.ofHom_v, Cochain.ofHom_v]
  rfl

private lemma sign_cancel {P : Type u} [AddCommGroup P] (l : ℕ) (t : ℤ) (x y z : P) :
    ((t + 1) * ↑(l + 1)).negOnePow • (x + (t + 1).negOnePow • y) =
      (t * ↑(l + 1)).negOnePow • ((↑(l + 1) : ℤ).negOnePow • x + z) +
      (t + 1).negOnePow • ((↑(l + 1) : ℤ).negOnePow • ((t * ↑(l + 1)).negOnePow • y) +
        (t * l).negOnePow • z) := by
  have e : (t + 1).negOnePow * (t * l).negOnePow = -(t * ↑(l + 1)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_succ]
    congr 1
    push_cast
    ring
  simp only [smul_add, smul_smul, e]
  rw [add_mul, one_mul, Int.negOnePow_add, mul_comm ((t + 1).negOnePow),
    mul_comm (↑(l + 1) : ℤ).negOnePow, Units.smul_def (-(t * ↑(l + 1)).negOnePow),
    Units.val_neg, neg_smul]
  simp only [Units.smul_def]
  abel

/-- When each horizontal square commutes, extension of a homogeneous family
commutes with the differential on the cochain Hom complex. -/
lemma transform_delta (f : ∀ l, Cochain (X.term l) (Y.term l) t)
    (hf : ∀ (l : ℕ) (i j : ℤ) (h : i + t = j),
      (X.lower l).f i ≫ (f l).v i j h = (f (l + 1)).v i j h ≫ (Y.lower l).f j) :
    transform (X := X) (Y := Y) (fun l ↦ δ t (t + 1) (f l)) =
      δ t (t + 1) (transform f) := by
  refine Cochain.ext _ _ fun r s h ↦ X.total_ext fun l x ↦ ?_
  let i := r + (l : ℤ)
  rw [transform_inc _ _ _ _ (add_assoc i t 1).symm,
    δ_v _ _ rfl (f l) i _ _ (i + t) (i + 1) (by omega) rfl,
    δ_v _ _ rfl (transform f) r s _ (r + t) (r + 1) (by omega) rfl]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [transform_inc f _ _ _ rfl, map_zsmul_unit, map_add, map_zsmul_unit]
  dsimp [i]
  cases l with
  | zero =>
    rw [Y.d_zero _ (by omega) rfl, X.d_zero _ rfl rfl, transform_inc f _ _ _ (by omega :
      r + ↑(0 : ℕ) + 1 + t = r + ↑(0 : ℕ) + t + 1)]
    simp only [Nat.cast_zero, mul_zero, Int.negOnePow_zero, one_smul]
  | succ l =>
    rw [Y.d_succ l _ (by omega) rfl, X.d_succ l _ rfl rfl, map_add, map_zsmul_unit,
      transform_inc f _ _ _ (by omega :
        r + ↑(l + 1) + 1 + t = r + ↑(l + 1) + t + 1),
      transform_inc f _ _ _ rfl]
    have v := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (hf l (r + ↑(l + 1)) _ rfl)) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at v
    rw [v]
    exact sign_cancel l t _ _ _

end Columns

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
