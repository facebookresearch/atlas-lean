/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CochainPullback

/-! # Degreewise coordinates for a pullback of module-valued cochain complexes -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.CompatiblePair

universe u
variable {k : Type u} [Ring k] {L R T : CochainComplex (ModuleCat.{u} k) ℤ}
    (l : L ⟶ T) (r : R ⟶ T)

/-- The module of pairs with equal images in the common target. -/
def piece (n : ℤ) : Submodule k (L.X n × R.X n) where
  carrier := {x | l.f n x.1 = r.f n x.2}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' := by intro x y hx hy; exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
    (map_add _ _ _).symm)
  smul_mem' := by intro c x hx; exact (map_smul _ _ _).trans ((congrArg (c • ·) hx).trans
    (map_smul _ _ _).symm)

/-- The differential of a compatible pair uses the two original differentials. -/
def pairD (i j : ℤ) : piece l r i →ₗ[k] piece l r j where
  toFun x := ⟨(L.d i j x.1.1, R.d i j x.1.2),
    ((CategoryTheory.congr_fun (l.comm i j) x.1.1).symm.trans
      ((congrArg (T.d i j) x.property).trans (CategoryTheory.congr_fun (r.comm i j) x.1.2)))⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

/-- A cochain complex of compatible pairs. -/
def complex : CochainComplex (ModuleCat.{u} k) ℤ where
  X i := ModuleCat.of k (piece l r i)
  d i j := ModuleCat.ofHom (pairD l r i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (L.d i j x.1.1, R.d i j x.1.2) = (0, 0)
    rw [L.shape _ _ h, R.shape _ _ h]
    rfl
  d_comp_d' i j m _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (L.d j m (L.d i j x.1.1), R.d j m (R.d i j x.1.2)) = (0, 0)
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, d_comp_d, d_comp_d]
    rfl

/-- First projection from the complex of pairs. -/
def fst : complex l r ⟶ L where
  f i := ModuleCat.ofHom ((LinearMap.fst k _ _).comp (piece l r i).subtype)

/-- Second projection from the complex of pairs. -/
def snd : complex l r ⟶ R where
  f i := ModuleCat.ofHom ((LinearMap.snd k _ _).comp (piece l r i).subtype)

/-- The two projections have equal composites into the base. -/
theorem condition : fst l r ≫ l = snd l r ≫ r := by
  ext1 i
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ x.property)

/-- The degreewise construction computes a categorical pullback. -/
theorem isPullback : IsPullback (fst l r) (snd l r) l r := by
  refine IsPullback.of_isLimit' ⟨condition l r⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_
  · refine { f := fun i ↦ ModuleCat.ofHom (((s.fst.f i).hom.prod (s.snd.f i).hom).codRestrict
      (piece l r i) (fun x ↦ CategoryTheory.congr_fun
        (HomologicalComplex.congr_hom s.condition i) x))
             comm' := ?_ }
    intro i j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (CategoryTheory.congr_fun (s.fst.comm i j) x)
      (CategoryTheory.congr_fun (s.snd.comm i j) x))
  · intro s; rfl
  · intro s; rfl
  · intro s m hm hn
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Prod.ext (CategoryTheory.congr_fun (HomologicalComplex.congr_hom hm i) x)
      (CategoryTheory.congr_fun (HomologicalComplex.congr_hom hn i) x))

/-- The explicit first projection is a surjective quasi-isomorphism when the right leg is. -/
theorem fst_trivial (hq : QuasiIso r) (hs : ∀ n, Function.Surjective (r.f n)) :
    (∀ n, Function.Surjective ((fst l r).f n)) ∧ QuasiIso (fst l r) := by
  obtain ⟨h₁, h₂⟩ := CochainComplex.surjective_quasiIso_pullback l r hq hs
  let h := isPullback l r
  rw [← h.isoPullback_hom_fst]
  exact ⟨fun n ↦ (h₁ n).comp (ConcreteCategory.bijective_of_isIso (h.isoPullback.hom.f n)).2,
    quasiIso_comp _ _ (hφ' := h₂)⟩

end CochainComplex.CompatiblePair
