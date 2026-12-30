/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupGradedPairing
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.Ring

/-!
# Nonconstant coloring tests for front/back cup products

In degree n, the coefficient module is the integer-valued functions on four-color vertex
colorings of [n]. A simplex map precomposes the coloring, so distinct faces give distinct
maps. Pointwise multiplication supplies an actual coface-compatible pairing.

The front/back product on the coloring (0,1,2) has value 14, while exchanging the faces gives
15. Three edge functions on (0,1,2,3) have associative cup value 238. All face-naturality and
associativity hypotheses are constructed from the actual maps and pointwise multiplication.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology.CosimplicialCup
open AlgebraicTopology.AlexanderWhitney
open scoped TensorProduct

namespace CosimplicialCupColoringTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev S := Fin 4
private abbrev Color (n : SimplexCategory) := Fin (n.len + 1) → S
private abbrev Coeff (n : SimplexCategory) := Color n → ℤ

private abbrev precolor {x y : SimplexCategory} (f : x ⟶ y) (c : Color y) : Color x :=
  fun i => c (f.toOrderHom i)

private def pull {x y : SimplexCategory} (f : x ⟶ y) : Coeff x →ₗ[ℤ] Coeff y where
  toFun φ c := φ (precolor f c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev A : CosimplicialObject C where
  obj n := ModuleCat.of ℤ (Coeff n)
  map f := ModuleCat.ofHom (pull f)
  map_id n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    funext c
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    funext c
    rfl

private def pointProduct (n : ℕ) :
    Coeff (SimplexCategory.mk n) →ₗ[ℤ]
      Coeff (SimplexCategory.mk n) →ₗ[ℤ] Coeff (SimplexCategory.mk n) :=
  LinearMap.mk₂ ℤ (fun φ ψ => φ * ψ)
    (fun φ χ ψ => add_mul φ χ ψ)
    (fun r φ ψ => by
      funext c
      change (r * φ c) * ψ c = r * (φ c * ψ c)
      ring)
    (fun φ ψ χ => mul_add φ ψ χ)
    (fun r φ ψ => by
      funext c
      change φ c * (r * ψ c) = r * (φ c * ψ c)
      ring)

private def m (n : ℕ) :
    A.obj (SimplexCategory.mk n) ⊗ A.obj (SimplexCategory.mk n) ⟶
      A.obj (SimplexCategory.mk n) :=
  ModuleCat.ofHom (TensorProduct.lift (pointProduct n))

private lemma m_tmul (n : ℕ) (φ ψ : Coeff (SimplexCategory.mk n)) :
    (m n).hom (φ ⊗ₜ[ℤ] ψ) = φ * ψ :=
  TensorProduct.lift.tmul (f' := pointProduct n) φ ψ

private lemma pair_coface (n : ℕ) (i : Fin (n + 2)) :
    (A.δ i ⊗ₘ A.δ i) ≫ m (n + 1) = m n ≫ A.δ i := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ ψ
  have hl : ((A.δ i ⊗ₘ A.δ i) ≫ m (n + 1)) (φ ⊗ₜ[ℤ] ψ) =
      (m (n + 1)).hom ((A.δ i).hom φ ⊗ₜ[ℤ] (A.δ i).hom ψ) :=
    (ModuleCat.comp_apply (A.δ i ⊗ₘ A.δ i) (m (n + 1)) (φ ⊗ₜ[ℤ] ψ)).trans
      (congrArg (m (n + 1)).hom (ModuleCat.MonoidalCategory.tensorHom_tmul (A.δ i) (A.δ i) φ ψ))
  have hr : (m n ≫ A.δ i) (φ ⊗ₜ[ℤ] ψ) = (A.δ i).hom ((m n).hom (φ ⊗ₜ[ℤ] ψ)) :=
    ModuleCat.comp_apply (m n) (A.δ i) (φ ⊗ₜ[ℤ] ψ)
  simp only at hl hr
  have hp : (A.δ i).hom φ * (A.δ i).hom ψ = (A.δ i).hom (φ * ψ) := rfl
  exact hl.trans (hp.trans hr.symm)

private lemma product_assoc (n : ℕ) :
    (m n ⊗ₘ 𝟙 (A.obj (SimplexCategory.mk n))) ≫ m n ≫
        𝟙 (A.obj (SimplexCategory.mk n)) =
      (α_ (A.obj (SimplexCategory.mk n)) (A.obj (SimplexCategory.mk n))
        (A.obj (SimplexCategory.mk n))).hom ≫
        (𝟙 (A.obj (SimplexCategory.mk n)) ⊗ₘ m n) ≫ m n := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro φ ψ χ
  simp only
  exact mul_assoc φ ψ χ

private lemma aw_apply (p q n : ℕ) (h : p + q = n)
    (φ : Coeff (SimplexCategory.mk p)) (ψ : Coeff (SimplexCategory.mk q))
    (c : Color (SimplexCategory.mk n)) :
    ((awPair A A A m p q n h).hom (φ ⊗ₜ[ℤ] ψ)) c =
      φ (precolor (frontInclusion p q n h) c) * ψ (precolor (backInclusion p q n h) c) := by
  have ht : (awPair A A A m p q n h) (φ ⊗ₜ[ℤ] ψ) =
      (m n).hom ((A.map (frontInclusion p q n h)).hom φ ⊗ₜ[ℤ]
        (A.map (backInclusion p q n h)).hom ψ) :=
    (ModuleCat.comp_apply
      (A.map (frontInclusion p q n h) ⊗ₘ A.map (backInclusion p q n h))
      (m n) (φ ⊗ₜ[ℤ] ψ)).trans
        (congrArg (m n).hom (ModuleCat.MonoidalCategory.tensorHom_tmul
          (A.map (frontInclusion p q n h)) (A.map (backInclusion p q n h)) φ ψ))
  have hp := ht.trans (m_tmul n _ _)
  exact congrArg (fun f : Coeff (SimplexCategory.mk n) => f c) hp

private abbrev φ : Coeff (SimplexCategory.mk 1) :=
  fun c => ((c 0).val : ℤ) + 2 * ((c 1).val : ℤ)
private abbrev ψ : Coeff (SimplexCategory.mk 1) :=
  fun c => ((c 0).val : ℤ) + 3 * ((c 1).val : ℤ)
private abbrev χ : Coeff (SimplexCategory.mk 1) :=
  fun c => ((c 0).val : ℤ) + 5 * ((c 1).val : ℤ)

private abbrev coloring₃ : Color (SimplexCategory.mk 2) := fun i => i.castSucc
private abbrev coloring₄ : Color (SimplexCategory.mk 3) := id

private def exchanged : A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1) ⟶
    A.obj (SimplexCategory.mk 2) :=
  (A.map (backInclusion 1 1 2 (by decide)) ⊗ₘ
    A.map (frontInclusion 1 1 2 (by decide))) ≫ m 2

private lemma exchanged_apply : (exchanged.hom (φ ⊗ₜ[ℤ] ψ)) coloring₃ = (15 : ℤ) := by
  have ht : exchanged (φ ⊗ₜ[ℤ] ψ) =
      (m 2).hom ((A.map (backInclusion 1 1 2 (by decide))).hom φ ⊗ₜ[ℤ]
        (A.map (frontInclusion 1 1 2 (by decide))).hom ψ) := by
    change ((A.map (backInclusion 1 1 2 (by decide)) ⊗ₘ
      A.map (frontInclusion 1 1 2 (by decide))) ≫ m 2) (φ ⊗ₜ[ℤ] ψ) = _
    exact (ModuleCat.comp_apply
      (A.map (backInclusion 1 1 2 (by decide)) ⊗ₘ
        A.map (frontInclusion 1 1 2 (by decide))) (m 2) (φ ⊗ₜ[ℤ] ψ)).trans
      (congrArg (m 2).hom (ModuleCat.MonoidalCategory.tensorHom_tmul
        (A.map (backInclusion 1 1 2 (by decide)))
        (A.map (frontInclusion 1 1 2 (by decide))) φ ψ))
  have hv := congrArg (fun f : Coeff (SimplexCategory.mk 2) => f coloring₃)
    (ht.trans (m_tmul 2 _ _))
  exact hv.trans (by decide)

private abbrev leftCup :
    (A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1)) ⊗
      A.obj (SimplexCategory.mk 1) ⟶ A.obj (SimplexCategory.mk 3) :=
  (awPair A A A m 1 1 2 rfl ⊗ₘ 𝟙 (A.obj (SimplexCategory.mk 1))) ≫
    awPair A A A m 2 1 3 (by decide) ≫ 𝟙 (A.obj (SimplexCategory.mk 3))

private abbrev rightCup :
    (A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1)) ⊗
      A.obj (SimplexCategory.mk 1) ⟶ A.obj (SimplexCategory.mk 3) :=
  (α_ (A.obj (SimplexCategory.mk 1)) (A.obj (SimplexCategory.mk 1))
    (A.obj (SimplexCategory.mk 1))).hom ≫
    (𝟙 (A.obj (SimplexCategory.mk 1)) ⊗ₘ awPair A A A m 1 1 2 rfl) ≫
    awPair A A A m 1 2 3 (by decide)

private lemma cup_assoc : leftCup = rightCup := by
  have h := awPair_assoc A A A A A A A m m m m pair_coface pair_coface
    (𝟙 A) product_assoc 1 1 1 3 (by decide)
  simpa only [leftCup, rightCup, NatTrans.id_app] using h

private lemma leftCup_value :
    (leftCup.hom ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ)) coloring₄ = (238 : ℤ) := by
  have ht : leftCup.hom ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ) =
      (awPair A A A m 2 1 3 (by decide)).hom
        ((awPair A A A m 1 1 2 rfl).hom (φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ) := by
    let ab : A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1) ⟶
        A.obj (SimplexCategory.mk 2) := awPair A A A m 1 1 2 rfl
    let step : A.obj (SimplexCategory.mk 2) ⊗ A.obj (SimplexCategory.mk 1) ⟶
        A.obj (SimplexCategory.mk 3) := awPair A A A m 2 1 3 (by decide)
    let t : (A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1)) ⊗
        A.obj (SimplexCategory.mk 1) ⟶
        A.obj (SimplexCategory.mk 2) ⊗ A.obj (SimplexCategory.mk 1) :=
      ab ⊗ₘ 𝟙 (A.obj (SimplexCategory.mk 1))
    let z : (Coeff (SimplexCategory.mk 1) ⊗[ℤ] Coeff (SimplexCategory.mk 1)) ⊗[ℤ]
        Coeff (SimplexCategory.mk 1) := (φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ
    have hcomp : leftCup.hom z =
        (step ≫ 𝟙 (A.obj (SimplexCategory.mk 3))).hom (t.hom z) := by
      change (t ≫ (step ≫ 𝟙 (A.obj (SimplexCategory.mk 3)))).hom z = _
      exact congrArg
        (fun f : ((Coeff (SimplexCategory.mk 1) ⊗[ℤ] Coeff (SimplexCategory.mk 1)) ⊗[ℤ]
          Coeff (SimplexCategory.mk 1)) →ₗ[ℤ] Coeff (SimplexCategory.mk 3) => f z)
        (ModuleCat.hom_comp t (step ≫ 𝟙 (A.obj (SimplexCategory.mk 3))))
    have hid : (step ≫ 𝟙 (A.obj (SimplexCategory.mk 3))).hom (t.hom z) =
        step.hom (t.hom z) := by
      rw [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    have htensor : t.hom z = ab.hom (φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ := by
      change (ab ⊗ₘ 𝟙 (A.obj (SimplexCategory.mk 1))).hom
        ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ) = _
      rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
        ModuleCat.hom_id, LinearMap.id_apply]
    exact hcomp.trans (hid.trans (congrArg step.hom htensor))
  calc
    (leftCup.hom ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ)) coloring₄ =
        ((awPair A A A m 2 1 3 (by decide)).hom
          ((awPair A A A m 1 1 2 rfl).hom (φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ)) coloring₄ :=
      congrArg (fun f : Coeff (SimplexCategory.mk 3) => f coloring₄) ht
    _ = ((awPair A A A m 1 1 2 rfl).hom (φ ⊗ₜ[ℤ] ψ))
          (precolor (frontInclusion 2 1 3 (by decide)) coloring₄) *
          χ (precolor (backInclusion 2 1 3 (by decide)) coloring₄) :=
      aw_apply 2 1 3 (by decide) _ χ coloring₄
    _ = (φ (precolor (frontInclusion 1 1 2 rfl)
          (precolor (frontInclusion 2 1 3 (by decide)) coloring₄)) *
          ψ (precolor (backInclusion 1 1 2 rfl)
            (precolor (frontInclusion 2 1 3 (by decide)) coloring₄))) *
          χ (precolor (backInclusion 2 1 3 (by decide)) coloring₄) :=
      congrArg (fun z : ℤ => z * χ
        (precolor (backInclusion 2 1 3 (by decide)) coloring₄))
        (aw_apply 1 1 2 rfl φ ψ
          (precolor (frontInclusion 2 1 3 (by decide)) coloring₄))
    _ = 238 := by decide

-- The two degree-one face maps act differently on this actual coloring module.
example :
    ((A.map (frontInclusion 1 1 2 (by decide))).hom φ) coloring₃ = (2 : ℤ) ∧
      ((A.map (backInclusion 1 1 2 (by decide))).hom φ) coloring₃ = (5 : ℤ) := by
  constructor <;> decide

-- Correct overlapping front/back windows evaluate φ(0,1) ψ(1,2), not exchanged windows.
example : ((awPair A A A m 1 1 2 (by decide)).hom (φ ⊗ₜ[ℤ] ψ)) coloring₃ = (14 : ℤ) :=
  (aw_apply 1 1 2 (by decide) φ ψ coloring₃).trans (by decide)

example : (exchanged.hom (φ ⊗ₜ[ℤ] ψ)) coloring₃ = (15 : ℤ) := exchanged_apply

-- A face-order regression changes the actual categorical pairing.
example : awPair A A A m 1 1 2 (by decide) ≠ exchanged := by
  intro h
  have hv := congrArg
    (fun f : A.obj (SimplexCategory.mk 1) ⊗ A.obj (SimplexCategory.mk 1) ⟶
      A.obj (SimplexCategory.mk 2) => (f.hom (φ ⊗ₜ[ℤ] ψ)) coloring₃) h
  have hl : ((awPair A A A m 1 1 2 (by decide)).hom (φ ⊗ₜ[ℤ] ψ)) coloring₃ = (14 : ℤ) :=
    (aw_apply 1 1 2 (by decide) φ ψ coloring₃).trans (by decide)
  have hbad : (14 : ℤ) = 15 := hl.symm.trans (hv.trans exchanged_apply)
  exact (by decide : (14 : ℤ) ≠ 15) hbad

-- Both public Mono instances feed the shared coface-comparison naturality route.
example :
    (A.map (frontInclusion 1 1 2 (by decide)) ⊗ₘ
        A.map (frontInclusion 1 1 2 (by decide))) ≫ m 2 =
      m 1 ≫ A.map (frontInclusion 1 1 2 (by decide)) :=
  pairing_naturality_mono A A A m pair_coface (frontInclusion 1 1 2 (by decide))

example :
    (A.map (backInclusion 1 1 2 (by decide)) ⊗ₘ
        A.map (backInclusion 1 1 2 (by decide))) ≫ m 2 =
      m 1 ≫ A.map (backInclusion 1 1 2 (by decide)) :=
  pairing_naturality_mono A A A m pair_coface (backInclusion 1 1 2 (by decide))

-- All three positive degrees are one; the associativity square is earned pointwise.
example : leftCup = rightCup := cup_assoc

example : (leftCup.hom ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ)) coloring₄ = (238 : ℤ) :=
  leftCup_value

-- This evaluation uses awPair_assoc on the nonconstant object, with DL = DR = A and e = id.
example : (rightCup.hom ((φ ⊗ₜ[ℤ] ψ) ⊗ₜ[ℤ] χ)) coloring₄ = (238 : ℤ) := by
  rw [← cup_assoc]
  exact leftCup_value


open AlgebraicTopology

-- The second differential has the negative sign in bidegree (1, 1).
set_option backward.isDefEq.respectTransparency.types false in
example [MonoidalPreadditive C] :
    AlgebraicTopology.CosimplicialCup.awPair A A A m 1 1 2 rfl ≫
        AlternatingCofaceMapComplex.objD A 2 =
      ((AlternatingCofaceMapComplex.objD A 1 ⊗ₘ 𝟙 (A.obj (SimplexCategory.mk 1))) ≫
        AlgebraicTopology.CosimplicialCup.awPair A A A m 2 1 3 (by decide)) -
      ((𝟙 (A.obj (SimplexCategory.mk 1)) ⊗ₘ AlternatingCofaceMapComplex.objD A 1) ≫
        AlgebraicTopology.CosimplicialCup.awPair A A A m 1 2 3 (by decide)) := by
  simpa only [AlgebraicTopology.CosimplicialCup.awPair, Nat.reduceAdd, pow_one,
    neg_one_zsmul, sub_eq_add_neg] using
    AlgebraicTopology.CosimplicialCup.awPair_leibniz A A A m pair_coface 1 1

-- The new constructor acts by the original product on the same nonconstant coloring.
set_option backward.isDefEq.respectTransparency.types false in
example [MonoidalPreadditive C] :
    (((AlgebraicTopology.CosimplicialCup.awCochainGradedPairing A A A m pair_coface).pair 1 1).hom
      (φ ⊗ₜ[ℤ] ψ)) coloring₃ = (14 : ℤ) :=
  (aw_apply 1 1 2 (by decide) φ ψ coloring₃).trans (by decide)

end CosimplicialCupColoringTests

section Naturality

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

-- The original three natural transformations are instances of the Main coface comparison.
set_option backward.isDefEq.respectTransparency.types false in
example {A A' B B' D D' : CosimplicialObject C}
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶
      D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶
      D'.obj (SimplexCategory.mk n))
    (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D')
    (hm : ∀ n, (f.app (SimplexCategory.mk n) ⊗ₘ g.app (SimplexCategory.mk n)) ≫ m' n =
      m n ≫ h.app (SimplexCategory.mk n)) (p q : ℕ) :
    (f.app (SimplexCategory.mk p) ⊗ₘ g.app (SimplexCategory.mk q)) ≫
        AlgebraicTopology.CosimplicialCup.awPair A' B' D' m' p q (p + q) rfl =
      AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
        h.app (SimplexCategory.mk (p + q)) := by
  let compare {X Y : CosimplicialObject C} (k : X ⟶ Y) :
      AlgebraicTopology.CosimplicialCup.CofaceComparison X Y :=
    { app := fun n => k.app (SimplexCategory.mk n)
      coface := fun _ i => k.naturality (SimplexCategory.δ i) }
  exact AlgebraicTopology.CosimplicialCup.awPair_cofaceComparison
    (compare f) (compare g) (compare h) m m' hm p q (p + q) rfl

end Naturality
