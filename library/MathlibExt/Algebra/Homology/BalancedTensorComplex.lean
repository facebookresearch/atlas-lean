/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor

/-!
# The balanced tensor complex

For an integer-graded cochain complex `M` of right modules and an integer-graded cochain complex
`N` of left modules over a ring `R`, the balanced tensor complex has in degree `n` the direct sum
of the balanced tensor products `M^p ⊗_R N^q` with `p + q = n`, as abelian groups. Its
differential sends `m ⊗ x` with `m ∈ M^p` to `d_M m ⊗ x + (-1)^p m ⊗ d_N x`.

On each summand the two parts of the differential are the maps of balanced tensor products
induced by `d_M` in the first factor and by `d_N` in the second; the square of the differential
vanishes on pure tensors because `d_M` and `d_N` square to zero and the two mixed terms carry
the opposite signs `(-1)^(p+1)` and `(-1)^p`.

The definitions keep the full names of the wanted statement they provide.
-/

@[expose] public noncomputable section

namespace WantedExt.CategoryTheory.BalancedTensorComplexWanted

open _root_.CategoryTheory
open scoped DirectSum

universe u v w

/-- The balanced tensor of the two degree objects, over the integer ground ring. -/
abbrev component (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (p q : ℤ) :=
  ((ModuleCat.BalancedTensor.functor ℤ R (M.X p).carrier).obj (N.X q)).carrier

/-- The direct sum of balanced components in total degree `n`. -/
abbrev degree (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ) :=
  ⨁ i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, component R M N i.1.1 i.1.2

/-- For $m\in M^p$, $x\in N^q$ and $p+q=n$, this is the element of the degree-$n$ direct sum
with $m\otimes_R x$ in summand $(p,q)$ and zero in every other summand. -/
def pure (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) (p q n : ℤ) (h : p + q = n)
    (m : (M.X p).carrier) (x : (N.X q).carrier) : degree R M N n := by
  letI : Module ℤ (N.X q).carrier :=
    Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact DirectSum.lof ℤ _ _ ⟨(p, q), h⟩
    (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m x)

section Construction

variable (R : Type u) [Ring R] (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
  (N : CochainComplex (ModuleCat.{w} R) ℤ)

/-- The differential of `M` in the first factor of one balanced component. -/
def firstMap (p q : ℤ) : component R M N p q →ₗ[ℤ] component R M N (p + 1) q := by
  letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact TensorProduct.Balanced.map (M.d p (p + 1)).hom.toAddMonoidHom.toIntLinearMap
    LinearMap.id (fun r m => (M.d p (p + 1)).hom.map_smul (MulOpposite.op r) m) (fun _ _ => rfl)

/-- The differential of `N` in the second factor of one balanced component. -/
def secondMap (p q : ℤ) : component R M N p q →ₗ[ℤ] component R M N p (q + 1) :=
  (ModuleCat.BalancedTensor.map ℤ R (M.X p).carrier (N.d q (q + 1))).hom

theorem firstMap_mk (p q : ℤ) (m : (M.X p).carrier) (x : (N.X q).carrier) :
    letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
    firstMap R M N p q (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m x) =
      TensorProduct.Balanced.mk ℤ R (M.X (p + 1)).carrier (N.X q).carrier
        ((M.d p (p + 1)).hom m) x := by
  let : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact TensorProduct.Balanced.map_mk _ _ _ _ m x

theorem secondMap_mk (p q : ℤ) (m : (M.X p).carrier) (x : (N.X q).carrier) :
    letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
    letI : Module ℤ (N.X (q + 1)).carrier :=
      Module.compHom (N.X (q + 1)).carrier (algebraMap ℤ R)
    secondMap R M N p q (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m x) =
      TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X (q + 1)).carrier m
        ((N.d q (q + 1)).hom x) :=
  ModuleCat.BalancedTensor.map_mk ℤ R (M.X p).carrier (N.d q (q + 1)) m x

/-- The differential on one summand of total degree `n`. -/
def summandMap (n : ℤ) (i : {pq : ℤ × ℤ // pq.1 + pq.2 = n}) :
    component R M N i.1.1 i.1.2 →ₗ[ℤ] degree R M N (n + 1) :=
  DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n + 1} (fun j => component R M N j.1.1 j.1.2)
      ⟨(i.1.1 + 1, i.1.2), by have h := i.2; dsimp only at h ⊢; omega⟩ ∘ₗ
    firstMap R M N i.1.1 i.1.2 +
  ((i.1.1.negOnePow : ℤ) •
    (DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n + 1} (fun j => component R M N j.1.1 j.1.2)
      ⟨(i.1.1, i.1.2 + 1), by have h := i.2; dsimp only at h ⊢; omega⟩ ∘ₗ
    secondMap R M N i.1.1 i.1.2))

/-- The differential of the balanced tensor complex in degree `n`. -/
def differential (n : ℤ) : degree R M N n →ₗ[ℤ] degree R M N (n + 1) :=
  DirectSum.toModule ℤ _ _ (summandMap R M N n)

theorem apply_aux {V W X Y : Type*} [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid X]
    [AddCommMonoid Y] [Module ℤ V] [Module ℤ W] [Module ℤ X] [Module ℤ Y]
    (a : W →ₗ[ℤ] X) (f : V →ₗ[ℤ] W) (b : Y →ₗ[ℤ] X) (g : V →ₗ[ℤ] Y) (c : ℤ) (y : V) :
    (a ∘ₗ f + c • (b ∘ₗ g)) y = a (f y) + c • b (g y) :=
  rfl

theorem summandMap_mk (p q n : ℤ) (h : p + q = n) (m : (M.X p).carrier)
    (x : (N.X q).carrier) :
    letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
    letI : Module ℤ (N.X (q + 1)).carrier :=
      Module.compHom (N.X (q + 1)).carrier (algebraMap ℤ R)
    summandMap R M N n ⟨(p, q), h⟩
        (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m x) =
      DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n + 1}
          (fun j => component R M N j.1.1 j.1.2) ⟨(p + 1, q), by omega⟩
          (TensorProduct.Balanced.mk ℤ R (M.X (p + 1)).carrier (N.X q).carrier
            ((M.d p (p + 1)).hom m) x) +
        (p.negOnePow : ℤ) • DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n + 1}
          (fun j => component R M N j.1.1 j.1.2) ⟨(p, q + 1), by omega⟩
          (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X (q + 1)).carrier m
            ((N.d q (q + 1)).hom x)) := by
  refine (apply_aux _ _ _ _ _ _).trans ?_
  rw [firstMap_mk, secondMap_mk]
  rfl

theorem differential_pure (p q n : ℤ) (h : p + q = n) (m : (M.X p).carrier)
    (x : (N.X q).carrier) :
    differential R M N n (pure R M N p q n h m x) =
      pure R M N (p + 1) q (n + 1) (by omega) ((M.d p (p + 1)).hom m) x +
        p.negOnePow • pure R M N p (q + 1) (n + 1) (by omega) m ((N.d q (q + 1)).hom x) := by
  rw [Units.smul_def]
  exact (DirectSum.toModule_lof ℤ _ _).trans (summandMap_mk R M N p q n h m x)

theorem dd_aux {X Y Z : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [Module ℤ X] [Module ℤ Y] [Module ℤ Z] (D₀ : X →ₗ[ℤ] Y) (D : Y →ₗ[ℤ] Z) (a₀ : X)
    (a₁ a₂ : Y) (b₁ c b₂ : Z) (e₀ e₁ : ℤ) (h₀ : D₀ a₀ = a₁ + e₀ • a₂)
    (hA : D a₁ = b₁ + e₁ • c) (hB : D a₂ = c + e₀ • b₂) (hb₁ : b₁ = 0) (hb₂ : b₂ = 0)
    (he : e₁ = -e₀) : D (D₀ a₀) = 0 := by
  subst hb₁ hb₂ he
  rw [h₀, map_add, LinearMap.map_smul, hA, hB, smul_zero, add_zero, zero_add,
    ← add_smul, neg_add_cancel, zero_smul]

theorem apply_zero_left_aux {U V W X : Type*} [AddCommMonoid U] [AddCommMonoid V]
    [AddCommMonoid W] [AddCommMonoid X] [Module ℤ U] [Module ℤ V] [Module ℤ W] [Module ℤ X]
    (L : W →ₗ[ℤ] X) (B : V →ₗ[ℤ] U →ₗ[ℤ] W) (x : U) : L (B 0 x) = 0 := by
  simp

theorem apply_zero_right_aux {U V W X : Type*} [AddCommMonoid U] [AddCommMonoid V]
    [AddCommMonoid W] [AddCommMonoid X] [Module ℤ U] [Module ℤ V] [Module ℤ W] [Module ℤ X]
    (L : W →ₗ[ℤ] X) (B : V →ₗ[ℤ] U →ₗ[ℤ] W) (m : V) : L (B m 0) = 0 := by
  simp

theorem lof_mk_eq_zero_left (p q n : ℤ) (h : p + q = n) (x : (N.X q).carrier) :
    letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
    DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n} (fun j => component R M N j.1.1 j.1.2)
      ⟨(p, q), h⟩ (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier 0 x) = 0 := by
  let : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact apply_zero_left_aux _ _ x

theorem lof_mk_eq_zero_right (p q n : ℤ) (h : p + q = n) (m : (M.X p).carrier) :
    letI : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
    DirectSum.lof ℤ {pq : ℤ × ℤ // pq.1 + pq.2 = n} (fun j => component R M N j.1.1 j.1.2)
      ⟨(p, q), h⟩ (TensorProduct.Balanced.mk ℤ R (M.X p).carrier (N.X q).carrier m 0) = 0 := by
  let : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
  exact apply_zero_right_aux _ _ m

theorem differential_comp_differential (n : ℤ) :
    differential R M N (n + 1) ∘ₗ differential R M N n = 0 := by
  apply DirectSum.linearMap_ext
  rintro ⟨⟨p, q⟩, h⟩
  let : Module ℤ (N.X q).carrier := Module.compHom (N.X q).carrier (algebraMap ℤ R)
  apply TensorProduct.Balanced.hom_ext
  intro m x
  have hM : (M.d (p + 1) (p + 1 + 1)).hom ((M.d p (p + 1)).hom m) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  have hN : (N.d (q + 1) (q + 1 + 1)).hom ((N.d q (q + 1)).hom x) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  exact dd_aux (differential R M N n) (differential R M N (n + 1)) _ _ _ _ _ _ _ _
    ((DirectSum.toModule_lof ℤ _ _).trans (summandMap_mk R M N p q n h m x))
    ((DirectSum.toModule_lof ℤ _ _).trans
      (summandMap_mk R M N (p + 1) q (n + 1) (by omega) ((M.d p (p + 1)).hom m) x))
    ((DirectSum.toModule_lof ℤ _ _).trans
      (summandMap_mk R M N p (q + 1) (n + 1) (by omega) m ((N.d q (q + 1)).hom x)))
    (hM ▸ lof_mk_eq_zero_left R M N (p + 1 + 1) q (n + 1 + 1) (by omega) x)
    (hN ▸ lof_mk_eq_zero_right R M N p (q + 1 + 1) (n + 1 + 1) (by omega) m)
    (by rw [Int.negOnePow_succ, Units.val_neg])

/-- The balanced tensor complex as a cochain complex of abelian groups. -/
def complex : CochainComplex (ModuleCat.{max v w} ℤ) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (degree R M N n))
    (fun n => ModuleCat.ofHom (differential R M N n))
    (fun n => ModuleCat.hom_ext (differential_comp_differential R M N n))

theorem complex_d (n : ℤ) :
    (complex R M N).d n (n + 1) = ModuleCat.ofHom (differential R M N n) :=
  CochainComplex.of_d (fun n => ModuleCat.of ℤ (degree R M N n))
    (fun n => ModuleCat.ofHom (differential R M N n)) n

end Construction

/-- The balanced tensor complex of integer-graded right and left modules over an arbitrary
ring. Its degree objects are the direct sums of the existing balancing quotients, and its
differential on a pure tensor with first degree `p` is `d_M m ⊗ x + (-1)^p m ⊗ d_N x`.
The input differentials are module-linear; the requested differential is a well-defined
map of abelian groups and squares to zero, as required by `CochainComplex`.
No commutativity, flatness, or boundedness hypothesis is needed for this construction.

Sources: Cartan and Eilenberg, *Homological Algebra* (1956), “Homology” and “Derived Functors
of Tensor Product and Hom”, https://doi.org/10.1515/9781400883844; Weibel,
*An Introduction to Homological Algebra* (1994), “Derived Functors”,
https://doi.org/10.1017/CBO9781139644136. -/
def balancedTensorComplex (R : Type u) [Ring R]
    (M : CochainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℤ)
    (N : CochainComplex (ModuleCat.{w} R) ℤ) :
    Σ C : CochainComplex (ModuleCat.{max v w} ℤ) ℤ,
      {e : ∀ n : ℤ, degree R M N n ≃ₗ[ℤ] (C.X n).carrier //
        ∀ (p q n : ℤ) (h : p + q = n)
          (m : (M.X p).carrier) (x : (N.X q).carrier),
          (C.d n (n + 1)).hom (e n (pure R M N p q n h m x)) =
            e (n + 1)
              (pure R M N (p + 1) q (n + 1) (by omega)
                ((M.d p (p + 1)).hom m) x) +
            p.negOnePow • e (n + 1)
              (pure R M N p (q + 1) (n + 1) (by omega)
                m ((N.d q (q + 1)).hom x))} :=
  ⟨complex R M N, ⟨fun n => LinearEquiv.refl ℤ (degree R M N n), fun p q n h m x =>
    (congrArg (fun f : (complex R M N).X n ⟶ (complex R M N).X (n + 1) =>
      f.hom (pure R M N p q n h m x)) (complex_d R M N n)).trans
      (differential_pure R M N p q n h m x)⟩⟩

end WantedExt.CategoryTheory.BalancedTensorComplexWanted
