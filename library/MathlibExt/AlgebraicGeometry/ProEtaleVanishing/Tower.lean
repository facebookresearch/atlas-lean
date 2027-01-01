/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Bockstein
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.ExtProduct
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Replete
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `ℓ`-divisible towers in `ℓ`-adic cohomology vanish

If `x i ∈ H^n(X, ℤ_ℓ)` satisfy `ℓ • x (i + 1) = x i` for all `i`, then `x 0 = 0`.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.MathlibExt.AlgebraicGeometry.EllAdicCohomology

section Product

variable (X : Scheme.{u}) (J A : Type) [TopologicalSpace A] [AddCommGroup A]
  [IsTopologicalAddGroup A]

-- Evaluation at `j`, as a continuous additive map `(J → A) → A`.
def evalCont (j : J) : (J → A) →ₜ+ A where
  toAddMonoidHom := Pi.evalAddMonoidHom (fun _ ↦ A) j
  continuous_toFun := continuous_apply j

-- The fan `C(-, J → A) ⟶ C(-, A)` given by the evaluations.
def piFan : Fan (fun _ : J ↦ contSheaf X A) :=
  Fan.mk (contSheaf X (J → A)) fun j ↦ contMap X (evalCont J A j)

-- `C(-, J → A)` is the product of the sheaves `C(-, A)`.
def isLimitPiFan : IsLimit (piFan X J A) := by
  refine isLimitOfReflects (sheafToPresheaf _ _) ?_
  refine evaluationJointlyReflectsLimits _ fun U ↦ ?_
  let ev : ∀ (s : Cone (Discrete.functor (fun _ : J ↦ contSheaf X A) ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj U)) (x : s.pt) (j : J), C(U.unop.left, A) := fun s x j ↦
    ((s.π.app ⟨j⟩).hom x).down
  exact
    { lift := fun s ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ ULift.up (show C(U.unop.left, J → A) from
            ⟨fun u j ↦ ev s x j u, continuous_pi fun j ↦ (ev s x j).continuous⟩)
          map_zero' := by
            apply ULift.ext
            refine ContinuousMap.ext fun u ↦ funext fun j ↦ ?_
            have h : ev s 0 j = 0 := congrArg ULift.down (map_zero (s.π.app ⟨j⟩).hom)
            exact congrArg (fun t : C(U.unop.left, A) ↦ t u) h
          map_add' := fun x y ↦ by
            apply ULift.ext
            refine ContinuousMap.ext fun u ↦ funext fun j ↦ ?_
            have h : ev s (x + y) j = ev s x j + ev s y j :=
              congrArg ULift.down (map_add (s.π.app ⟨j⟩).hom x y)
            exact congrArg (fun t : C(U.unop.left, A) ↦ t u) h }
      fac := fun s j ↦ by
        ext x
        rfl
      uniq := fun s m hm ↦ by
        ext x
        apply ULift.ext
        refine ContinuousMap.ext fun u ↦ funext fun j ↦ ?_
        have h := congrArg (fun t ↦ (ConcreteCategory.hom t) x) (hm ⟨j⟩)
        exact congrArg (fun t : ULift C(U.unop.left, A) ↦ t.down u) h }

end Product

variable (ℓ : ℕ) [Fact ℓ.Prime]

-- The map `(zᵢ) ↦ (zᵢ - ℓ zᵢ₊₁)` on sequences of `ℓ`-adic integers.
def shiftDiff : (ℕ → ℤ_[ℓ]) →ₜ+ (ℕ → ℤ_[ℓ]) where
  toFun z i := z i - ℓ * z (i + 1)
  map_zero' := by
    funext i
    simp
  map_add' z w := by
    funext i
    simp only [Pi.add_apply]
    ring
  continuous_toFun := continuous_pi fun i ↦
    (continuous_apply i).sub (continuous_const.mul (continuous_apply (i + 1)))

theorem norm_pow_mul_le (z : ℕ → ℤ_[ℓ]) (j : ℕ) :
    ‖(ℓ : ℤ_[ℓ]) ^ j * z j‖ ≤ ((ℓ : ℝ)⁻¹) ^ j := by
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem summable_inv_pow : Summable fun j : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ j :=
  summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))

theorem summable_pow_mul (z : ℕ → ℤ_[ℓ]) : Summable fun j ↦ (ℓ : ℤ_[ℓ]) ^ j * z j :=
  Summable.of_norm_bounded (summable_inv_pow ℓ) (norm_pow_mul_le ℓ z)

-- The map `(zᵢ) ↦ ∑ᵢ ℓⁱ zᵢ` on sequences of `ℓ`-adic integers.
def powSum : (ℕ → ℤ_[ℓ]) →ₜ+ ℤ_[ℓ] where
  toFun z := ∑' j, (ℓ : ℤ_[ℓ]) ^ j * z j
  map_zero' := by simp
  map_add' z w := by
    simp only [Pi.add_apply, mul_add]
    exact (summable_pow_mul ℓ z).tsum_add (summable_pow_mul ℓ w)
  continuous_toFun := continuous_tsum
    (fun j ↦ continuous_const.mul (continuous_apply j)) (summable_inv_pow ℓ)
    fun j z ↦ norm_pow_mul_le ℓ z j

-- `∑ᵢ ℓⁱ (zᵢ - ℓ zᵢ₊₁) = z₀`.
theorem powSum_comp_shiftDiff : (powSum ℓ).comp (shiftDiff ℓ) = evalCont ℕ ℤ_[ℓ] 0 := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  change ∑' j, (ℓ : ℤ_[ℓ]) ^ j * (z j - ℓ * z (j + 1)) = z 0
  have h1 : ∀ j, (ℓ : ℤ_[ℓ]) ^ j * (z j - ℓ * z (j + 1)) =
      (ℓ : ℤ_[ℓ]) ^ j * z j - (ℓ : ℤ_[ℓ]) ^ (j + 1) * z (j + 1) := fun j ↦ by ring
  simp only [h1]
  have h2 := summable_pow_mul ℓ z
  rw [h2.tsum_sub ((summable_nat_add_iff 1).2 h2), h2.tsum_eq_zero_add]
  simp

theorem evalCont_comp_shiftDiff (i : ℕ) :
    (evalCont ℕ ℤ_[ℓ] i).comp (shiftDiff ℓ) =
      evalCont ℕ ℤ_[ℓ] i - (scalarCoefficient ℓ (ℓ : ℤ_[ℓ])).comp (evalCont ℕ ℤ_[ℓ] (i + 1)) :=
  rfl

-- `H^n(X, ℤ_ℓ)` has no nonzero `ℓ`-divisible towers: if `ℓ x_{i + 1} = x_i` for all `i`, then `x_0
-- = 0`.
theorem eq_zero_of_tower (X : Scheme.{u}) (n : ℕ) (x : ℕ → X.EllAdicCohomology ℓ n)
    (h : ∀ i, ℓ • x (i + 1) = x i) : x 0 = 0 := by
  let x' : ℕ → (contSheaf X ℤ_[ℓ]).H n := x
  have hb : Function.Bijective fun (y : (contSheaf X (ℕ → ℤ_[ℓ])).H n) (i : ℕ) ↦
      Sheaf.H.map (contMap X (evalCont ℕ ℤ_[ℓ] i)) n y := Abelian.Ext.bijective_compProj_of_isLimit
    (fun F G f hf ↦ epi_piMap X f hf)
    ((constantSheaf (ProEt.topology X) AddCommGrpCat.{u + 1}).obj (.of (ULift ℤ))) n
    (piFan X ℕ ℤ_[ℓ]) (isLimitPiFan X ℕ ℤ_[ℓ])
  obtain ⟨y, hy⟩ := hb.2 x'
  have hy' : ∀ i, Sheaf.H.map (contMap X (evalCont ℕ ℤ_[ℓ] i)) n y = x' i := fun i ↦
    congrFun hy i
  have h0 : Sheaf.H.map (contMap X (shiftDiff ℓ)) n y = 0 := by
    refine hb.1 (funext fun i ↦ ?_)
    change Sheaf.H.map (contMap X (evalCont ℕ ℤ_[ℓ] i)) n _ =
      Sheaf.H.map (contMap X (evalCont ℕ ℤ_[ℓ] i)) n 0
    rw [map_zero, ← Sheaf.H.map_comp_apply, ← contMap_comp, evalCont_comp_shiftDiff]
    have h1 : contMap X (evalCont ℕ ℤ_[ℓ] i -
        (scalarCoefficient ℓ (ℓ : ℤ_[ℓ])).comp (evalCont ℕ ℤ_[ℓ] (i + 1))) +
        contMap X (evalCont ℕ ℤ_[ℓ] (i + 1)) ≫ contMap X (scalarCoefficient ℓ (ℓ : ℤ_[ℓ])) =
          contMap X (evalCont ℕ ℤ_[ℓ] i) := by
      rw [← contMap_comp, ← contMap_add, sub_add_cancel]
    have h2 := congrArg (fun t ↦ Sheaf.H.map t n y) h1
    simp only [Sheaf.H.map_add_apply, Sheaf.H.map_comp_apply, hy', map_scalar_natCast] at h2
    exact add_eq_right.1 (h2.trans (h i).symm)
  have h3 : contMap X (evalCont ℕ ℤ_[ℓ] 0) =
      contMap X (shiftDiff ℓ) ≫ contMap X (powSum ℓ) := by
    rw [← contMap_comp, powSum_comp_shiftDiff]
  have h4 := hy' 0
  rw [h3, Sheaf.H.map_comp_apply, h0, map_zero] at h4
  exact h4.symm

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
