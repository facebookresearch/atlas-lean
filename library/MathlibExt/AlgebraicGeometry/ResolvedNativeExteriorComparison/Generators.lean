/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.DegreeFlat
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Tensor
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The simplicial module of forms in term coordinates

For a simplicial de Rham model over a simplicial commutative algebra, transport the
termwise action through the given linear isomorphisms over the commutative base ring.
The generator equations imply semilinearity for every simplicial operator. If the
simplicial algebra is cofibrant, the module of one-forms is levelwise flat.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {p : ℕ} {n m : SimplexCategoryᵒᵖ}

/-- In simplicial degree `n` of a simplicial commutative `k`-algebra `R`, take the exterior
power of order `p` of the Kähler differentials over `k`, with scalars in `R.obj n`. -/
abbrev Term (R : SAlg k) (p : ℕ) (n : SimplexCategoryᵒᵖ) :=
  ↥(⋀[R.obj n]^p (Ω[R.obj n⁄k]))

/-- In any simplicial degree of a simplicial commutative algebra, a property of `p`-forms holds
for every form if it holds at zero and on all coefficient and differential generators and is
preserved by addition. This uses `exteriorPower.ιMulti_span_of_span` and
`KaehlerDifferential.span_range_derivation`. -/
@[elab_as_elim] theorem induction {P : Term R p n → Prop} (x : Term R p n)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ b, P (formGenerator R p n b)) : P x := by
  have hs := exteriorPower.ιMulti_span_of_span (R.obj n) p (Ω[R.obj n⁄k])
    (KaehlerDifferential.span_range_derivation k (R.obj n))
  have hx := hs.ge (show x ∈ (⊤ : Submodule (R.obj n) (Term R p n)) from Submodule.mem_top)
  suffices ∀ c : R.obj n, P (c • x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have h (i : Fin p) : ∃ a, KaehlerDifferential.D k (R.obj n) a = y i :=
      hy (Set.mem_range_self i)
    choose a ha using h
    intro c
    rw [show y = fun i => KaehlerDifferential.D k (R.obj n) (a i) from
      funext fun i => (ha i).symm]
    simpa [formGenerator] using gen (Fin.cons c a)
  | zero => simpa
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add]
    exact add _ _ (hx c) (hy c)
  | smul a x _ hx =>
    intro c
    rw [smul_smul]
    exact hx _

variable (M : SimplicialDRModel R)

/-- For a simplicial de Rham model over a simplicial commutative `k`-algebra, the
specified `k`-linear equivalence of degree-`n` simplices of `p`-forms with the exterior
power of order `p`. -/
def coord (p : ℕ) (n : SimplexCategoryᵒᵖ) :
    (M.forms p).obj n ≃ₗ[k] Term R p n :=
  (M.termIso p n).toLinearEquiv

/-- For a simplicial de Rham model over a simplicial commutative algebra, apply a simplicial
operator to `p`-forms in exterior coordinates. -/
def pull (p : ℕ) (f : n ⟶ m) : Term R p n →ₗ[k] Term R p m :=
  (coord M p m).toLinearMap.comp
    (((M.forms p).map f).hom.comp (coord M p n).symm.toLinearMap)

/-- The form model prescribes each pullback on all generators,
by `SimplicialDRModel.map_generator`. -/
theorem pull_generator (f : n ⟶ m) (b : Fin (p + 1) → R.obj n) :
    pull M p f (formGenerator R p n b) = formGenerator R p m (fun i => R.map f (b i)) :=
  M.map_generator p n m f b

private theorem scaled (a : R.obj n) (b : Fin (p + 1) → R.obj n) :
    a • (show Term R p n from formGenerator R p n b) =
      formGenerator R p n (Fin.cons (a * b 0) (fun i => b i.succ)) := by
  simp [formGenerator, smul_smul]

/-- For a simplicial de Rham model of a simplicial commutative algebra, restriction in term
coordinates is semilinear for the corresponding algebra map in every form degree. -/
theorem pull_smul (f : n ⟶ m) (a : R.obj n) (x : Term R p n) :
    pull M p f (a • x) = R.map f a • pull M p f x := by
  induction x using induction with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | gen b =>
    rw [scaled, pull_generator, pull_generator, scaled]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

/-- For a simplicial de Rham model over a simplicial commutative algebra, equip the simplicial
module of `p`-forms with the action transported from the exterior power by `AddEquiv.module`. -/
def family (p : ℕ) : Family R where
  val := M.forms p
  mod n := (coord M p n).toAddEquiv.module (R.obj n)
  tower n := (coord M p n).isScalarTower (R.obj n)
  map_smul {n m} f a x := by
    change (M.forms p).map f ((coord M p n).symm (a • coord M p n x)) =
      (coord M p m).symm (R.map f a • coord M p m ((M.forms p).map f x))
    apply (coord M p m).injective
    rw [LinearEquiv.apply_symm_apply]
    have h := pull_smul M f a (coord M p n x)
    simp only [pull, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h

/-- For a simplicial de Rham model over a simplicial commutative algebra, the coordinate
equivalence on `p`-forms with the transported action is linear over each algebra term by
`AddEquiv.linearEquiv`. -/
def equiv (p : ℕ) (n : SimplexCategoryᵒᵖ) :
    (family M p).val.obj n ≃ₗ[R.obj n] Term R p n :=
  (coord M p n).toAddEquiv.linearEquiv (R.obj n)

/-- For a simplicial de Rham model of a cofibrant simplicial commutative algebra, one-forms are
levelwise flat by `flat_differentials` and `Module.Flat.equiv_iff`. -/
theorem flat (hR : IsAlgebraCofibrant R) : (family M 1).Flat := by
  intro n
  exact (Module.Flat.equiv_iff ((equiv M 1 n).trans
    (exteriorPower.oneEquiv (R.obj n) (Ω[R.obj n⁄k])))).mpr (flat_differentials hR n.unop)

/-- In a simplicial de Rham model over a simplicial commutative algebra, applying the
coordinate equivalence after a simplicial operator on `p`-forms gives the pullback of the
original coordinates. -/
theorem equiv_map (p : ℕ) (f : n ⟶ m) (x : (family M p).val.obj n) :
    equiv M p m ((family M p).val.map f x) = pull M p f (equiv M p n x) := by
  change coord M p m ((M.forms p).map f x) = pull M p f (coord M p n x)
  simp only [pull, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
