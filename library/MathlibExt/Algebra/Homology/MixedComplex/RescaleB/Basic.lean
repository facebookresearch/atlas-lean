/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesConstruction

/-!
# Integer rescaling of a mixed operator

Multiplying the degree-one operator by an integer preserves the mixed-complex equations.
Maps into a rescaled target express the compatibility needed for operators which change
the weight of `B`, with unchanged underlying chain maps. Rescaling multiplies the cycle
and homology operators by the same integer.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive

universe u₁ v₁

namespace MixedComplex

section Rescaling

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- Rescale only the degree-one mixed operator. -/
@[implicit_reducible]
def rescaleBFunctor (a : ℤ) : MixedComplex C ⥤ MixedComplex C where
  obj M :=
    { underlying := M.underlying
      B n := a • M.B n
      B_sq n := by
        rw [zsmul_comp, comp_zsmul, M.B_sq, smul_zero, smul_zero]
      B_b_zero := by
        rw [zsmul_comp, M.B_b_zero, smul_zero]
      anticomm n := by
        rw [zsmul_comp, comp_zsmul, ← smul_add, M.anticomm, smul_zero] }
  map f :=
    { underlying := f.underlying
      comm_B' n := by rw [comp_zsmul, zsmul_comp, f.comm_B] }
  map_id M := by
    apply hom_ext
    rfl
  map_comp f g := by
    apply hom_ext
    rfl

@[simp]
theorem rescaleBFunctor_obj_underlying (a : ℤ) (M : MixedComplex C) :
    ((rescaleBFunctor a).obj M).underlying = M.underlying :=
  rfl

@[simp]
theorem rescaleBFunctor_obj_B (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).B n = a • M.B n :=
  rfl

@[simp]
theorem rescaleBFunctor_map_underlying (a : ℤ) {M N : MixedComplex C} (f : M ⟶ N) :
    ((rescaleBFunctor a).map f).underlying = f.underlying :=
  rfl

instance (a : ℤ) : (rescaleBFunctor (C := C) a).Additive where
  map_add := by intros; apply hom_ext; rfl

instance (a : ℤ) : (rescaleBFunctor (C := C) a).Faithful where
  map_injective {M N f g} h := by
    have hUnderlying := congrArg
      (fun k : (rescaleBFunctor a).obj M ⟶ (rescaleBFunctor a).obj N => k.underlying) h
    exact hom_ext f g hUnderlying

/-- Rescaling by one retains the mixed complex and its underlying maps. -/
@[implicit_reducible]
def rescaleBFunctorOneIso : rescaleBFunctor (C := C) 1 ≅ 𝟭 (MixedComplex C) :=
  NatIso.ofComponents (fun M =>
    { hom := { underlying := 𝟙 M.underlying, comm_B' := by intro n; simp }
      inv := { underlying := 𝟙 M.underlying, comm_B' := by intro n; simp }
      hom_inv_id := by apply hom_ext; simp
      inv_hom_id := by apply hom_ext; simp }) (by
    intro M N f
    apply hom_ext
    simp)

/-- Successive integer rescalings multiply their factors. -/
@[implicit_reducible]
def rescaleBFunctorCompIso (a b : ℤ) :
    rescaleBFunctor (C := C) a ⋙ rescaleBFunctor b ≅ rescaleBFunctor (b * a) :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { underlying := 𝟙 M.underlying
          comm_B' := by intro n; simp [mul_smul] }
      inv :=
        { underlying := 𝟙 M.underlying
          comm_B' := by intro n; simp [mul_smul] }
      hom_inv_id := by apply hom_ext; simp
      inv_hom_id := by apply hom_ext; simp }) (by
    intro M N f
    apply hom_ext
    simp)

/-- Compose maps whose targets carry rescaled mixed operators. Their underlying chain
maps compose in the original complexes. -/
@[implicit_reducible]
def rescaledHomComp {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (g : N ⟶ (rescaleBFunctor b).obj P) :
    M ⟶ (rescaleBFunctor (a * b)).obj P :=
  f ≫ (rescaleBFunctor a).map g ≫ (rescaleBFunctorCompIso b a).hom.app P

@[simp]
theorem rescaledHomComp_underlying {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (g : N ⟶ (rescaleBFunctor b).obj P) :
    (rescaledHomComp f g).underlying = f.underlying ≫ g.underlying := by
  let f₀ : M.underlying ⟶ N.underlying := f.underlying
  let g₀ : N.underlying ⟶ P.underlying := g.underlying
  change f₀ ≫ (g₀ ≫ 𝟙 P.underlying) = f₀ ≫ g₀
  exact congrArg (fun k : N.underlying ⟶ P.underlying => f₀ ≫ k) (Category.comp_id g₀)

end Rescaling

section Abelian

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- Rescaling the mixed operator rescales its induced cycle map, with unchanged cycle objects. -/
@[simp]
theorem cyclesB_rescaleBFunctor (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).cyclesB n = a • M.cyclesB n := by
  let N := (rescaleBFunctor a).obj M
  let ι := M.underlying.iCycles n
  let ι' := M.underlying.iCycles (n + 1)
  apply (cancel_mono ι').1
  have hScaled : N.cyclesB n ≫ ι' = ι ≫ (a • M.B n) :=
    N.cyclesB_iCycles n
  have hScalar : (a • M.cyclesB n) ≫ ι' = ι ≫ (a • M.B n) :=
    Eq.trans (zsmul_comp (M.cyclesB n) ι' a)
      (Eq.trans (congrArg (fun k : M.underlying.cycles n ⟶ M.underlying.X (n + 1) =>
        a • k) (M.cyclesB_iCycles n)) (comp_zsmul ι (M.B n) a).symm)
  exact Eq.trans hScaled hScalar.symm

/-- Rescaling the mixed operator rescales the actual homology operator. -/
@[simp]
theorem homologyB_rescaleBFunctor (a : ℤ) (M : MixedComplex C) (n : ℕ) :
    ((rescaleBFunctor a).obj M).homologyB n = a • M.homologyB n := by
  let N := (rescaleBFunctor a).obj M
  let π := M.underlying.homologyπ n
  let π' := M.underlying.homologyπ (n + 1)
  apply (cancel_epi π).1
  have hScaled : π ≫ N.homologyB n = (a • M.cyclesB n) ≫ π' :=
    Eq.trans (N.homologyπ_homologyB n)
      (congrArg (fun k : M.underlying.cycles n ⟶ M.underlying.cycles (n + 1) => k ≫ π')
        (cyclesB_rescaleBFunctor a M n))
  have hScalar : π ≫ (a • M.homologyB n) = (a • M.cyclesB n) ≫ π' :=
    Eq.trans (comp_zsmul π (M.homologyB n) a)
      (Eq.trans (congrArg (fun k : M.underlying.cycles n ⟶ M.underlying.homology (n + 1) =>
        a • k) (M.homologyπ_homologyB n)) (zsmul_comp (M.cyclesB n) π' a).symm)
  exact Eq.trans hScaled hScalar.symm

/-- A map into a rescaled target retains its integer weight on homology. -/
@[reassoc]
theorem rescaledHom_homologyB_naturality {M N : MixedComplex C} {a : ℤ}
    (f : M ⟶ (rescaleBFunctor a).obj N) (n : ℕ) :
    HomologicalComplex.homologyMap f.underlying n ≫ (a • N.homologyB n) =
      M.homologyB n ≫ HomologicalComplex.homologyMap f.underlying (n + 1) := by
  have hNat :=
    M.homologyB_naturality n f
  exact Eq.trans
    (congrArg (fun k : N.underlying.homology n ⟶ N.underlying.homology (n + 1) =>
      HomologicalComplex.homologyMap f.underlying n ≫ k)
      (homologyB_rescaleBFunctor a N n).symm) hNat

end Abelian

end MixedComplex
