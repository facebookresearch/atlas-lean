/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.RingTheory.Flat.Localization
import MathlibExt.Algebra.Homology.Functor

/-!
# Rational coefficients in singular homology

Rational homology is obtained by extending scalars in integral homology. This determines
its dimension without a freeness hypothesis and detects the kernel and cokernel of a map after
rationalization. We use ordinary singular homology valued in integral and rational modules.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.A,
  Theorem 3A.3 and Corollary 3A.4, p. 264, and Corollary 3A.6(a), p. 266. Page numbers here
  are those of that edition.
-/

open CategoryTheory Limits Functor HomologicalComplex TensorProduct

open scoped TensorProduct nonZeroDivisors

noncomputable section

namespace AlgebraicTopology.RationalHomology

local macro "Hℤ" : term => `(fun n : ℕ ↦
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ))
local macro "Hℚ" : term => `(fun n : ℕ ↦
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ))
private abbrev extendQ := ModuleCat.extendScalars.{0, 0, 0} (algebraMap ℤ ℚ)

private instance instPreservesFiniteLimitsExtendQ : PreservesFiniteLimits extendQ :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat ℚ ℤ⁰))

-- Compare homology before and after changing the coefficient category on singular simplices.
private def change {C D : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
    [Category* D] [Abelian D] [HasCoproducts.{0} D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    [∀ T : Type, PreservesColimitsOfShape (Discrete T) F] (n : ℕ) (M : C) :
    (singularHomologyFunctor.{0} C n).obj M ⋙ F ≅ (singularHomologyFunctor.{0} D n).obj (F.obj M) :=
  let c := (singularChainComplexFunctor.{0} C).obj M
  let h := homologyFunctor D (.down ℕ) n
  isoWhiskerLeft c (mapHomologyFunctorIso (c := .down ℕ) n F).symm ≪≫
    isoWhiskerRight (isoWhiskerLeft TopCat.toSSet (SSet.chainComplexFunctorObjCompMapIso F M)) h

/-- **Rational singular homology is the rationalization of integral homology.** For every
space $X$ and every degree $n\ge 0$ there is an isomorphism of rational vector spaces
$\mathbb Q\otimes_{\mathbb Z} H_n(X;\mathbb Z)\cong H_n(X;\mathbb Q)$, natural in continuous
maps of $X$. No finite-generation assumption is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
online edition, §3.A, Corollary 3A.6(a), p. 266, for the rational coefficient calculation;
Corollary 3A.4, p. 264, for naturality of the universal coefficient sequence. The tensor
factors here are written in the order used for extension of scalars. -/
public def rationalizationIso (n : ℕ) :
    Hℤ n ⋙ ModuleCat.extendScalars (algebraMap ℤ ℚ) ≅ Hℚ n := by
  have : PreservesBinaryBiproducts extendQ :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : extendQ.Additive := extendQ.additive_of_preservesBinaryBiproducts
  let e : extendQ.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    (AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  exact change extendQ n (ModuleCat.of ℤ ℤ) ≪≫
    (singularHomologyFunctor (ModuleCat.{0} ℚ) n).mapIso e

/-- **The rational Betti number equals the integral rank.** In any degree $n\ge 0$, the
cardinal dimension of $H_n(X;\mathbb Q)$ equals the rank of $H_n(X;\mathbb Z)$ as an abelian
group. In particular this equality includes finitely generated integral homology with torsion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
online edition, §3.A, Corollary 3A.6(a), p. 266, states the dimension conclusion for finitely
generated integral homology. The equality of cardinal ranks without finite generation is
derived here. -/
public theorem rank_eq (n : ℕ) (X : TopCat.{0}) :
    Module.rank ℚ ((Hℚ n).obj X) = Module.rank ℤ ((Hℤ n).obj X) := by
  let e : (ℚ ⊗[ℤ] (Hℤ n).obj X) ≃ₗ[ℚ] (Hℚ n).obj X := ((rationalizationIso n).app X).toLinearEquiv
  exact e.rank_eq.symm.trans (TensorProduct.isBaseChange ℤ ((Hℤ n).obj X) ℚ).rank_eq

private lemma rationalization_isZero (M : ModuleCat.{0} ℤ) :
    IsZero (extendQ.obj M) ↔ IsAddTorsion M := by
  rw [ModuleCat.isZero_iff_subsingleton, isAddTorsion_iff_isTorsion_int]
  let f := TensorProduct.mk ℤ ℚ M 1
  have hi := IsLocalization.tensorProduct_isLocalizedModule (M := M) ℤ⁰ ℚ
  have hh := @IsLocalizedModule.subsingleton_iff ℤ M (ℚ ⊗[ℤ] M) _ _ _ _ _ ℤ⁰ f hi
  refine hh.trans ⟨?_, ?_⟩
  · intro h x
    obtain ⟨a, ha, he⟩ := h x
    exact ⟨⟨a, ha⟩, (int_smul_eq_zsmul M.isModule a x).symm.trans he⟩
  · intro h x
    obtain ⟨a, ha⟩ := h (x := x)
    exact ⟨a.val, a.2, (int_smul_eq_zsmul M.isModule a.val x).trans ha⟩

private lemma detect {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) :
    (Mono (extendQ.map f) ↔ IsAddTorsion f.hom.ker) ∧
      (Epi (extendQ.map f) ↔ IsAddTorsion (N ⧸ f.hom.range)) := by
  constructor
  · rw [Preadditive.mono_iff_isZero_kernel, ← (PreservesKernel.iso extendQ f).isZero_iff,
      (extendQ.mapIso (ModuleCat.kernelIsoKer f)).isZero_iff]
    exact rationalization_isZero _
  · rw [Preadditive.epi_iff_isZero_cokernel, ← (PreservesCokernel.iso extendQ f).isZero_iff,
      (extendQ.mapIso (ModuleCat.cokernelIsoRangeQuotient f)).isZero_iff]
    exact rationalization_isZero _

/-- **Rational homology maps detect integral kernels and cokernels modulo torsion.** For a
continuous map $f:X\to Y$, write $g=H_n(f;\mathbb Z)$ and $h=H_n(f;\mathbb Q)$. Then $h$ is
injective exactly when every element of $\ker g$ has finite order, and $h$ is surjective
exactly when every element of $H_n(Y;\mathbb Z)/\operatorname{im}g$ has finite order. Both
criteria concern the same degree $n$ and do not require finite generation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=275),
online edition, §3.A, Corollary 3A.6(a), p. 266, for rationalization and Corollary 3A.4,
p. 264, for naturality. The two degreewise criteria for a map are derived here. -/
public theorem map_injective_surjective_iff (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    let g := ((Hℤ n).map f).hom
    (Function.Injective ((Hℚ n).map f).hom ↔ IsAddTorsion g.ker) ∧
      (Function.Surjective ((Hℚ n).map f).hom ↔ IsAddTorsion ((Hℤ n).obj Y ⧸ g.range)) := by
  let e := Arrow.isoOfNatIso (rationalizationIso n) (Arrow.mk f)
  constructor
  · rw [← ModuleCat.mono_iff_injective]
    exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).symm.trans
      (detect ((Hℤ n).map f)).1
  · rw [← ModuleCat.epi_iff_surjective]
    exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff e).symm.trans
      (detect ((Hℤ n).map f)).2

end AlgebraicTopology.RationalHomology

end
