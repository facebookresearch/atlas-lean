/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointPostFunctorReadouts

/-!
# Actual ambient reset outside the transported coefficient readout range

The exact faithful nonfull postfunctor preserves the original readout kernel and
its specified image factor. The actual one-point source reset produces a nonzero
ambient Hom morphism outside that original image. Native inverse comparisons
recover the constant original maps, whose two components give the contradiction.
Thus arbitrary ambient source operators need not preserve the actual transported
range, even under an exact faithful postfunctor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTwoPointReadoutRangeObstruction

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonflatReadoutKernelImages
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts

private instance : twoPointPostFunctor.Additive := by
  constructor
  intro X Y f g
  rfl

private instance : twoPointPostFunctor.Faithful := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor := by infer_instance
private instance : PreservesFiniteColimits twoPointPostFunctor := by infer_instance
private instance : U.Additive := by infer_instance
private instance : T.Additive := by infer_instance

/-- **The actual one-point reset moves the nonzero nonflat identity readout outside its transported range.**
Fix $R=\mathbb Z/4$, free $P=R$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$,
$T=(\mathbb Z/2)\otimes_R-$, projection $\pi:U\to T$, original unbounded
$Z^n=P,d_Z=0$, native exact faithful nonfull two-point $G$, source reset
$e_{U(P)}=(\mathrm{id},0)$ and $n\in\mathbb Z$.
Then $e_{U(P)};r_{U;G,T;G,\pi G}([\mathrm{id}_P])$ is not in the actual
range of the postcomposed original readout. Native inverse comparisons would
make any original preimage have readout $r_\pi([\mathrm{id}_P])$ at false
and zero at true, contradicting its retained nonzero original value.

Source: derived here. -/
lemma twoPoint_reset_identity_not_in_readout_range (n : ℤ) :
    twoPointReset (U.obj P) ≫
        coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
          (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
          (identityClass n) ∉
      (coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n).range := by
  rintro ⟨x, hx⟩
  let r := coefficientHomologyReadout U T projectionCoefficient P zeroComplex n (identityClass n)
  let r' := coefficientHomologyReadout U T projectionCoefficient P zeroComplex n x
  let m := Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ twoPointPostFunctor)) (.up ℤ)
  let c := ((((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).sc n).mapHomologyIso
    twoPointPostFunctor)
  have hh : twoPointPostFunctor.map r' =
      twoPointReset (U.obj P) ≫ twoPointPostFunctor.map r := by
    calc
      twoPointPostFunctor.map r' =
          (coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
            (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n x ≫
            HomologicalComplex.homologyMap (m.inv.app zeroComplex) n) ≫ c.hom :=
        (coefficientHomologyReadout_postFunctor_compressed U T projectionCoefficient
          twoPointPostFunctor P zeroComplex n x).symm
      _ = ((twoPointReset (U.obj P) ≫
          coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
            (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
            (identityClass n)) ≫ HomologicalComplex.homologyMap (m.inv.app zeroComplex) n) ≫
          c.hom := by rw [hx]
      _ = twoPointReset (U.obj P) ≫
          ((coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
            (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
            (identityClass n) ≫ HomologicalComplex.homologyMap (m.inv.app zeroComplex) n) ≫
            c.hom) := by simp only [Category.assoc]
      _ = twoPointReset (U.obj P) ≫ twoPointPostFunctor.map r :=
        congrArg (fun f => twoPointReset (U.obj P) ≫ f)
          (coefficientHomologyReadout_postFunctor_compressed U T projectionCoefficient
            twoPointPostFunctor P zeroComplex n (identityClass n))
  have hfalse := congrArg (fun θ : twoPointPostFunctor.obj (U.obj P) ⟶
      twoPointPostFunctor.obj (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n) =>
      θ.app (Discrete.mk false)) hh
  have htrue := congrArg (fun θ : twoPointPostFunctor.obj (U.obj P) ⟶
      twoPointPostFunctor.obj (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).homology n) =>
      θ.app (Discrete.mk true)) hh
  change r' = (𝟙 (U.obj P)) ≫ r at hfalse
  change r' = (0 : U.obj P ⟶ U.obj P) ≫ r at htrue
  rw [Category.id_comp] at hfalse
  rw [zero_comp] at htrue
  exact nonflat_projection_identity_readout_ne_zero n (hfalse.symm.trans htrue)

/-- **The actual reset readout is a nonzero ambient Hom morphism in every integer degree.**
For $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, free $P=R$,
original $Z^n=P,d_Z=0$, native two-point $G$, reset $e_{U(P)}=(\mathrm{id},0)$
and $n\in\mathbb Z$, the actual reset of the postcomposed identity readout
is nonzero. Zero belongs to every native readout range, so the preceding proved
range obstruction excludes zero without a desired nonvanishing premise.

Source: derived here. -/
lemma twoPoint_reset_identity_readout_ne_zero (n : ℤ) :
    twoPointReset (U.obj P) ≫
      coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
        (identityClass n) ≠ 0 := by
  intro h
  apply twoPoint_reset_identity_not_in_readout_range n
  rw [h]
  exact AddSubgroup.zero_mem _

/-- **The actual source reset acting on the nonflat projection readout is nonzero.**
Fix $R=\mathbb Z/4$, actual $U=(\mathbb Z/2)^2\otimes_R-$, free $P=R$,
native two-point $G$ and reset $e_{U(P)}=(\mathrm{id},0)$.
This source endomorphism is nonzero: its composition with the retained integer
degree-zero postcomposed identity readout is the preceding actual nonzero morphism.
No mapped-source projectivity is used.

Source: derived here. -/
lemma twoPoint_source_reset_ne_zero : twoPointReset (U.obj P) ≠ 0 := by
  intro h
  apply twoPoint_reset_identity_readout_ne_zero 0
  rw [h, zero_comp]

end MathlibExtTest.ModFourTwoPointReadoutRangeObstruction
