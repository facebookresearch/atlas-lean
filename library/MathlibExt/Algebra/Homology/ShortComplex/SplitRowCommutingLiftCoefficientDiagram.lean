/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutatorCoefficientMaps
public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingLiftShortExact

/-!
# A commuting-lift diagram under additive coefficients

Let H:C→D be additive between preadditive categories with independent
object and hom universes. Fix a splitting s of S, endomorphisms f,g and
a source P. The coefficient quotient map carries ker(ω_P) into
ker(ω^H_{H(P)}), giving a morphism of commuting-lift short complexes.

If f₃ and g₃ commute, both rows are short exact. Their splittings and
representative lifts give each row's exactness. The integral tensor
example exhibits an increase in commuting lifts under coefficient transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {S : ShortComplex C} (H : C ⥤ D) [H.Additive]

/-- The coefficient map restricts to the obstruction kernels.
\(H_*:\ker\omega_P\to\ker\omega^H_{H(P)}\) sends \(y\) to \(H(y)\).

Source: derived here. -/
def commutingObstructionKernelCoefficientMap
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingLiftObstruction s f g P).ker →+
      (commutingLiftObstruction (s.map H)
        (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P)).ker where
  toFun y := ⟨H.map y.val, by
    change commutingLiftObstruction (s.map H)
      (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P) (H.map y.val) = 0
    rw [← commutingLiftObstruction_coefficient H s f g P y.val, y.property]
    exact map_zero (commutingObstructionCoefficientMap H f g P)⟩
  map_zero' := by
    apply Subtype.ext
    exact H.map_zero _ _
  map_add' y z := by
    apply Subtype.ext
    exact H.map_add

/-- The kernel-valued endpoint map commutes with additive coefficient transport.
\(H_*\circ\bar p=\bar p^H\circ H_*\), with the source and mapped kernels.

Source: derived here. -/
theorem commutingPointEndpointMap_coefficient
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingObstructionKernelCoefficientMap H s f g P).comp
        (commutingPointEndpointMap s f g P) =
      (commutingPointEndpointMap (s.map H)
        (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P)).comp
          (commutingPointCoefficientMap H f g P) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change H.map (x.val ≫ S.g) = H.map x.val ≫ H.map S.g
  exact H.map_comp _ _

/-- The mapped last endpoint maps commute whenever the source last-endpoint maps commute.
\(q_fq_g=q_gq_f\) implies \(H(q_f)H(q_g)=H(q_g)H(q_f)\).

Source: derived here. -/
theorem mapped_last_endpoints_commute
    (f g : S ⟶ S) (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) :
    (H.mapShortComplex.map f).τ₃ ≫ (H.mapShortComplex.map g).τ₃ =
      (H.mapShortComplex.map g).τ₃ ≫ (H.mapShortComplex.map f).τ₃ := by
  change H.map f.τ₃ ≫ H.map g.τ₃ = H.map g.τ₃ ≫ H.map f.τ₃
  simpa only [H.map_comp] using congrArg H.map hq

/-- Both rows of the additive coefficient diagram are short exact.
Under last endpoint commutation, the row and the mapped row
\(0\to K_1^H(H(P))\to K_2^H(H(P))\to\ker\omega^H_{H(P)}\to0\)
are short exact.

Source: derived here. -/
theorem commutingLiftCoefficient_rows_shortExact
    (s : S.Splitting) (f g : S ⟶ S)
    (hq : f.τ₃ ≫ g.τ₃ = g.τ₃ ≫ f.τ₃) (P : C) :
    (commutingLiftShortComplex s f g P).ShortExact ∧
      (commutingLiftShortComplex (s.map H)
        (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P)).ShortExact :=
  ⟨commutingLiftShortComplex_shortExact s f g hq P,
    commutingLiftShortComplex_shortExact (s.map H)
      (H.mapShortComplex.map f) (H.mapShortComplex.map g)
        (mapped_last_endpoints_commute H f g hq) (H.obj P)⟩

end CategoryTheory.ShortComplex.Splitting
