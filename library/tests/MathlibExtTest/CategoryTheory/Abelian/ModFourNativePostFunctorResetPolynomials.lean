/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutNativePostFunctorEnd
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointReadoutRangeObstruction

/-!
# Actual native coupled reset polynomial controls

The actual two-point reset is a noninvertible natural endomorphism of the native
exact faithful nonfull postfunctor. Native functor composition and `mapEnd` give
its actual coupled coefficient-arrow endomorphism. The polynomial $t$ produces
the proved nonzero ambient morphism outside the original transported range,
whereas $t-t^2$ annihilates the actual idempotent operator. No new End or arrow
factory and no original lift of the reset are supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNativePostFunctorResetPolynomials

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts
open MathlibExtTest.ModFourTwoPointReadoutRangeObstruction

private instance : twoPointPostFunctor.Additive := by
  constructor
  intro X Y f g
  rfl

private instance : twoPointPostFunctor.Faithful := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor := by infer_instance
private instance : PreservesFiniteColimits twoPointPostFunctor := by infer_instance
private instance : U.Additive := by infer_instance
private instance : T.Additive := by infer_instance

/-- **The actual two-point reset is natural in every original module.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$, native exact faithful
nonfull two-point constant $G$, and actual $e_X=(\mathrm{id}_X,0)$ at each
original $X$. These actual components define a natural transformation
$\epsilon:G\to G$: every original $f:X\to Y$ commutes with the identity
and zero components. No invertibility or fullness premise is needed.

Source: derived here. -/
def twoPointPostFunctorReset : twoPointPostFunctor ⟶ twoPointPostFunctor where
  app X := twoPointReset X
  naturality {X Y} f := by
    apply NatTrans.ext
    funext b
    change f ≫ (if b.as = true then 0 else 𝟙 Y) =
      (if b.as = true then 0 else 𝟙 X) ≫ f
    by_cases hb : b.as = true
    · rw [if_pos hb, if_pos hb, comp_zero, zero_comp]
    · rw [if_neg hb, if_neg hb, Category.comp_id, Category.id_comp]

/-- **The actual natural two-point reset is idempotent.**
For $R=\mathbb Z/4$, native two-point $G$ and actual
$\epsilon_X=(\mathrm{id}_X,0)$, one has $\epsilon;\epsilon=\epsilon$.
At false the native identity composes with itself, and at true the native zero
does; these actual component equations prove the natural transformation equality.

Source: derived here. -/
lemma twoPointPostFunctorReset_idempotent :
    twoPointPostFunctorReset ≫ twoPointPostFunctorReset = twoPointPostFunctorReset := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext b
  change (if b.as = true then 0 else 𝟙 X) ≫ (if b.as = true then 0 else 𝟙 X) =
    (if b.as = true then 0 else 𝟙 X)
  by_cases hb : b.as = true
  · simp only [if_pos hb, zero_comp]
  · simp only [if_neg hb, Category.id_comp]

/-- **The actual natural two-point reset is noninvertible.**
Fix $R=\mathbb Z/4$, free $P=R$, native two-point $G$ and actual
$\epsilon_X=(\mathrm{id}_X,0)$. The natural transformation $\epsilon$ is
not an isomorphism: its true component at free $P$ is zero, so invertibility
would force $\mathrm{id}_P=0$, contradicting evaluation at $1\in R$.
This is a concrete noninvertible postfunctor coefficient map.

Source: derived here. -/
lemma twoPointPostFunctorReset_not_isIso : ¬ IsIso twoPointPostFunctorReset := by
  intro h
  letI : IsIso twoPointPostFunctorReset := h
  letI : Mono ((twoPointPostFunctorReset.app P).app (Discrete.mk true)) := by infer_instance
  have hi : 𝟙 P = 0 := by
    apply (cancel_mono ((twoPointPostFunctorReset.app P).app (Discrete.mk true))).1
    change (𝟙 P) ≫ (0 : P ⟶ P) = 0 ≫ (0 : P ⟶ P)
    rw [comp_zero, zero_comp]
  have hv := congrArg (fun f : P ⟶ P => f (1 : R)) hi
  change (1 : R) = 0 at hv
  exact (by decide : (1 : R) ≠ 0) hv

/-- **The coupled reset endomorphism is obtained by the existing native functor operations.**
For $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi:U\to T$,
native two-point $G$ and natural reset $\epsilon:G\to G$, use right
whiskering, native `mapArrowFunctor`, evaluation at $\operatorname{Arrow.mk}\pi$
and native `mapEnd` at $G$. Their composite gives the actual native
$A_\epsilon\in\operatorname{End}(\operatorname{Arrow.mk}(\pi G))$.
Its left and right components are the actual source and target resets.

Source: derived here. -/
def coupledTwoPointResetEnd : End (Arrow.mk (Functor.whiskerRight projectionCoefficient
    twoPointPostFunctor)) :=
  (((((Functor.whiskeringRight C C (Discrete Bool ⥤ C)) ⋙
    Functor.mapArrowFunctor (C ⥤ C) (C ⥤ (Discrete Bool ⥤ C))) ⋙
    (evaluation (Arrow (C ⥤ C)) (Arrow (C ⥤ (Discrete Bool ⥤ C)))).obj
      (Arrow.mk projectionCoefficient)).mapEnd twoPointPostFunctor) (End.of twoPointPostFunctorReset)

/-- **The actual coupled reset is idempotent as a native arrow endomorphism.**
Fix $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, native two-point
$G$, actual natural idempotent $\epsilon$ and its native coupled endomorphism
$A_\epsilon$. Then $A_\epsilon^2=A_\epsilon$.
The native `mapEnd` monoid map preserves the proved actual
$\epsilon;\epsilon=\epsilon$, without an operator-idempotence premise.

Source: derived here. -/
lemma coupledTwoPointResetEnd_idempotent :
    coupledTwoPointResetEnd * coupledTwoPointResetEnd = coupledTwoPointResetEnd := by
  have hε : End.of twoPointPostFunctorReset * End.of twoPointPostFunctorReset =
      End.of twoPointPostFunctorReset := by
    apply End.ext
    exact twoPointPostFunctorReset_idempotent
  let F := ((Functor.whiskeringRight C C (Discrete Bool ⥤ C)) ⋙
    Functor.mapArrowFunctor (C ⥤ C) (C ⥤ (Discrete Bool ⥤ C))) ⋙
    (evaluation (Arrow (C ⥤ C)) (Arrow (C ⥤ (Discrete Bool ⥤ C)))).obj
      (Arrow.mk projectionCoefficient)
  have h := (F.mapEnd twoPointPostFunctor).map_mul
    (End.of twoPointPostFunctorReset) (End.of twoPointPostFunctorReset)
  rw [hε] at h
  exact h.symm

/-- **The native coupled degree-one polynomial is the actual ambient source-reset readout.**
For $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, native
two-point $G$, actual coupled reset $A_\epsilon$, free $P=R$, original
unbounded $Z^n=P,d_Z=0$ and $n\in\mathbb Z$, the finite polynomial
readout for set $\{1\}$ and weight $1$ equals
$e_{U(P)};r_{\pi G}([\mathrm{id}_P])$.
The existing native coupled endomorphism characteristic gives this exact map.

Source: derived here. -/
lemma coupled_reset_degree_one_readout (n : ℤ) :
    coefficientArrowPolynomialReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
        coupledTwoPointResetEnd {1} (fun _ => 1) (identityClass n) =
      twoPointReset (U.obj P) ≫
        coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
          (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
          (identityClass n) :=
  coefficientReadout_native_postFunctor_end_degree_one U T projectionCoefficient
    twoPointPostFunctor twoPointPostFunctorReset P zeroComplex n (identityClass n)

/-- **The actual native coupled polynomial image is outside the original transported range.**
Fix $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, native two-point
$G$, coupled reset $A_\epsilon$, free $P=R$, original unbounded
$Z^n=P,d_Z=0$ and $n\in\mathbb Z$. The actual degree-one polynomial
readout of $[\mathrm{id}_P]$ is not in $\operatorname{range}(r_{\pi G})$.
Its proved native characteristic is the actual reset morphism, and the original
range obstruction excludes any original-class lift.

Source: derived here. -/
lemma coupled_reset_polynomial_not_in_original_range (n : ℤ) :
    coefficientArrowPolynomialReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
        coupledTwoPointResetEnd {1} (fun _ => 1) (identityClass n) ∉
      (coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n).range := by
  rw [coupled_reset_degree_one_readout]
  exact twoPoint_reset_identity_not_in_readout_range n

/-- **The actual native coupled degree-one polynomial readout is nonzero.**
For $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, native
two-point $G$, coupled reset $A_\epsilon$, free $P=R$, original unbounded
$Z^n=P,d_Z=0$ and every $n\in\mathbb Z$, the degree-one polynomial
readout of the same original identity class is nonzero. Its actual ambient reset
characteristic is the retained nonzero morphism, with no expected nonvanishing premise.

Source: derived here. -/
lemma coupled_reset_polynomial_ne_zero (n : ℤ) :
    coefficientArrowPolynomialReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
        coupledTwoPointResetEnd {1} (fun _ => 1) (identityClass n) ≠ 0 := by
  rw [coupled_reset_degree_one_readout]
  exact twoPoint_reset_identity_readout_ne_zero n

private lemma coupled_reset_homology_idempotent (n : ℤ) :
    HomologicalComplex.homologyMap
        ((coupledTwoPointResetEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≫
      HomologicalComplex.homologyMap
        ((coupledTwoPointResetEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
    HomologicalComplex.homologyMap
      ((coupledTwoPointResetEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n := by
  have ha := congrArg End.asHom coupledTwoPointResetEnd_idempotent
  change coupledTwoPointResetEnd.asHom ≫ coupledTwoPointResetEnd.asHom =
    coupledTwoPointResetEnd.asHom at ha
  have hr := congrArg Arrow.Hom.right ha
  simp only [Arrow.comp_right] at hr
  have hc := congrArg (fun θ : T ⋙ twoPointPostFunctor ⟶ T ⋙ twoPointPostFunctor =>
    (θ.mapHomologicalComplex (.up ℤ)).app zeroComplex) hr
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hc
  have hh := congrArg (fun f => HomologicalComplex.homologyMap f n) hc
  simpa only [HomologicalComplex.homologyMap_comp] using hh

/-- **The actual signed polynomial $t-t^2$ annihilates the native coupled reset readout.**
Fix $R=\mathbb Z/4$, actual nonflat $U,T$, projection $\pi$, native two-point
$G$, actual coupled reset $A_\epsilon$, free $P=R$, original unbounded
$Z^n=P,d_Z=0$ and $n\in\mathbb Z$. The finite polynomial readout for
$\{1,2\}$ with weights $1,-1$ is zero on the same original identity class.
The actual native reset idempotence maps to homology idempotence, so its two
signed terms cancel. This is compatible with the preceding nonzero $t$ readout
outside the original range, without a polynomial-annihilation premise.

Source: derived here. -/
lemma coupled_reset_signed_polynomial_zero (n : ℤ) :
    coefficientArrowPolynomialReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
        coupledTwoPointResetEnd {1, 2} (fun i => if i = 1 then 1 else -1) (identityClass n) = 0 := by
  change coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
      (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n
      (identityClass n) ≫
      (∑ i ∈ ({1, 2} : Finset ℕ), (if i = 1 then (1 : ℤ) else -1) •
        ((End.of (HomologicalComplex.homologyMap
          ((coupledTwoPointResetEnd.asHom.right.mapHomologicalComplex (.up ℤ)).app zeroComplex) n))
          ^ i).asHom) = 0
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1), pow_one, pow_two,
    End.mul_asHom, one_zsmul, neg_one_zsmul, coupled_reset_homology_idempotent,
    add_neg_cancel, comp_zero]

end MathlibExtTest.ModFourNativePostFunctorResetPolynomials
