/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormKernelCoherence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialCoefficientBoundary
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Actual polynomial norm refinement and negative primitive residues

Over any commutative coefficient ring \(R\), the twice-repeated period-one
polynomial norm is multiplication by the monic polynomial \(1+X\), hence is
monic even over a ring with zero divisors. The actual off-diagonal scalar
coefficient boundary therefore stays nonzero under refinement for \(a\ne0\).

The refined native point retains the original pair \((0,p)\). Its residue at
\(X=1\) is \(-2a\). A zero value of this particular residue does not imply
vanishing of the actual refined boundary. The standard unit word also shows
that the original kernel model can stay coherent while the actual native
relation quotient changes by the norm cokernel.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient

universe uR

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement.Polynomial

variable (R : Type uR) [CommRing R]

/-- **The actual two-block polynomial norm.** On the regular \(R[X]\)-module,
with original endomorphism multiplication by \(X\),
\[
N_{1,2}(X)=\operatorname{mul}(1+X).
\]
The coefficient ring is arbitrary and may have zero divisors.

Source: derived here. -/
theorem norm_X_one_two :
    normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2 =
      SequentialPolynomial.scalar R (1 + Polynomial.X) := by
  rw [normMap_two]
  simp only [pow_one]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change p + Polynomial.X * p = (1 + Polynomial.X) * p
  ring

/-- **The actual two-block polynomial norm is monic.** For every commutative
\(R\),
\[
\operatorname{Mono}(N_{1,2}(X)).
\]
The polynomial \(1+X\) is monic, so its multiplication map is injective without
a domain, Noetherian, field, or coefficient-flatness assumption.

Source: derived here. -/
theorem norm_X_one_two_mono : Mono (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2) := by
  rw [norm_X_one_two]
  apply (ModuleCat.mono_iff_injective _).2
  have hm : Polynomial.Monic (1 + Polynomial.X : Polynomial R) := by
    simpa [add_comm] using Polynomial.monic_X_add_C (1 : R)
  exact hm.isRegular.left

/-- **The actual twice-repeated off-diagonal scalar coefficient data.**
For \(a\in R\), repeat the original period-one scalar letter twice:
\[
D_a^{[2]}=\operatorname{refined}(D_a,2).
\]
Both original short exact rows, their diagonal \(X\)-endomorphism and all
actual coefficient squares are retained.

Source: derived here. -/
abbrev twiceCoefficients (a : R) := (coefficients R a).refined (by decide) 2

/-- **The actual refined scalar boundary is nonzero.** For every commutative
\(R\) and \(a\ne0\),
\[
\partial_{D_a^{[2]}}\ne0.
\]
The monic norm quotient map and the proved native connecting law preserve the
original nonzero boundary; no refined-boundary value is assumed.

Source: derived here. -/
theorem twiceBoundary_ne_zero (a : R) (ha : a ≠ 0) :
    (twiceCoefficients R a).boundary (by decide) ≠ 0 := by
  letI : Mono (normMap (coefficients R a).t.τ₁ 1 2) := norm_X_one_two_mono R
  exact (coefficients R a).refined_boundary_ne_zero (by decide) 2 (by decide)
    (boundary_ne_zero R a ha)

/-- **The actual refined last-kernel primitive point.** For \(a\in R\),
apply the original norm-refinement kernel map to the original point:
\[
x^{[2]}=xK_3:R[X]\to\ker\rho_{D_a^{[2]},3}.
\]
The native pair action is the identity, so the original pair \((0,p)\) is kept.

Source: derived here. -/
def twiceKernelPoint (a : R) : P R ⟶ kernel (twiceCoefficients R a).relation₃ :=
  lastKernelPoint R a ≫ (coefficients R a).lastRefinementKernelMap (by decide) 2

/-- **The actual refined point retains the original pair inclusion.**
For \(a\in R\),
\[
x^{[2]}\iota_2=(p\mapsto(0,p)).
\]

Source: derived here. -/
theorem twiceKernelPoint_ι (a : R) :
    twiceKernelPoint R a ≫ kernel.ι (twiceCoefficients R a).relation₃ = lastPair R a := by
  rw [twiceKernelPoint, Category.assoc, refinementKernelMap_ι,
    lastKernelPoint, kernel.lift_ι]

/-- **Evaluation at one multiplies the original polynomial norm by two.**
For every commutative \(R\), with the original evaluation-module map \(e\),
\[
N_{1,2}(X)e=2e.
\]

Source: derived here. -/
theorem norm_X_evaluation :
    normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2 ≫ evaluation R =
      (2 : ℕ) • evaluation R := by
  rw [norm_X_one_two]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change Polynomial.eval 1 ((1 + Polynomial.X) * p) = (2 : ℕ) • Polynomial.eval 1 p
  simp [Polynomial.eval_mul, nsmul_eq_mul] <;> ring

/-- **The actual refined first relation is killed by evaluation at one.**
For \(a\in R\), the twice-repeated first relation satisfies
\[
\rho_2e=0.
\]
This follows from its proved norm factorization and the original first-relation
vanishing, not from an assumed quotient presentation.

Source: derived here. -/
theorem twiceRelation_evaluation_zero (a : R) :
    (twiceCoefficients R a).relation₁ ≫ evaluation R = 0 := by
  have h := congrArg (fun f => f.τ₁)
    ((coefficients R a).refined_relationMap (by decide) 2 (by decide))
  change (twiceCoefficients R a).relation₁ =
    (coefficients R a).relation₁ ≫ ((coefficients R a).normRow 2).τ₁ at h
  rw [h, (coefficients R a).normRow_τ₁ 2, Category.assoc,
    norm_X_evaluation, Preadditive.comp_nsmul, relation_evaluation_zero R a, nsmul_zero]

/-- **The actual refined first-quotient evaluation residue.** For \(a\in R\),
the original evaluation map descends through the native refined relation:
\[
\bar e_2:\operatorname{coker}\rho_2\to E,\qquad\pi_2\bar e_2=e.
\]

Source: derived here. -/
def twiceResidue (a : R) : cokernel (twiceCoefficients R a).relation₁ ⟶ evaluationTarget R :=
  cokernel.desc _ (evaluation R) (twiceRelation_evaluation_zero R a)

/-- **The actual refined primitive residue is twice the original one.**
For the original point, actual positive boundary and native quotient residue,
\[
x^{[2]}\partial_2\bar e_2=z(2e),\qquad z(p)=-ap.
\]
This is derived from the actual native connecting refinement law.

Source: derived here. -/
theorem twiceBoundary_residue_map (a : R) :
    (twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)) ≫
      twiceResidue R a = firstPrimitive R a ≫ ((2 : ℕ) • evaluation R) := by
  calc
    (twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)) ≫ twiceResidue R a =
        ((lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)) ≫
          (coefficients R a).firstRefinementQuotientMap (by decide) 2) ≫ twiceResidue R a := by
      have ht := congrArg (fun f => (lastKernelPoint R a ≫ f) ≫ twiceResidue R a)
        ((coefficients R a).refinement_boundary_naturality (by decide) 2 (by decide))
      simpa only [twiceKernelPoint, Category.assoc] using ht.symm
    _ = ((firstPrimitive R a ≫ cokernel.π (coefficients R a).relation₁) ≫
        (coefficients R a).firstRefinementQuotientMap (by decide) 2) ≫ twiceResidue R a := by
      rw [boundary_point]
    _ = firstPrimitive R a ≫
        (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2 ≫
          (cokernel.π (twiceCoefficients R a).relation₁ ≫ twiceResidue R a)) := by
      rw [Category.assoc (firstPrimitive R a) _ _, π_refinementQuotientMap]
      simp only [Category.assoc]
    _ = firstPrimitive R a ≫ ((2 : ℕ) • evaluation R) := by
      rw [twiceResidue, cokernel.π_desc, norm_X_evaluation]

/-- **The actual refined primitive evaluation at one.** For \(a\in R\),
\[
\bar e_2(\partial_2(x^{[2]}(1)))=-2a.
\]
This scalar value is a detector of the actual boundary class, not its definition.

Source: derived here. -/
theorem twiceBoundary_residue_one (a : R) :
    ((twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)) ≫
      twiceResidue R a).hom (1 : Polynomial R) = -((2 : R) * a) := by
  have h := congrArg (fun f => f.hom (1 : Polynomial R)) (twiceBoundary_residue_map R a)
  have hv : (firstPrimitive R a ≫ ((2 : ℕ) • evaluation R)).hom (1 : Polynomial R) =
      -((2 : R) * a) := by
    change (2 : ℕ) • Polynomial.eval 1 (-(Polynomial.C a * 1)) = -((2 : R) * a)
    simp [nsmul_eq_mul]
  exact h.trans hv

/-- **The original native primitive boundary value at one is nonzero.**
For \(a\ne0\), the actual original class is detected by the original residue:
\[
\partial_1(x(1))\ne0.
\]

Source: derived here. -/
theorem originalPointBoundary_one_ne_zero (a : R) (ha : a ≠ 0) :
    (lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)).hom
      (1 : Polynomial R) ≠ 0 := by
  intro hz
  have h := boundary_residue_one R a
  change (residue R a).hom
    ((lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)).hom 1) = -a at h
  rw [hz, map_zero] at h
  exact ha (neg_eq_zero.1 h.symm)

/-- **The actual refined primitive boundary value at one stays nonzero.**
For every commutative \(R\) and \(a\ne0\),
\[
\partial_2(x^{[2]}(1))\ne0.
\]
The monic native quotient-refinement map preserves the original nonzero class,
including when a particular evaluation residue vanishes.

Source: derived here. -/
theorem twicePointBoundary_one_ne_zero (a : R) (ha : a ≠ 0) :
    (twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)).hom
      (1 : Polynomial R) ≠ 0 := by
  letI : Mono (normMap (coefficients R a).t.τ₁ 1 2) := norm_X_one_two_mono R
  letI : Mono ((coefficients R a).firstRefinementQuotientMap (by decide) 2) :=
    refinementQuotientMap_mono _ _ _ _ (by decide) _ 2
  intro hz
  have h := congrArg (fun f => f.hom (1 : Polynomial R))
    (congrArg (fun f => lastKernelPoint R a ≫ f)
      ((coefficients R a).refinement_boundary_naturality (by decide) 2 (by decide)))
  change ((coefficients R a).firstRefinementQuotientMap (by decide) 2).hom
    ((lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)).hom 1) =
      (twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)).hom 1 at h
  have hx := (ModuleCat.mono_iff_injective
    ((coefficients R a).firstRefinementQuotientMap (by decide) 2)).1 inferInstance
      ((h.trans hz).trans (map_zero _).symm)
  exact originalPointBoundary_one_ne_zero R a ha hx

/-- **The original period-one unit-word relation is epic.** On the regular
\(R[X]\)-module, the original word \(w_0=1\) gives
\[
\rho_1(m,n)=(1-X)m-n,
\]
and \((0,-p)\) maps to every actual coefficient \(p\).

Source: derived here. -/
theorem unitWord_relation_epi : Epi (finiteRelation (P R) (P R)
    (SequentialPolynomial.scalar R Polynomial.X) 1 (fun _ : Fin 1 => 𝟙 (P R))) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro p
  refine ⟨(0, -p), ?_⟩
  simp [finiteRelation, Fin.sum_univ_one, End.one_asHom, SequentialPolynomial.scalar_apply]

/-- **The original period-one unit-word quotient is zero.** For the displayed
original relation over any commutative \(R\),
\[
\operatorname{coker}\rho_1=0.
\]
The actual relation is epic; no chosen quotient identification is assumed.

Source: derived here. -/
theorem unitWord_cokernel_isZero : IsZero (cokernel (finiteRelation (P R) (P R)
    (SequentialPolynomial.scalar R Polynomial.X) 1 (fun _ : Fin 1 => 𝟙 (P R)))) := by
  let f := finiteRelation (P R) (P R) (SequentialPolynomial.scalar R Polynomial.X)
    1 (fun _ : Fin 1 => 𝟙 (P R))
  letI : Epi f := unitWord_relation_epi R
  have hp : cokernel.π f = 0 := zero_of_epi_comp f (cokernel.condition f)
  exact IsZero.of_epi_eq_zero (cokernel.π f) hp

/-- **The repeated unit word has the actual geometric norm quotient.**
For the original period-one unit word, repeated twice,
\[
\operatorname{coker}\rho_2\cong\operatorname{coker}N_{1,2}(X).
\]
The first quotient is zero and the actual monic-norm short exact sequence makes
its last projection invertible. This does not identify the two period quotients.

Source: derived here. -/
def repeatedUnitWord_normQuotientIso :
    cokernel (finiteRelation (P R) (P R) (SequentialPolynomial.scalar R Polynomial.X) 2
      (repeatedWord (by decide) (fun _ : Fin 1 => 𝟙 (P R)) 2)) ≅
    cokernel (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2) := by
  letI := norm_X_one_two_mono R
  have hs := refinementQuotientRow_shortExact (P R) (P R)
    (SequentialPolynomial.scalar R Polynomial.X) 1 (by decide)
      (fun _ : Fin 1 => 𝟙 (P R)) 2
  letI : IsIso (refinementNormProjection (P R) (P R)
      (SequentialPolynomial.scalar R Polynomial.X) 1 (by decide)
        (fun _ : Fin 1 => 𝟙 (P R)) 2) := hs.isIso_g_iff.2 (unitWord_cokernel_isZero R)
  exact asIso _

/-- **The actual evaluation-at-minus-one coefficient module.** For \(A=R[X]\),
use the native restricted module structure on \(R\) given by
\[
p\cdot r=p(-1)r.
\]
This is restriction through the actual evaluation ring homomorphism.

Source: derived here. -/
def minusEvaluationModule : Module (Polynomial R) R :=
  Module.compHom R (Polynomial.evalRingHom (-1))

attribute [local instance] minusEvaluationModule

/-- **The actual evaluation-at-minus-one target.** For \(A=R[X]\), let
\[
E_-=R\in\operatorname{ModuleCat}(A),\qquad p\cdot r=p(-1)r.
\]

Source: derived here. -/
abbrev minusEvaluationTarget : ModuleCat.{uR} (Polynomial R) :=
  ModuleCat.of (Polynomial R) R

/-- **The actual evaluation-at-minus-one coefficient map.** For \(A=R[X]\),
\[
e_-:A\to E_-,\qquad e_-(p)=p(-1)
\]
is linear for the displayed native evaluation-module structure.

Source: derived here. -/
def minusEvaluation : P R ⟶ minusEvaluationTarget R := ModuleCat.ofHom
  { toFun := Polynomial.eval (-1)
    map_add' := by intro p q; exact Polynomial.eval_add
    map_smul' := by
      intro p q
      change Polynomial.eval (-1) (p * q) =
        Polynomial.eval (-1) p * Polynomial.eval (-1) q
      exact Polynomial.eval_mul }

/-- **The actual polynomial norm is killed by evaluation at minus one.**
For every commutative \(R\),
\[
N_{1,2}(X)e_-=0.
\]
The original norm is multiplication by \(1+X\), whose actual value at \(-1\) is zero.

Source: derived here. -/
theorem norm_X_minusEvaluation_zero :
    normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2 ≫ minusEvaluation R = 0 := by
  rw [norm_X_one_two]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  simp [minusEvaluation, SequentialPolynomial.scalar_apply, Polynomial.eval_mul]

/-- **The actual norm quotient residue at minus one.** For \(A=R[X]\),
\[
\bar e_-:\operatorname{coker}N_{1,2}(X)\to E_-,\qquad\pi_N\bar e_-=e_-.
\]

Source: derived here. -/
def normMinusResidue :
    cokernel (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2) ⟶
      minusEvaluationTarget R :=
  cokernel.desc _ (minusEvaluation R) (norm_X_minusEvaluation_zero R)

/-- **The original norm quotient unit has residue one.** For every commutative
\(R\), the actual norm quotient projection satisfies
\[
\bar e_-(\pi_N(1))=1.
\]

Source: derived here. -/
theorem normMinusResidue_one :
    (cokernel.π (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2) ≫
      normMinusResidue R).hom (1 : Polynomial R) = 1 := by
  rw [normMinusResidue, cokernel.π_desc]
  simp [minusEvaluation]

/-- **The actual norm quotient is nonzero over a nontrivial coefficient ring.**
For commutative nontrivial \(R\),
\[
\operatorname{coker}N_{1,2}(X)\ne0.
\]
The original unit projection and its actual minus-one residue give the witness.

Source: derived here. -/
theorem norm_cokernel_not_isZero [Nontrivial R] :
    ¬ IsZero (cokernel (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2)) := by
  intro hz
  have hp : cokernel.π (normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2) = 0 :=
    hz.eq_of_tgt _ _
  have hu := normMinusResidue_one R
  rw [hp, zero_comp] at hu
  change (0 : R) = 1 at hu
  exact zero_ne_one hu

/-- **The twice-repeated unit-word quotient is genuinely new.**
For commutative nontrivial \(R\), the original unit-word quotient is zero but
\[
\operatorname{coker}\rho_2(w^{[2]})\ne0.
\]
Its actual native quotient is isomorphic to the nonzero geometric norm quotient.

Source: derived here. -/
theorem repeatedUnitWord_cokernel_not_isZero [Nontrivial R] :
    ¬ IsZero (cokernel (finiteRelation (P R) (P R)
      (SequentialPolynomial.scalar R Polynomial.X) 2
        (repeatedWord (by decide) (fun _ : Fin 1 => 𝟙 (P R)) 2))) := by
  intro hz
  exact norm_cokernel_not_isZero R (hz.of_iso (repeatedUnitWord_normQuotientIso R).symm)

/-- **The actual refined native primitive boundary class.** For \(a\in R\),
\[
x^{[2]}\partial_2=zN_{1,2}(X)\pi_2,\qquad z(p)=-ap.
\]
The equality uses the native connecting law and original quotient-refinement
projection, without an assumed refined-boundary formula.

Source: derived here. -/
theorem twiceBoundary_class (a : R) :
    twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide) =
      firstPrimitive R a ≫ normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2 ≫
        cokernel.π (twiceCoefficients R a).relation₁ := by
  rw [twiceKernelPoint, Category.assoc,
    ← (coefficients R a).refinement_boundary_naturality (by decide) 2 (by decide),
    ← Category.assoc, boundary_point, Category.assoc, π_refinementQuotientMap]

/-- **The actual refined native class at one is the negative scalar norm.**
For every commutative \(R\) and \(a\in R\),
\[
\partial_2(x^{[2]}(1))=\pi_2(-a(1+X)).
\]
This is an equality in the actual native relation cokernel.

Source: derived here. -/
theorem twiceBoundary_class_one (a : R) :
    (twiceKernelPoint R a ≫ (twiceCoefficients R a).boundary (by decide)).hom
        (1 : Polynomial R) =
      (cokernel.π (twiceCoefficients R a).relation₁).hom
        (-(Polynomial.C a * (1 + Polynomial.X))) := by
  rw [twiceBoundary_class]
  change (cokernel.π (twiceCoefficients R a).relation₁).hom
      ((normMap (SequentialPolynomial.scalar R Polynomial.X) 1 2).hom
        ((firstPrimitive R a).hom 1)) = _
  congr 1
  rw [norm_X_one_two]
  change (1 + Polynomial.X) * (-(Polynomial.C a * 1)) =
    -(Polynomial.C a * (1 + Polynomial.X))
  ring

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement.Polynomial
