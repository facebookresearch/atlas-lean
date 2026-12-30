/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealizationModels
import MathlibExt.AlgebraicGeometry.PDivisibleGeometricTate
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Integral finite projections of Tate points

The finite projections of a geometric Tate point extend to integral points compatible
with division, zero and addition.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.AlgebraicallyClosedPadicTests
open MathlibExt.AlgebraicGeometry.FiniteCartierCharacterModels
open MathlibExt.AlgebraicGeometry.PDivisibleGroupSchemes
open MathlibExt.AlgebraicGeometry.PDivisiblePointFunctors
open MathlibExt.AlgebraicGeometry.PDivisibleGeometricTateModels
open MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealizationModels
open WantedExt.AlgebraicGeometry.PDivisibleGeometricTate
open scoped CategoryTheory.MonObj

variable (p : ℕ) [Fact p.Prime] (C : FieldTest p)

private theorem restriction_bijective (X : Over (IntegralScheme p C)) [IsProper X.hom] :
    Function.Bijective (fun y : BaseTest (integers p C) ⟶ X => genericToBase p C ≫ y) := by
  let V : ValuationSubring C.field := ValuationSubring.ofSubring (integers p C) fun a => by
    change ‖a‖ ≤ 1 ∨ ‖a⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖a‖ 1).imp_right inv_le_one_of_one_le₀
  have h : IsProper X.hom := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  rw [Function.bijective_iff_existsUnique]
  intro x
  have sq : CommSq x.left (genericToBase p C).left X.hom (BaseTest (integers p C)).hom :=
    ⟨(Over.w x).trans (Over.w (genericToBase p C)).symm⟩
  have hu : Nonempty (Unique sq.LiftStruct) := h.1.1.1
    { R := integers p C
      valuationRing := inferInstanceAs (ValuationRing V)
      K := C.field
      isFractionRing := inferInstanceAs (IsFractionRing V C.field)
      i₁ := x.left
      i₂ := (BaseTest (integers p C)).hom
      commSq := sq }
  obtain ⟨u⟩ := hu
  refine ⟨Over.homMk u.default.l u.default.fac_right,
    Over.OverMorphism.ext u.default.fac_left, fun y hy => ?_⟩
  let l : sq.LiftStruct := ⟨y.left, congrArg Over.Hom.left hy, Over.w y⟩
  exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l (u.uniq l))

private theorem inclusion_divide {S : Scheme.{0}} (G : PDivisibleGroup S p) (T : Over S)
    (n m : ℕ) (y : T ⟶ G.levels.obj (n + m)) :
    ((finiteInclusion p S G m).app (op T)).hom (Additive.ofMul (y ≫ G.divide n m)) =
      (p ^ n) • ((finiteInclusion p S G (n + m)).app (op T)).hom (Additive.ofMul y) := by
  let i : m ⟶ n + m := homOfLE (Nat.le_add_left m n)
  have h : (y ≫ G.divide n m) ≫ G.levels.map i = y ^ (p ^ n) := by
    rw [Category.assoc, G.factor, multiplication_point]
  let z : (finitePoints p S G (n + m)).obj (op T) := Additive.ofMul y
  refine Eq.trans ?_ (map_nsmul ((finiteInclusion p S G (n + m)).app (op T)).hom (p ^ n) z)
  change _ = ((finiteInclusion p S G (n + m)).app (op T)).hom (Additive.ofMul (y ^ (p ^ n)))
  rw [← h]
  have w := NatTrans.congr_app (colimit.w (pointTower p S G) i) (op T)
  let a : ((pointTower p S G).obj m).obj (op T) := y ≫ G.divide n m
  exact (ConcreteCategory.congr_hom w a).symm

/-- Finite projections of Tate points extend over $\mathcal{O}_C$: let $p$ be a prime and $C$ an
algebraically closed complete non-archimedean normed field extension of $\mathbb{Q}_p$ whose norm
extends that of $\mathbb{Q}_p$, and $G$ a $p$-divisible group over $\mathcal{O}_C$. Then each point
$x$ of the Tate module of $G$ over $C$ has, for every $n$, an $\mathcal{O}_C$-point of $G[p^n]$
extending its $n$-th projection, compatibly with the maps $G[p^{n+m}] \to G[p^m]$, with zero and
with addition (`IntegralProjectionSystem`). -/
public def integralTateFiniteProjections
    (p : ℕ) [Fact p.Prime] (C : FieldTest p)
    (G : PDivisibleGroup (IntegralScheme p C) p) : IntegralProjectionSystem p C G := by
  let e (n : ℕ) := AddEquiv.ofBijective
    ((finiteToTorsion p _ G (genericTest p C) n).comp
      ((finitePoints p _ G n).map (genericToBase p C).op).hom)
    ((finite_to_torsion_bijective p _ G (genericTest p C) n).comp
      (restriction_bijective p C (G.levels.obj n)))
  let f (n : ℕ) := (e n).symm.toAddMonoidHom.comp (projection p _ G (genericTest p C) n)
  let P (n : ℕ) (x : Tate p C G) : IntegralProjection p C G n x :=
    ⟨Additive.toMul (f n x), congrArg Subtype.val ((e n).apply_symm_apply _)⟩
  refine ⟨P, ?_, fun n => congrArg Additive.toMul (map_zero (f n)),
    fun n x y => congrArg Additive.toMul (map_add (f n) x y)⟩
  intro n m x
  apply Additive.ofMul.injective
  apply (e m).injective
  apply Subtype.ext
  change ((finiteInclusion p _ G m).app (op (genericTest p C))).hom
      (Additive.ofMul (genericToBase p C ≫ (P (n + m) x).val ≫ G.divide n m)) =
    ((finiteInclusion p _ G m).app (op (genericTest p C))).hom
      (Additive.ofMul (genericToBase p C ≫ (P m x).val))
  rw [← Category.assoc, inclusion_divide, (P (n + m) x).property, (P m x).property,
    Nat.add_comm n m, ← natCast_zsmul]
  exact TateModule.compat_pow x m n

end WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
