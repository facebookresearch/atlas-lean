/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurvePointOrders
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace
import MathlibExt.AlgebraicGeometry.ProjSpace

/-!
# Orders of vanishing and principal divisors on curves

On a smooth proper integral curve over a field, the principal divisor of a nonzero rational
function has coefficient `Scheme.ord` at each closed point. We characterize the order using
any generator of the maximal ideal of the stalk and show that multiplying two nonzero
functions adds their divisors. The finite sum formula specializes this construction to a
smooth geometrically integral curve with a closed immersion into projective space over a
perfect field.

Source: ATLAS, *Orders of vanishing and principal divisors* (both paragraphs). The proofs
here use the scheme order and Weil divisor APIs of Mathlib and the closed-point results of
`CurvePointOrders`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Order IsLocalRing
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveSpace
open Function.locallyFinsuppWithin

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [field : Field k] {C : Over (Spec (.of k))}

section Proper

variable [proper : IsProper C.hom] [smooth : SmoothOfRelativeDimension 1 C.hom]
  [integral : IsIntegral C.left]

/-- The stalk at a closed point `x` of a smooth proper integral curve over a field is a
discrete valuation ring. -/
public theorem closedPointDVR {x : C.left} (hx : IsClosed {x}) :
    IsDiscreteValuationRing (C.left.presheaf.stalk x) := by
  refine pointDVR (C := C) ⟨x, ?_⟩
  rintro rfl
  have h (y : C.left) : y = genericPoint C.left := (genericPoint_specializes y).mem_closed hx rfl
  obtain ⟨p, q, hpq⟩ := one_le_krullDim_iff.mp
    (IsProperCurve.topologicalKrullDim_eq_one C.hom).ge
  have hlt := (irreducibleSetEquivPoints (α := C.left)).strictMono hpq
  exact hlt.ne ((h _).trans (h _).symm)

variable (f : C.left.functionFieldˣ) {x : C.left}

/-- At a closed point `x` of a smooth proper integral curve over a field, a nonzero
rational function `f` has positive order exactly when it comes from the maximal ideal
of the stalk, i.e. it has a zero at `x`. -/
public theorem ord_pos_iff_zero_at (hx : IsClosed {x}) :
    0 < Scheme.ord f.val x ↔ ∃ a ∈ maximalIdeal (C.left.presheaf.stalk x),
      algebraMap (C.left.presheaf.stalk x) C.left.functionField a = f.val := by
  have := closedPointDVR (C := C) hx
  rw [Int.lt_iff_add_one_le, zero_add]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := x) f.val).mpr
      (zero_le_one.trans h)
    have hne : a ≠ 0 := fun e => f.ne_zero (ha.symm.trans (e ▸ map_zero _))
    exact ⟨a, (Scheme.mem_maximalIdeal_iff_one_le_ord hne).mpr (ha.symm ▸ h), ha⟩
  · rintro ⟨a, h, ha⟩
    have hne : a ≠ 0 := fun e => f.ne_zero (ha.symm.trans (e ▸ map_zero _))
    rw [← ha]
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord hne).mp h

/-- At a closed point `x` of a smooth proper integral curve over a field, a nonzero
rational function `f` has negative order exactly when it is not regular at `x`, i.e. it
has a pole there. -/
public theorem ord_neg_iff_pole_at (hx : IsClosed {x}) :
    Scheme.ord f.val x < 0 ↔ ¬ ∃ a,
      algebraMap (C.left.presheaf.stalk x) C.left.functionField a = f.val := by
  have := closedPointDVR (C := C) hx
  rw [Scheme.exists_algebraMap_eq_iff_ord_nonneg, not_le]

/-- Let `f` be a nonzero rational function on a smooth proper integral curve over a field.
At a closed point `x`, for any generator `t` of the maximal ideal of the stalk and
integer `a`, the order of `f` is `a` exactly when `t ^ (-a) * f` comes from a unit in
the stalk. Thus the integer is unique and independent of the generator. -/
public theorem ord_eq_iff_uniformizer (hx : IsClosed {x}) {t : C.left.presheaf.stalk x}
    (ht : maximalIdeal (C.left.presheaf.stalk x) = Ideal.span {t}) (a : ℤ) :
    Scheme.ord f.val x = a ↔ ∃ u : (C.left.presheaf.stalk x)ˣ,
      algebraMap (C.left.presheaf.stalk x) C.left.functionField u.val =
        (algebraMap (C.left.presheaf.stalk x) C.left.functionField t) ^ (-a) * f.val := by
  have := closedPointDVR (C := C) hx
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  let z := (algebraMap (C.left.presheaf.stalk x) C.left.functionField t) ^ (-a) * f.val
  have hn := zpow_ne_zero (-a) (Scheme.algebraMap_functionField_ne_zero hirr.ne_zero)
  have hz : Scheme.ord z x = -a + Scheme.ord f.val x := by
    unfold z
    rw [Scheme.ord_mul hn f.ne_zero, Scheme.ord_zpow_algebraMap_irreducible hirr]
  constructor
  · intro h
    have ho : Scheme.ord z x = 0 := by rw [hz, h, neg_add_cancel]
    obtain ⟨b, hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := x) z).mpr ho.ge
    have hb0 : b ≠ 0 := fun e => (mul_ne_zero hn f.ne_zero) (hb.symm.trans (e ▸ map_zero _))
    have hu : IsUnit b := by
      rw [← notMem_maximalIdeal, Scheme.mem_maximalIdeal_iff_one_le_ord hb0, hb, ho]
      decide
    exact ⟨hu.unit, hb⟩
  · rintro ⟨u, hu⟩
    have ho : Scheme.ord z x = 0 := by
      unfold z
      rw [← hu, Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit]
    omega

/-- A nonzero rational function `f` on a smooth proper integral curve over a field is a
unit on some nonempty open `U`: both `f` and its inverse are regular there. The complement
is a finite set of closed points, and the order of `f` is zero throughout `U`. -/
public theorem exists_unit_on_cofinite_open :
    ∃ U : C.left.Opens, ∃ _ : Nonempty U, ∃ u : Γ(C.left, U)ˣ,
      C.left.germToFunctionField U u.val = f.val ∧ (U : Set C.left)ᶜ.Finite ∧
      (∀ x ∉ U, IsClosed {x}) ∧ ∀ x ∈ U, Scheme.ord f.val x = 0 := by
  obtain ⟨U, _, s, hU, hs, hu⟩ := exists_isUnit_germ_eq C.left f.val f.ne_zero
  have hη : genericPoint C.left ∈ U :=
    (genericPoint_specializes hU.some.val).mem_open U.isOpen hU.some.property
  have hne (x : C.left) (hx : x ∉ U) : x ≠ genericPoint C.left := fun e => hx (e ▸ hη)
  refine ⟨U, hU, hu.unit, hs, ?_, fun x hx => point_closed (C := C) ⟨x, hne x hx⟩, ?_⟩
  · exact ((finite_compl (C := C) U).image Subtype.val).subset fun x hx =>
      ⟨⟨x, hne x hx⟩, hx, rfl⟩
  · intro x hx
    rw [← hs]
    exact Scheme.ord_of_isUnit hu hx

/-- The principal divisor of a nonzero rational function `f` on a smooth proper integral
curve over a field is the Weil divisor whose coefficients are the orders of `f`.

Source: ATLAS, *Orders of vanishing and principal divisors* (principal divisor formula). -/
@[expose] public def principalDivisor : AlgebraicCycle.weilDivisors C.left ℤ := by
  have hfin : (Function.support (Scheme.ord f.val)).Finite := by
    obtain ⟨U, _, _, _, hU, _, hzero⟩ := exists_unit_on_cofinite_open f
    exact hU.subset fun x hx hxU => hx (hzero x hxU)
  refine ⟨⟨Scheme.ord f.val, Set.subset_univ _, fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, hfin.inter_of_right _⟩⟩, ?_⟩
  intro x hx
  by_contra h
  exact hx (Scheme.ord_eq_zero_of_coheight_neq_one h f.val)

/-- The coefficient at any point `x` of the principal divisor of a nonzero rational
function `f` on a smooth proper integral curve over a field is the order at `x`. -/
@[simp] public theorem principalDivisor_apply (x : C.left) :
    (principalDivisor f).val x = Scheme.ord f.val x := rfl

/-- For two nonzero rational functions `f` and `g` on a smooth proper integral curve over a
field, the principal divisor of their product is the sum of their principal divisors. -/
public theorem principalDivisor_mul (g : C.left.functionFieldˣ) :
    principalDivisor (f * g) = principalDivisor f + principalDivisor g := by
  apply Subtype.ext
  exact Function.locallyFinsuppWithin.ext fun _ => Scheme.ord_mul f.ne_zero g.ne_zero

end Proper

/-- A scheme `C` over a field with a closed immersion `i` into projective `n`-space over
that field is proper over the field. -/
public theorem isProper_of_projectiveSpace_immersion {n : ℕ} (i : C ⟶ projectiveSpace k n)
    [closed : IsClosedImmersion i.left] : IsProper C.hom := by
  have : IsProper (projectiveSpace k n).hom := ProjSpace.isProper_π k n
  rw [← Over.w i]
  infer_instance

open scoped Classical in
/-- On a smooth geometrically integral curve `C` over a perfect field, projective via a
closed immersion `i` into projective `n`-space, each nonzero rational function `f` has
principal divisor the finite sum of its orders times the corresponding points. The index
set consists exactly of the points of nonzero order, all closed. Perfectness is part of
the stated setting but is not needed for the order calculation. -/
public theorem principalDivisor_eq_sum [_perfect : PerfectField k]
    [smooth : SmoothOfRelativeDimension 1 C.hom] [geometric : GeometricallyIntegral C.hom]
    {n : ℕ} (i : C ⟶ projectiveSpace k n) [closed : IsClosedImmersion i.left] :
    let _ : IsProper C.hom := isProper_of_projectiveSpace_immersion i
    let _ : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
    ∀ f : C.left.functionFieldˣ, ∃ S : Finset C.left,
      (∀ x, x ∈ S ↔ Scheme.ord f.val x ≠ 0) ∧ (∀ x ∈ S, IsClosed {x}) ∧
      (principalDivisor f).val = ∑ x ∈ S, single x (Scheme.ord f.val x) := by
  intro proper integral f
  have h := (principalDivisor f).val.finite_support
  refine ⟨h.toFinset, fun x => h.mem_toFinset, ?_, (sum_apply_smul_single_eq_self_on_univ h).symm⟩
  obtain ⟨U, _, _, _, _, hclosed, hzero⟩ := exists_unit_on_cofinite_open f
  exact fun x hx => hclosed x fun hxU => (h.mem_toFinset.mp hx) (hzero x hxU)

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
