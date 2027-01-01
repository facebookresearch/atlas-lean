/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import MathlibExt.AlgebraicGeometry.SmoothComponents
import MathlibExt.Topology.KrullDimensionOne
public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpace
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Order lattices on a smooth proper integral curve

The points other than the generic point have coheight one. Regularity makes
their local rings discrete valuation rings. A bound on order defines a vector
subspace of the function field once zero is included separately. Over an
algebraically closed base we can cancel a leading coefficient by a scalar.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Order IsLocalRing
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k]

variable (C : Over (Spec (.of k))) [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom]
  [IsIntegral C.left]

/-- The nongeneric points of an integral curve. -/
public abbrev Point := {x : C.left // x ≠ genericPoint C.left}

/-- A proper scheme over a field is Noetherian by local finite type and quasi-compactness. -/
public scoped instance curveNoetherian : AlgebraicGeometry.IsNoetherian C.left := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  exact ⟨⟩

private theorem dim_one : krullDim C.left = 1 :=
  (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.left))).symm.trans
    (IsProperCurve.topologicalKrullDim_eq_one C.hom)

variable {C}

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] in
private theorem not_max (x : Point C) : ¬ IsMax x.val := by
  have h : x.val ≤ genericPoint C.left :=
    Scheme.le_iff_specializes.mpr ((genericPoint_spec C.left).specializes trivial)
  exact fun e => x.property
    (((Scheme.le_iff_specializes.mp (e h)).antisymm (Scheme.le_iff_specializes.mp h)).eq)

/-- Every nongeneric point of a smooth proper integral curve is closed by
`isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one`. -/
public theorem point_closed (x : Point C) : IsClosed {x.val} :=
  (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one
    (IsProperCurve.topologicalKrullDim_eq_one C.hom).le x.val).resolve_right x.property

/-- Every nongeneric point of a smooth proper integral curve has coheight one. -/
public theorem point_coheight (x : Point C) : coheight x.val = 1 := by
  have h := coheight_le_krullDim x.val
  rw [dim_one] at h
  exact le_antisymm (by exact_mod_cast h) (Order.one_le_iff_ne_zero.mpr
    (coheight_ne_zero.mpr (not_max x)))

private theorem dvr (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (h : ringKrullDim R = 1) : IsDiscreteValuationRing R := by
  have hs : (maximalIdeal R).spanFinrank = 1 := by
    have h' := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans h
    exact_mod_cast h'
  obtain ⟨hp, hn⟩ := (Submodule.spanFinrank_eq_one_iff _).mp hs
  have hnf : ¬IsField R := fun hf => hn (isField_iff_maximalIdeal_eq.mp hf)
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 5 1).mp hp

/-- On a smooth proper integral curve the local ring at a nongeneric point is a DVR by
`isRegularLocalRing_stalk_of_smooth` and `IsDiscreteValuationRing.TFAE`. -/
public scoped instance pointDVR (x : Point C) :
    IsDiscreteValuationRing (C.left.presheaf.stalk x.val) := by
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := C.hom)
  have := isRegularLocalRing_stalk_of_smooth C.hom x.val
  apply dvr
  rw [ringKrullDim_stalk_eq_coheight, point_coheight, WithBot.coe_one]

/-- A nonempty open of a smooth proper integral curve misses finitely many points by
`finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one`. -/
public theorem finite_compl (U : C.left.Opens) [Nonempty U] :
    Set.Finite {x : Point C | x.val ∉ U} := by
  let Z := (U : Set C.left)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  have hz : Z ≠ Set.univ := by
    obtain ⟨x, hx⟩ := Classical.arbitrary U
    exact fun e => (show x ∈ Z from e.symm ▸ Set.mem_univ x) hx
  have hfin := finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one
    (IsProperCurve.topologicalKrullDim_eq_one C.hom).le hZ hz
  exact hfin.preimage (f := fun x : Point C => x.val) Subtype.val_injective.injOn

/-- Orders of a rational function on a smooth proper integral curve vanish away from a
finite set by `exists_isUnit_germ_eq` and `Scheme.ord_of_isUnit`. -/
public theorem finite_orders (z : C.left.functionField) :
    Set.Finite {x : Point C | Scheme.ord z x.val ≠ 0} := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨U, _, f, hU, rfl, hu⟩ := exists_isUnit_germ_eq C.left z hz
  exact (finite_compl U).subset fun _ hx h => hx (Scheme.ord_of_isUnit hu h)

/-- Scalars act on the function field of an integral scheme over a field via
`Scheme.stalkAlgebra` at the generic point. -/
public scoped instance functionAlgebra (C : Over (Spec (.of k))) [IsIntegral C.left] :
    Algebra k C.left.functionField :=
  Scheme.stalkAlgebra C (genericPoint C.left)

omit [SmoothOfRelativeDimension 1 C.hom] in
/-- On a proper integral scheme over a field, every scalar from that field has
order zero at each nongeneric point by `Scheme.ord_of_isUnit` and the convention for zero. -/
public theorem ord_scalar (x : Point C) (c : k) :
    Scheme.ord (algebraMap k C.left.functionField c) x.val = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map (globalScalarMap C.hom))
    (show x.val ∈ (⊤ : C.left.Opens) from trivial)

/-- At a nongeneric point of a smooth proper integral curve every integer occurs
as an order by `Scheme.ord_zpow_algebraMap_irreducible`. -/
public theorem exists_order (x : Point C) (n : ℤ) :
    ∃ z : C.left.functionField, z ≠ 0 ∧ Scheme.ord z x.val = n := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (C.left.presheaf.stalk x.val)
  refine ⟨_, zpow_ne_zero _ ?_, Scheme.ord_zpow_algebraMap_irreducible ht n⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ht.ne_zero

private theorem scalar_residue [IsAlgClosed k] (x : Point C) :
    Function.Surjective (fun c : k => C.left.Γevaluation x.val (globalScalarMap C.hom c)) := by
  let p : 𝟙_ (Over (Spec (.of k))) ⟶ C :=
    Over.homMk (pointOfClosedPoint C.hom x.val (point_closed x))
      (pointOfClosedPoint_comp _ _ _)
  have h : Scheme.pointOfSection p = x.val := pointOfClosedPoint_apply _ _ _ _
  rw [← h]
  exact Scheme.surjective_algebraMap_residueField_pointOfSection p

/-- The order lattice at a nongeneric point of a smooth proper integral curve with
integer lower bound `j`. Zero belongs for every bound. -/
@[expose] public def lattice (x : Point C) (j : ℤ) : Submodule k C.left.functionField where
  carrier := {z | z = 0 ∨ j ≤ Scheme.ord z x.val}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro a b (rfl | ha) hb
    · simpa using hb
    rcases hb with rfl | hb
    · right; simpa using ha
    by_cases h : a + b = 0
    · exact .inl h
    exact .inr ((le_min ha hb).trans (Scheme.ord_add (x := x.val) h))
  smul_mem' := by
    rintro c z (rfl | hz)
    · exact .inl (smul_zero _)
    rw [Algebra.smul_def]
    by_cases h : algebraMap k C.left.functionField c * z = 0
    · exact .inl h
    right
    rw [Scheme.ord_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), ord_scalar, zero_add]
    exact hz

/-- The zero case and order condition for membership at a nongeneric point of a
smooth proper integral curve. -/
public theorem mem_lattice {x : Point C} {j : ℤ} {z : C.left.functionField} :
    z ∈ lattice x j ↔ z = 0 ∨ j ≤ Scheme.ord z x.val := Iff.rfl

/-- Increasing the lower bound shrinks the order lattice at a nongeneric point of
a smooth proper integral curve. -/
public theorem lattice_anti (x : Point C) : Antitone (lattice x) := by
  intro a b h z hz
  exact (mem_lattice.mp hz).imp_right (h.trans ·)

/-- At a nongeneric point on a smooth proper integral curve over an algebraically
closed field every rational function of nonnegative order agrees with a base
scalar modulo the maximal ideal by
`Scheme.surjective_algebraMap_residueField_pointOfSection`. -/
public theorem scalar_approx [IsAlgClosed k] (x : Point C) {z : C.left.functionField}
    (hz : 0 ≤ Scheme.ord z x.val) :
    ∃ c : k, z - algebraMap k C.left.functionField c ∈ lattice x 1 := by
  obtain ⟨r, rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg z).mpr hz
  obtain ⟨c, hc⟩ := scalar_residue x (C.left.residue x.val r)
  let a := C.left.presheaf.germ ⊤ x.val trivial (globalScalarMap C.hom c)
  have ha : algebraMap (C.left.presheaf.stalk x.val) C.left.functionField a =
      algebraMap k C.left.functionField c :=
    C.left.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x.val) trivial _
  have hr : r - a ∈ maximalIdeal (C.left.presheaf.stalk x.val) := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  refine ⟨c, ?_⟩
  rw [← ha, ← map_sub, mem_lattice]
  by_cases h : r - a = 0
  · exact .inl (by rw [h, map_zero])
  exact .inr ((Scheme.mem_maximalIdeal_iff_one_le_ord h).mp hr)

/-- On a smooth proper integral curve over an algebraically closed field, at a
nongeneric point a nonzero rational function generates its order lattice
modulo the next one. -/
public theorem cancel_leading [IsAlgClosed k] (x : Point C) {u z : C.left.functionField}
    (hu : u ≠ 0) (hz : z ∈ lattice x (Scheme.ord u x.val)) :
    ∃ c : k, z - c • u ∈ lattice x (Scheme.ord u x.val + 1) := by
  rcases mem_lattice.mp hz with rfl | hz
  · exact ⟨0, by simp⟩
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨c, hc⟩ := scalar_approx x (z := z / u) (by rw [Scheme.ord_div _ h hu]; omega)
  refine ⟨c, ?_⟩
  rw [Algebra.smul_def, ← div_mul_cancel₀ z hu, ← sub_mul]
  rw [mem_lattice] at hc ⊢
  by_cases he : z / u - algebraMap k C.left.functionField c = 0
  · simp [he]
  right
  rw [Scheme.ord_mul he hu]
  have := hc.resolve_left he
  omega

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
