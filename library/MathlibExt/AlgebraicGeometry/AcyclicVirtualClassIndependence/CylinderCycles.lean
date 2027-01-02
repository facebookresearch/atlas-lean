/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.AffineCycles
public import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.Families

/-!
# Cylinder extension of Chow cycles

Extend the generic points of a closed subscheme before or after its closed
push. The equality for the parameter fibres gives descent to rational
equivalence on the given geometric Chow groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.GeometricChow
open MathlibExt.AlgebraicGeometry.GeometricChowOperators

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {X Y Z W : Scheme.{0}} {p : Y ⟶ X} {q : W ⟶ Z} {c d : ℕ}

private theorem point_eq {x y : X} (h : x ≤ y) (k : y ≤ x) : x = y :=
  ((Scheme.le_iff_specializes.mp k).antisymm (Scheme.le_iff_specializes.mp h)).eq

private theorem generic_iff (x : X) : x ∈ genericPoints X ↔ IsMax x := by
  constructor
  · intro h y hxy
    have hm : Maximal IsIrreducible (closure {x}) := h
    exact Scheme.le_iff_specializes.mpr (specializes_iff_closure_subset.mpr
      (hm.2 isIrreducible_singleton.closure (Scheme.le_iff_specializes.mp hxy).closure_subset))
  · intro hx
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro U hU hsub
    have hgen : IsGenericPoint hU.genericPoint (closure U) := hU.isGenericPoint_genericPoint_closure
    have he : x ≤ hU.genericPoint := Scheme.le_iff_specializes.mpr
      (hgen.specializes (subset_closure (hsub (subset_closure (Set.mem_singleton x)))))
    exact subset_closure.trans ((show closure U = closure {hU.genericPoint} from hgen.symm).le.trans
      (Scheme.le_iff_specializes.mp (hx he)).closure_subset)

private theorem components (t : X → Y) (ht : ∀ x, p (t x) = x)
    (le : ∀ x y, y ≤ t x ↔ p y ≤ x) :
    ∃ e : irreducibleComponents X ≃ irreducibleComponents Y,
      ∀ z, componentPoint Y (e z) = t (componentPoint X z) := by
  have ht' (x : genericPoints X) : t x ∈ genericPoints Y := by
    apply (generic_iff _).mpr
    intro y hy
    apply (le _ _).mpr
    apply (generic_iff _).mp x.property
    simpa only [ht] using p.continuous.specialization_monotone hy
  have inv (y : genericPoints Y) : t (p y) = y := by
    have h : y.val ≤ t (p y) := (le _ _).mpr le_rfl
    exact point_eq ((generic_iff _).mp y.property h) h
  have hp' (y : genericPoints Y) : p y ∈ genericPoints X := by
    apply (generic_iff _).mpr
    intro x hx
    have h := (generic_iff _).mp y.property ((le x y).mpr hx)
    simpa only [ht] using p.continuous.specialization_monotone h
  let e : genericPoints X ≃ genericPoints Y :=
    ⟨fun x => ⟨t x, ht' x⟩, fun y => ⟨p y, hp' y⟩,
      fun x => Subtype.ext (ht x), fun y => Subtype.ext (inv y)⟩
  refine ⟨genericPoints.equiv.symm.trans (e.trans genericPoints.equiv), fun z => ?_⟩
  exact congrArg Subtype.val (genericPoints.ofComponent_component (e (genericPoints.ofComponent z)))

private theorem over_closed {i : Z ⟶ X} {j : W ⟶ Y} (sq : IsPullback j q p i)
    (t : X → Y) (ht : ∀ x, p (t x) = x) (le : ∀ x y, y ≤ t x ↔ p y ≤ x)
    (u : Z → W) (hu : ∀ z, q (u z) = z) (le' : ∀ z w, w ≤ u z ↔ q w ≤ z) (z : Z) :
    j (u z) = t (i z) := by
  apply point_eq
  · apply (le _ _).mpr
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hu]
  · obtain ⟨w, hw, hw'⟩ := Scheme.exists_preimage_of_isPullback sq (t (i z)) z (ht _)
    have he : w ≤ u z := (le' _ _).mpr hw'.le
    exact hw ▸ j.continuous.specialization_monotone he

private def stretch [IsNoetherian X] (t : X → Y) (d c : ℕ) :
    CycleGroup X d →ₗ[ℚ] CycleGroup Y (d + c) :=
  dimensionProjection Y (d + c) ∘ₗ relabel t ∘ₗ (cyclesOfDimension X d).subtype

private theorem on_atom [IsNoetherian X] (t : X → Y)
    (h : ∀ x, Order.height (t x) = Order.height x + c) (d : ℕ) (x : X) :
    stretch t d c (dimensionProjection X d (atom X x)) =
      dimensionProjection Y (d + c) (atom Y (t x)) := by
  rw [stretch, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, project_atom]
  by_cases hx : Order.height x = d
  · rw [ite_eq_left hx, relabel_atom]
  · rw [ite_eq_right hx, map_zero, map_zero]
    apply Subtype.ext
    rw [project_atom, h, Nat.cast_add, ite_eq_right]
    · rfl
    · exact fun he => hx (ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top c) he)

private theorem compare [IsNoetherian X] [IsAffine Z] [IsNoetherian Z] [IsNoetherian W]
    {i : Z ⟶ X} {j : W ⟶ Y} (sq : IsPullback j q p i) (hp : Cylinder c p)
    (t : X → Y) (ht : ∀ x, p (t x) = x) (le : ∀ x y, y ≤ t x ↔ p y ≤ x)
    (h : ∀ x, Order.height (t x) = Order.height x + c) (d : ℕ) :
    stretch t d c (dimensionProjection X d (relabel i (fundamentalCycle Z))) =
      dimensionProjection Y (d + c) (relabel j (fundamentalCycle W)) := by
  obtain ⟨u, hu⟩ := (hp.baseChange sq).lifts
  obtain ⟨e, he⟩ := components u (fun z => (hu z).1) (fun z => (hu z).2.1)
  have nat := over_closed sq t ht le u (fun z => (hu z).1) (fun z => (hu z).2.1)
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have : Finite (irreducibleComponents W) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents Z)
  let := Fintype.ofFinite (irreducibleComponents W)
  rw [fundamental_sum, fundamental_sum]
  simp only [map_sum, map_smul, relabel_atom]
  apply Fintype.sum_equiv e
  intro z
  rw [he, (hu _).2.2.2, nat, on_atom t h]

/-- For a cylinder of rank `c` over an affine Noetherian complex scheme with Noetherian
source, there is a linear map raising Chow degree `d` to `d + c` that carries the pushed
dimension-`d` fundamental cycle of every closed Noetherian subscheme to the corresponding
class of its Noetherian scheme-theoretic pullback. -/
public theorem chow_extension {U V : ComplexScheme} [IsAffine U.left] [IsNoetherian U.left]
    [IsNoetherian V.left] (f : V ⟶ U) (hf : Cylinder c f.left) (d : ℕ) :
    ∃ T : ChowGroup U d →ₗ[ℚ] ChowGroup V (d + c),
      ∀ {Z W : Scheme.{0}} [IsNoetherian Z] [IsNoetherian W]
        (i : Z ⟶ U.left) (j : W ⟶ V.left) [IsClosedImmersion i]
        (q : W ⟶ Z), IsPullback j q f.left i →
        T ((rationalEquivalences U d).mkQ
          (dimensionProjection U.left d (relabel i (fundamentalCycle Z)))) =
        (rationalEquivalences V (d + c)).mkQ
          (dimensionProjection V.left (d + c) (relabel j (fundamentalCycle W))) := by
  obtain ⟨t, ht⟩ := hf.lifts
  have main {Z W : Scheme.{0}} [IsNoetherian Z] [IsNoetherian W]
      {i : Z ⟶ U.left} {j : W ⟶ V.left} [IsClosedImmersion i]
      {q : W ⟶ Z} (sq : IsPullback j q f.left i) :
      stretch t d c (dimensionProjection U.left d (relabel i (fundamentalCycle Z))) =
        dimensionProjection V.left (d + c) (relabel j (fundamentalCycle W)) := by
    have : IsAffine Z := isAffine_of_isAffineHom i
    exact compare sq hf t (fun x => (ht x).1) (fun x => (ht x).2.1) (fun x => (ht x).2.2.1) d
  have desc : rationalEquivalences U d ≤
      (rationalEquivalences V (d + c)).comap (stretch t d c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨F, rfl⟩
    obtain ⟨G, hG⟩ := transport f hf F
    have fibres (a : ℂ) : stretch t d c (F.fibreCycle a) = G.fibreCycle a := by
      obtain ⟨q, sq⟩ := hG a
      have : IsClosedImmersion (F.fibreInclusion a) := by
        unfold FlatFamily.fibreInclusion; infer_instance
      have : IsClosedImmersion (G.fibreInclusion a) := by
        unfold FlatFamily.fibreInclusion; infer_instance
      rw [FlatFamily.fibreCycle, FlatFamily.fibreCycle, closed_map, closed_map]
      exact main sq.flip
    change stretch t d c F.difference ∈ rationalEquivalences V (d + c)
    rw [FlatFamily.difference, map_sub, fibres, fibres]
    exact Submodule.subset_span ⟨G, rfl⟩
  refine ⟨Submodule.mapQ _ _ (stretch t d c) desc, ?_⟩
  intro Z W _ _ i j _ q sq
  exact congrArg ((rationalEquivalences V (d + c)).mkQ) (main sq)

end MathlibExt.AlgebraicGeometry.POTCylinder
