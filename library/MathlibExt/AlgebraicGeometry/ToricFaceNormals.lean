/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ToricMinkowskiWeights
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Primitive normals to faces of rational fans

The lattice of each cone spans its real span by rationality, and the integral quotient by a
face lattice embeds in the corresponding real quotient. Rank-nullity therefore gives a free
rank-one image for a facet. An integral cone generator outside the face span fixes its sign.

Reference: Fulton–Sturmfels, *Intersection Theory on Toric Varieties*, §1, formula (1.1).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ToricMinkowskiWeights
open FiniteToricCoordinates Module Submodule
variable {n : ℕ}

private theorem latticeRank (σ : Cone n) (hσ : IsRational σ) :
    finrank ℤ (coneLattice σ) = coneDimension σ := by
  let f := (latticeCast n).toIntLinearMap
  let L := (coneLattice σ).toIntSubmodule.map f
  have inj : Function.Injective f := fun a b h ↦ funext fun i ↦ by
    have e : ((a i : ℤ) : ℝ) = (b i : ℤ) := congrFun h i
    exact_mod_cast e
  let S := span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have hLS : L ≤ S := by
    rintro _ ⟨v, _, rfl⟩
    exact ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ _).2 fun i ↦ ⟨v i, rfl⟩
  have : DiscreteTopology L := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hLS) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective _)
  have hspan : span ℝ (L : Set (RealSpace n)) = coneSpan σ := by
    apply le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · obtain ⟨s, hs⟩ := hσ
      intro x hx
      rw [hs] at hx
      apply span_mono _ (PointedCone.hull_le_span ℝ _ hx)
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v, ?_, rfl⟩
      change latticeCast n v ∈ coneSpan σ
      rw [hs]
      exact subset_span (PointedCone.subset_hull ⟨v, hv, rfl⟩)
  have hd : DiscreteTopology (span ℤ (L : Set (RealSpace n))) := by rw [span_eq]; infer_instance
  have he := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, span_eq, hspan] at he
  exact (Submodule.equivMapOfInjective f inj (coneLattice σ).toIntSubmodule).finrank_eq.trans
    he.symm

private theorem quotientTorsionFree (τ : Cone n) :
    Module.IsTorsionFree ℤ (Lattice n ⧸ coneLattice τ) := by
  -- Embed the integral quotient into the real quotient by the same span.
  let f := ((coneSpan τ).mkQ.toAddMonoidHom.comp (latticeCast n))
  let g := QuotientAddGroup.lift (coneLattice τ) f (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).2 hx)
  have hg : Function.Injective g := by
    apply (AddMonoidHom.ker_eq_bot_iff _).1
    apply le_antisymm _ bot_le
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      intro hx
      exact (QuotientAddGroup.eq_zero_iff x).2 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro k v h
  have hh := congrArg g h
  rw [map_zsmul, map_zero] at hh
  rw [← Int.cast_smul_eq_zsmul ℝ] at hh
  exact (smul_eq_zero.mp hh).imp (by exact_mod_cast id) (fun e ↦ hg (e.trans g.map_zero.symm))

private theorem imageGenerator {σ τ : Cone n} (hs : IsRational σ) (ht : IsRational τ)
    (h : τ ≤ σ) (hd : coneDimension τ + 1 = coneDimension σ) :
    ∃ v ∈ coneLattice σ, (QuotientAddGroup.mk' (coneLattice τ)) v ≠ 0 ∧
      (coneLattice σ).map (QuotientAddGroup.mk' (coneLattice τ)) =
        AddSubgroup.zmultiples ((QuotientAddGroup.mk' (coneLattice τ)) v) := by
  let S := (coneLattice σ).toIntSubmodule
  let T := (coneLattice τ).toIntSubmodule
  let q := QuotientAddGroup.mk' (coneLattice τ)
  let f := q.toIntLinearMap.comp S.subtype
  have hTS : T ≤ S := by
    intro x hx
    change latticeCast n x ∈ coneSpan σ
    change latticeCast n x ∈ Submodule.span ℝ (τ : Set (RealSpace n)) at hx
    exact Submodule.span_mono (R := ℝ) (s := (τ : Set (RealSpace n)))
      (t := (σ : Set (RealSpace n))) h hx
  have hk : LinearMap.ker f = T.comap S.subtype := by
    ext x
    exact QuotientAddGroup.eq_zero_iff x.val
  have hker := (comapSubtypeEquivOfLe hTS).finrank_eq
  have hadd := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hk, hker] at hadd
  have h1 : finrank ℤ (LinearMap.range f) = 1 := by
    have hs' : finrank ℤ S = coneDimension σ := latticeRank σ hs
    have ht' : finrank ℤ T = coneDimension τ := latticeRank τ ht
    omega
  have : Module.IsTorsionFree ℤ (Lattice n ⧸ coneLattice τ) := quotientTorsionFree τ
  let b := Module.finBasisOfFinrankEq ℤ (LinearMap.range f) h1
  obtain ⟨v, hv⟩ := (b 0).property
  refine ⟨v, v.property, ?_, le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr ⟨v, v.property, rfl⟩)⟩
  · change f v ≠ 0
    rw [hv]
    exact fun he ↦ b.ne_zero 0 (Subtype.ext he)
  · rintro _ ⟨w, hw, rfl⟩
    let x : LinearMap.range f := ⟨q w, ⟨⟨w, hw⟩, rfl⟩⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨b.repr x 0, ?_⟩
    change _ • f v = x.val
    rw [hv]
    exact congrArg Subtype.val (by simpa using b.sum_repr x : b.repr x 0 • b 0 = x)

private theorem outsideFace {σ τ : Cone n} (hs : IsRational σ)
    (hd : coneDimension τ + 1 = coneDimension σ) :
    ∃ u : Lattice n, latticeCast n u ∈ σ ∧ u ∉ coneLattice τ := by
  obtain ⟨s, rfl⟩ := hs
  by_contra! h
  have hle : coneSpan (PointedCone.hull ℝ (latticeCast n '' (s : Set _))) ≤ coneSpan τ := by
    apply span_le.mpr
    intro x hx
    apply (span_le.mpr ?_ : span ℝ (latticeCast n '' (s : Set _)) ≤ coneSpan τ)
      (PointedCone.hull_le_span ℝ _ hx)
    rintro _ ⟨u, hu, rfl⟩
    exact h u (PointedCone.subset_hull ⟨u, hu, rfl⟩)
  have := Submodule.finrank_mono hle
  unfold coneDimension at hd
  omega

private theorem positiveLift {σ τ : Cone n} {u v : Lattice n} {k : ℤ}
    (hu : latticeCast n u ∈ σ) (hk : 0 < k)
    (he : (QuotientAddGroup.mk' (coneLattice τ)) (k • v) =
      (QuotientAddGroup.mk' (coneLattice τ)) u) :
    ∃ x ∈ σ, ∃ y ∈ coneSpan τ, latticeCast n v = x + y := by
  have hd := QuotientAddGroup.eq_iff_sub_mem.mp he
  change latticeCast n (k • v - u) ∈ coneSpan τ at hd
  rw [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹ • latticeCast n u, σ.smul_mem (inv_nonneg.mpr hk'.le) hu,
    _, (coneSpan τ).smul_mem (k : ℝ)⁻¹ hd, ?_⟩
  rw [← smul_add, add_sub_cancel, inv_smul_smul₀ hk'.ne']

private theorem existsFaceNormal (F : FiniteFan n) (σ τ : F.Face) (h : τ.val.IsFaceOf σ.val)
    (hd : coneDimension τ.val + 1 = coneDimension σ.val) : Nonempty (FaceNormal F σ τ) := by
  let q := QuotientAddGroup.mk' (coneLattice τ.val)
  have hs := F.rational σ.val σ.property
  obtain ⟨v, hv, hn, hp⟩ := imageGenerator hs (F.rational τ.val τ.property) h.le hd
  obtain ⟨u, hu, hnu⟩ := outsideFace hs hd
  have him : q u ∈ (coneLattice σ.val).map q := ⟨u, subset_span hu, rfl⟩
  rw [hp] at him
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp him
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hz : q u = 0 := by simpa only [zero_zsmul] using hk.symm
    exact hnu ((QuotientAddGroup.eq_zero_iff u).1 hz)
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · refine ⟨⟨-v, (coneLattice σ.val).neg_mem hv, by simpa using hn,
      by simpa using hp, positiveLift hu (neg_pos.mpr hneg) ?_⟩⟩
    simpa [q] using hk
  · exact ⟨⟨v, hv, hn, hp, positiveLift hu hpos (by simpa [q] using hk)⟩⟩

end MathlibExt.AlgebraicGeometry.ToricMinkowskiWeights

namespace WantedExt.AlgebraicGeometry.ToricMinkowskiWeightsWanted
open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
open MathlibExt.AlgebraicGeometry.ToricMinkowskiWeights

/-- Choose, for each facet $\tau$ of each cone $\sigma$ of a finite rational fan, a vector of
$N_\sigma$ whose class generates $N_\sigma/N_\tau$ and lies on the side of $\sigma$
(`FaceNormal`).

Fulton–Sturmfels, *Intersection Theory on Toric Varieties*, §1, formula (1.1), take "a lattice
point in σ whose image generates the 1-dimensional lattice Nσ/Nτ"; the vector chosen here has the
same class, but need only lie in $\sigma + \operatorname{span}_{\mathbb{R}} \tau$, not in $\sigma$
itself. -/
noncomputable def normalData (n : ℕ) (F : FiniteFan n) : NormalData F where
  normal σ τ h hd := Classical.choice (existsFaceNormal F σ τ h hd)

end WantedExt.AlgebraicGeometry.ToricMinkowskiWeightsWanted
