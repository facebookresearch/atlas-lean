/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Steinhaus.GridCoordinates
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Rat.Encodable

/-!
# Finite supports in a real transcendence basis

Fix a transcendence basis of the complex numbers over the rationals consisting
of real elements. The support of a point is the least subset over which it is
algebraic. Intersections of closures inside an independent set make this least
support well-defined. Exchanging a single generator for the point gives an
algebraic relation between the point and its complex conjugate.
-/

noncomputable section

namespace MathlibExt.Geometry.Steinhaus

local notation "cj" => starRingEnd ℂ
local notation "M" => AlgebraicIndependent.matroid ℚ ℂ

private theorem algebraic_I (R : Type) [CommRing R] [Nontrivial R] [Algebra R ℂ] :
    IsAlgebraic R Complex.I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

private theorem real_basis_exists :
    ∃ b ⊆ Set.range Complex.ofReal, (M).IsBase b := by
  let R := Algebra.adjoin ℚ (Set.range Complex.ofReal)
  have hr (r : ℝ) : IsAlgebraic R (r : ℂ) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_, Algebra.subset_adjoin ⟨r, rfl⟩⟩ : R)
  have : Algebra.IsAlgebraic R ℂ := by
    refine ⟨fun x => ?_⟩
    rw [← Complex.re_add_im x]
    exact (hr _).add ((hr _).mul (algebraic_I R))
  exact exists_isTranscendenceBasis_subset (R := ℚ) (Set.range Complex.ofReal)

private def basis : Set ℂ := Classical.choose real_basis_exists

private theorem basis_base : (M).IsBase basis := real_basis_exists.choose_spec.2

/-- The complex subfield algebraic over the rationals and the elements
of the fixed real transcendence basis that lie in `s`. -/
public def supportField (s : Set ℂ) : Subfield ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ (s ∩ basis)) ℂ).toSubfield

private theorem mem_supportField_iff {x : ℂ} {s : Set ℂ} :
    x ∈ supportField s ↔ IsAlgebraic (Algebra.adjoin ℚ (s ∩ basis)) x :=
  mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff

private theorem field_eq (s : Set ℂ) : (supportField s : Set ℂ) = (M).closure (s ∩ basis) := by
  ext x
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, mem_supportField_iff,
    SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

private theorem exists_support (x : ℂ) :
    ∃ t : Finset ℂ, ∀ s : Set ℂ, x ∈ supportField s ↔ (t : Set ℂ) ⊆ s := by
  classical
  have hx : x ∈ (M).closure basis := by rw [basis_base.closure_eq]; exact Set.mem_univ _
  obtain ⟨u, hu, hfin, _, hxu⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hx
  let A := {t : Set ℂ | t ⊆ u ∧ x ∈ (M).closure t}
  have hf : A.Finite := hfin.powerset.subset fun _ h => h.1
  obtain ⟨t, ⟨htu, hxt⟩, hmin⟩ := hf.exists_minimal ⟨u, Set.Subset.rfl, hxu⟩
  have ht : t ⊆ basis := htu.trans hu
  refine ⟨(hfin.subset htu).toFinset, fun s => ?_⟩
  rw [Set.Finite.coe_toFinset, ← SetLike.mem_coe, field_eq]
  constructor
  · intro h
    have hi := basis_base.indep.subset (Set.union_subset ht
      (Set.inter_subset_right (s := s) (t := basis)))
    have hi' : x ∈ (M).closure (t ∩ (s ∩ basis)) := by
      rw [hi.closure_inter_eq_inter_closure]
      exact ⟨hxt, h⟩
    exact (hmin ⟨Set.inter_subset_left.trans htu, hi'⟩ Set.inter_subset_left).trans
      (Set.inter_subset_right.trans Set.inter_subset_left)
  · intro h
    exact (M).closure_subset_closure (Set.subset_inter h ht) hxt

/-- The least finite subset of the fixed real transcendence basis which,
together with the rationals, generates a field over which the point is algebraic. -/
public def support (x : ℂ) : Finset ℂ := (exists_support x).choose

/-- Field membership is equivalent to containment of the point's support. -/
public theorem mem_supportField {x : ℂ} {s : Set ℂ} :
    x ∈ supportField s ↔ (support x : Set ℂ) ⊆ s :=
  (exists_support x).choose_spec s

/-- Membership in the support field of a finite set is equivalent to
containment of the support as a finite set. -/
public theorem mem_finsetField {x : ℂ} {s : Finset ℂ} :
    x ∈ supportField ↑s ↔ support x ⊆ s := by
  rw [mem_supportField, Finset.coe_subset]

/-- The support field of a finite set is countable. -/
public theorem countable_supportField (s : Finset ℂ) : Countable (supportField ↑s) := by
  let t := (s : Set ℂ) ∩ basis
  have : Countable t := (s.finite_toSet.inter_of_left basis).countable.to_subtype
  have : Countable (IntermediateField.adjoin ℚ t) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact (IntermediateField.cardinalMk_adjoin_le ℚ t).trans (by simp)
  have he : (supportField ↑s : Set ℂ) = {x : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ t) x} :=
    Set.ext fun _ => mem_algebraicClosure_iff
  change Set.Countable (supportField ↑s : Set ℂ)
  rw [he]
  exact Algebraic.countable _ _

/-- Each point outside a support field is transcendental over it. -/
public theorem transcendental_of_notMem {s : Set ℂ} {x : ℂ} (hx : x ∉ supportField s) :
    Transcendental (supportField s) x := by
  let K := IntermediateField.adjoin ℚ (s ∩ basis)
  intro h
  apply hx
  change IsAlgebraic (algebraicClosure K ℂ) x at h
  exact mem_algebraicClosure_iff.mpr (h.restrictScalars K)

/-- Every support field contains all points with rational coordinates. -/
public theorem rationalGrid_le_supportField (s : Set ℂ) : rationalGrid ≤ supportField s := by
  have hi : Complex.I ∈ supportField s := mem_supportField_iff.mpr (algebraic_I _)
  rintro x ⟨m, hm, a, ha⟩
  have h0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show x = grid a / m from (eq_div_iff h0).mpr ((mul_comm _ _).trans ha)]
  exact div_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) hi)) (natCast_mem _ _)

/-- Each support field is stable under complex conjugation. -/
public theorem conj_mem_supportField {s : Set ℂ} {x : ℂ} (hx : x ∈ supportField s) :
    cj x ∈ supportField s := by
  let R := Algebra.adjoin ℚ (s ∩ basis)
  have fixed (x : ℂ) (h : x ∈ R) : cj x = x := by
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := real_basis_exists.choose_spec.1 hx.2
      exact Complex.conj_ofReal r
    | algebraMap => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let f : ℂ →ₐ[R] ℂ := { cj with commutes' := fun a => fixed _ a.property }
  exact mem_supportField_iff.mpr ((mem_supportField_iff.mp hx).algHom f)

/-- If `x` is outside the support field of `s` and belongs to that of
`insert b s`, then its conjugate is algebraic over the ring obtained by
adjoining `x` to the original support field. -/
public theorem conj_algebraic {s : Set ℂ} {b x : ℂ}
    (hx : x ∈ supportField (insert b s)) (hn : x ∉ supportField s) :
    IsAlgebraic (Algebra.adjoin (supportField s) ({x} : Set ℂ)) (cj x) := by
  let t := s ∩ basis
  have hs : (supportField (insert b s) : Set ℂ) ⊆ (M).closure (insert b t) := by
    rw [field_eq]
    apply (M).closure_subset_closure
    rintro y ⟨hy | hy, h⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩
  have he : (M).closure (insert x t) = (M).closure (insert b t) :=
    Matroid.closure_insert_congr ⟨hs hx, by rwa [← field_eq]⟩
  have hc := hs (conj_mem_supportField hx)
  rw [← he, AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
    Subalgebra.mem_algebraicClosure] at hc
  let R := Algebra.adjoin ℚ (insert x t)
  let S := Algebra.adjoin (supportField s) ({x} : Set ℂ)
  have hle : R ≤ S.restrictScalars ℚ := by
    apply Algebra.adjoin_le
    rintro y (rfl | hy)
    · exact Algebra.subset_adjoin (Set.mem_singleton _)
    have hy' : y ∈ supportField s := by
      rw [← SetLike.mem_coe, field_eq]
      exact (M).mem_closure_of_mem hy (Set.subset_univ _)
    exact S.algebraMap_mem (⟨y, hy'⟩ : supportField s)
  let : Algebra R S := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower R S ℂ := .of_algebraMap_eq fun _ => rfl
  exact hc.extendScalars (Subalgebra.inclusion_injective hle)

end MathlibExt.Geometry.Steinhaus
