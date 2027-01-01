/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.BoundaryPoleColumns
public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartCohomology
import Mathlib.Data.Int.Interval

/-!
# Finite dimensionality of principal parts modulo rational functions

A complete interval of orders at a point suffices to cancel any principal
part in that interval. Apply this first with families supported at one point,
giving a finite spanning set for fixed bounds. Then apply it to the boundary
functions at each step to reduce to those fixed bounds. Affine pole clearing
puts every family in some step modulo a diagonal rational function.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]

private theorem cancel_interval (P : Submodule k (restricted C)) (x : Point C)
    (lo hi : ℤ) (hle : lo ≤ hi) (b : Point C → ℤ)
    (cols : ∀ j, lo ≤ j → j < hi → ∃ u ∈ P, u.val x ≠ 0 ∧ Scheme.ord (u.val x) x.val = j ∧
      ∀ y, y ≠ x → u.val y ∈ lattice y (b y))
    (z : C.left.functionField) (hz : z ∈ lattice x lo) :
    ∃ u ∈ P, z - u.val x ∈ lattice x hi ∧ ∀ y, y ≠ x → u.val y ∈ lattice y (b y) := by
  by_cases hj : lo = hi
  · subst lo; exact ⟨0, P.zero_mem, by simpa using hz, by simp⟩
  · have hl : lo + 1 ≤ hi := by omega
    obtain ⟨v, hv, hn, he, hy⟩ := cols lo le_rfl (by omega)
    obtain ⟨c, hc⟩ := cancel_leading x hn (he.symm ▸ hz)
    rw [he] at hc
    obtain ⟨u, hu, hu', hy'⟩ := cancel_interval P x (lo + 1) hi hl b
      (fun i h => cols i (by omega)) _ hc
    refine ⟨c • v + u, P.add_mem (P.smul_mem _ hv) hu, ?_, fun y h =>
      (lattice y (b y)).add_mem ((lattice y (b y)).smul_mem _ (hy _ h)) (hy' _ h)⟩
    change z - (c • v.val x + u.val x) ∈ lattice x hi
    rw [← sub_sub]
    exact hu'
termination_by (hi - lo).toNat
decreasing_by omega

private theorem raise_bounds (P : Submodule k (restricted C)) (a b : Point C → ℤ)
    (hab : ∀ x, a x ≤ b x) (hf : Set.Finite {x | a x < b x})
    (cols : ∀ x j, a x ≤ j → j < b x →
      ∃ u ∈ P, u.val x ≠ 0 ∧ Scheme.ord (u.val x) x.val = j ∧
        ∀ y, y ≠ x → u.val y ∈ lattice y (b y))
    (upper : ∀ v : restricted C, (∀ x, v.val x ∈ lattice x (b x)) → v ∈ P)
    (v : restricted C) (hv : ∀ x, v.val x ∈ lattice x (a x)) : v ∈ P := by
  have aux {T : Set (Point C)} (ht : T.Finite) (w : restricted C)
      (hw : ∀ x, w.val x ∈ lattice x (a x))
      (hg : ∀ x ∉ T, w.val x ∈ lattice x (b x)) : w ∈ P := by
    induction T, ht using Set.Finite.induction_on generalizing w with
    | empty => exact upper _ fun x => hg x (by simp)
    | @insert x T hx _ ih =>
      obtain ⟨u, hu, he, hy⟩ := cancel_interval P x _ _ (hab x) b (cols x) _ (hw x)
      suffices w - u ∈ P from (P.sub_mem_iff_left hu).mp this
      apply ih
      · intro y
        by_cases h : y = x
        · subst y; exact lattice_anti x (hab x) he
        exact (lattice y _).sub_mem (hw y) (lattice_anti y (hab y) (hy y h))
      · intro y h
        by_cases hn : y = x
        · subst y; exact he
        exact (lattice y _).sub_mem (hg y (by simp [hn, h])) (hy y hn)
  exact aux hf v hv fun x hx => lattice_anti x (le_of_not_gt hx) (hv x)

omit [IsAlgClosed k] in
/-- At one nongeneric point on a smooth proper integral curve a restricted family
supported there can have any prescribed order by `exists_order`. -/
public theorem single_order (x : Point C) (j : ℤ) :
    ∃ v : restricted C, v.val x ≠ 0 ∧ Scheme.ord (v.val x) x.val = j ∧
      ∀ y, y ≠ x → v.val y = 0 := by
  classical
  obtain ⟨z, hz, h⟩ := exists_order x j
  let v : Point C → C.left.functionField := Pi.single x z
  have he (y) (hy : y ≠ x) : v y = 0 := Pi.single_eq_of_ne hy _
  have hv : v ∈ restricted C := by
    refine (Set.finite_singleton x).subset fun y hy => ?_
    by_contra hne
    exact hy (by rw [he y hne]; exact Submodule.zero_mem _)
  refine ⟨⟨v, hv⟩, ?_, ?_, he⟩
  · change v x ≠ 0
    simpa [v] using hz
  · change Scheme.ord (v x) x.val = j
    simpa [v] using h

private theorem finite_window (a : Point C → ℤ) (ha : {x | a x < 0}.Finite) :
    ∃ W : Submodule k (restricted C), Module.Finite k W ∧
      ∀ v : restricted C, (∀ x, v.val x ∈ lattice x (a x)) →
        v ∈ principal (0 : Point C →₀ ℤ) ⊔ W := by
  choose u hn he hu using (single_order (C := C))
  let T := ⋃ x ∈ {x | a x < 0}, u x '' Set.Ico (a x) 0
  have ht : T.Finite := ha.biUnion fun x _ => (Set.finite_Ico _ _).image _
  let W := Submodule.span k T
  refine ⟨W, Module.Finite.span_of_finite k ht, fun v hv => ?_⟩
  refine raise_bounds _ (fun x => min (a x) 0) (fun _ => 0)
    (fun x => min_le_right _ _) (by simpa using ha) ?_ ?_ v
    (fun x => lattice_anti x (min_le_left _ _) (hv x))
  · intro x j hj hj'
    have hx : a x < 0 := by omega
    have hw : u x j ∈ W := Submodule.subset_span (Set.mem_iUnion₂.mpr
      ⟨x, hx, j, ⟨by omega, hj'⟩, rfl⟩)
    exact ⟨_, Submodule.mem_sup_right hw, hn x j, he x j,
      fun y hy => by rw [hu _ _ _ hy]; exact Submodule.zero_mem _⟩
  · intro w hw
    apply Submodule.mem_sup_left
    apply Submodule.mem_sup_left
    exact mem_box.mpr (by simpa using hw)

private theorem span_window {U : C.left.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ W : Submodule k (restricted C), Module.Finite k W ∧
      principal (0 : Point C →₀ ℤ) ⊔ W = ⊤ := by
  obtain ⟨l, hu, hanti, hex, hcol⟩ := boundary_columns hU
  obtain ⟨W, hw, hbase⟩ := finite_window (l 0)
    ((finite_compl U).subset fun x hx h => (hu 0 x h).not_lt hx)
  let P := principal (0 : Point C →₀ ℤ) ⊔ W
  have step (m : ℕ) (v : restricted C) (hv : ∀ x, v.val x ∈ lattice x (l m x)) : v ∈ P := by
    induction m generalizing v with
    | zero => exact hbase v hv
    | succ m ih =>
      refine raise_bounds P (l (m + 1)) (l m) (fun x => hanti x (Nat.le_succ _))
        ((finite_compl U).subset fun x hx h => ?_) ?_ ih v hv
      · exact (lt_irrefl (0 : ℤ)) (by simpa only [Set.mem_ofPred_eq, hu _ x h] using hx)
      intro x j hj hj'
      obtain ⟨z, hz, he, hy⟩ := hcol m x j hj hj'
      exact ⟨diagonal C z, Submodule.mem_sup_left (Submodule.mem_sup_right
        (LinearMap.mem_range_self _ z)), hz, he,
          fun y hn => mem_lattice.mpr (.inr (hy y hn))⟩
  refine ⟨W, hw, top_unique fun v _ => ?_⟩
  obtain ⟨z, hz⟩ := clear_affine hU v
  let w := v - diagonal C z
  let S := {x : Point C | x.val ∉ U}
  have : Finite S := finite_compl U
  choose n hn using fun x : S => hex x.val x.property (Scheme.ord (w.val x.val) x.val.val)
  obtain ⟨m, hm⟩ := Finite.exists_le n
  have hv : w ∈ P := by
    apply step m
    intro x
    by_cases h : x.val ∈ U
    · rw [hu _ _ h]
      exact hz x h
    exact mem_lattice.mpr (.inr ((hanti x (hm ⟨x, h⟩)).trans (hn ⟨x, h⟩)))
  have hd : diagonal C z ∈ P := Submodule.mem_sup_left
    (Submodule.mem_sup_right (LinearMap.mem_range_self _ z))
  exact (P.sub_mem_iff_left hd).mp hv

/-- On a smooth proper integral curve over an algebraically closed field, principal
parts for the zero divisor modulo diagonal functions are finite-dimensional. -/
public theorem finite_principal_zero (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] :
    Module.Finite k (restricted C ⧸ principal (0 : Point C →₀ ℤ)) := by
  obtain ⟨U, hU, _, h, _⟩ := exists_isUnit_germ_eq C.left 1 one_ne_zero
  obtain ⟨W, hw, he⟩ := span_window (C := C) hU
  let P := principal (0 : Point C →₀ ℤ)
  apply Module.Finite.of_surjective (P.mkQ.comp W.subtype)
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_mkQ_eq_top]
  exact he

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
