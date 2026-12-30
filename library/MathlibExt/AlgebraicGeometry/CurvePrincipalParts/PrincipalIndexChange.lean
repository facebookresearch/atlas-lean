/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurveFrameLattices
public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.FinitePrincipalWindow
public import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The index change from allowing one more pole

Increasing one coefficient of a divisor adds a single direction to the
space of allowed families. If the new direction is principal, one more
independent rational function meets the bounds. Otherwise the principal
part quotient loses one dimension. Both conclusions transfer finiteness
in both directions. Starting at the zero divisor therefore justifies all
uses of finite-dimensional rank formulas for arbitrary divisors.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]

private theorem box_step (d : Point C →₀ ℤ) (x : Point C) :
    ∃ u : restricted C, u ∉ box d ∧
      box (d + Finsupp.single x 1) = box d ⊔ Submodule.span k {u} := by
  classical
  obtain ⟨u, hn, he, hu⟩ := single_order x (-d x - 1)
  let e := d + Finsupp.single x 1
  have o : -e x = -d x - 1 := by simp [e, sub_eq_add_neg, add_comm]
  have o' (y) (h : y ≠ x) : e y = d y := by simp [e, h]
  have hle : box d ≤ box e := by
    intro v hv
    apply mem_box.mpr
    intro y
    by_cases h : y = x
    · subst y
      exact lattice_anti x (by omega : -e x ≤ -d x) (mem_box.mp hv x)
    rw [o' _ h]
    exact mem_box.mp hv y
  refine ⟨u, fun h => ?_, le_antisymm ?_
    (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))⟩
  · have := (mem_lattice.mp (mem_box.mp h x)).resolve_left hn
    omega
  · intro v hv
    change v ∈ box e at hv
    have hx := mem_box.mp hv x
    rw [o, ← he] at hx
    obtain ⟨c, hc⟩ := cancel_leading x hn hx
    refine Submodule.mem_sup.mpr ⟨v - c • u, mem_box.mpr ?_, c • u,
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
    intro y
    change v.val y - c • u.val y ∈ _
    by_cases h : y = x
    · subst y
      simpa only [he, sub_add_cancel] using hc
    have hy := mem_box.mp hv y
    rw [o' y h] at hy
    simpa only [hu _ h, smul_zero, sub_zero] using hy
  · change u ∈ box e
    apply mem_box.mpr
    intro y
    by_cases h : y = x
    · subst y
      rw [o]
      exact mem_lattice.mpr (.inr he.ge)
    rw [hu _ h]
    exact Submodule.zero_mem _

section Linear

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

omit [IsAlgClosed k] in
private theorem alternatives (f : V →ₗ[k] W) (A : Submodule k W) {r : W} (hr : r ∉ A) :
    let B := A ⊔ Submodule.span k {r}
    (B.comap f = A.comap f ∧ r ∉ A ⊔ LinearMap.range f) ∨
      (∃ z : V, z ∉ A.comap f ∧ B.comap f = A.comap f ⊔ Submodule.span k {z} ∧
        B ⊔ LinearMap.range f = A ⊔ LinearMap.range f) := by
  intro B
  have hle : A ≤ B := le_sup_left
  by_cases h : r ∈ A ⊔ LinearMap.range f
  · right
    obtain ⟨b, hb, _, ⟨z, rfl⟩, hz⟩ := Submodule.mem_sup.mp h
    have ez : f z = r - b := eq_sub_of_add_eq' hz
    have hz' : f z ∈ B := ez.symm ▸ B.sub_mem (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)) (hle hb)
    refine ⟨z, fun he => hr (hz ▸ A.add_mem hb (show f z ∈ A from he)), le_antisymm ?_
      (sup_le (Submodule.comap_mono hle) ((Submodule.span_singleton_le_iff_mem _ _).mpr hz')), ?_⟩
    · intro v hv
      obtain ⟨a, ha, _, hc, hv⟩ := Submodule.mem_sup.mp (show f v ∈ B from hv)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc
      refine Submodule.mem_sup.mpr ⟨v - c • z, ?_, c • z,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
      change f (v - c • z) ∈ A
      rw [map_sub, map_smul, ← hv, ← hz, smul_add, ← add_assoc, add_sub_cancel_right]
      exact A.add_mem ha (A.smul_mem c hb)
    · exact le_antisymm (sup_le (sup_le le_sup_left
        ((Submodule.span_singleton_le_iff_mem _ _).mpr h)) le_sup_right) (sup_le_sup_right hle _)
  left
  refine ⟨le_antisymm ?_ (Submodule.comap_mono hle), h⟩
  intro v hv
  obtain ⟨a, ha, _, hc, hv⟩ := Submodule.mem_sup.mp (show f v ∈ B from hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc
  by_cases he : c = 0
  · change f v ∈ A
    simpa [← hv, he] using ha
  exfalso
  apply h
  apply ((A ⊔ LinearMap.range f).smul_mem_iff he).mp
  rw [show c • r = f v - a from eq_sub_of_add_eq' hv]
  exact (A ⊔ LinearMap.range f).sub_mem (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_left ha)

omit [IsAlgClosed k] in
private theorem subspace_step (A : Submodule k V) {z : V} (hz : z ∉ A) :
    let B := A ⊔ Submodule.span k {z}
    (Module.Finite k A ↔ Module.Finite k B) ∧
      (Module.Finite k A → finrank k B = finrank k A + 1) := by
  intro B
  constructor
  · exact ⟨fun _ => Submodule.finite_sup _ _, fun _ =>
      Submodule.finiteDimensional_of_le (show A ≤ B from le_sup_left)⟩
  intro h
  have hn : z ≠ 0 := fun e => hz (e.symm ▸ A.zero_mem)
  have he := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span k {z})
  rw [(Submodule.disjoint_span_singleton_of_notMem hz).eq_bot, finrank_bot,
    add_zero, finrank_span_singleton hn] at he
  exact he

omit [IsAlgClosed k] in
private theorem quotient_step (A : Submodule k V) {z : V} (hz : z ∉ A) :
    let B := A ⊔ Submodule.span k {z}
    (Module.Finite k (V ⧸ A) ↔ Module.Finite k (V ⧸ B)) ∧
      (Module.Finite k (V ⧸ A) → finrank k (V ⧸ A) = finrank k (V ⧸ B) + 1) := by
  intro B
  let N := (Submodule.span k {z}).map A.mkQ
  let e : ((V ⧸ A) ⧸ N) ≃ₗ[k] V ⧸ B :=
    Submodule.quotientQuotientEquivQuotientSup A (Submodule.span k {z})
  have he : N = Submodule.span k {A.mkQ z} := by
    unfold N
    rw [Submodule.map_span, Set.image_singleton]
  have : Module.Finite k N := by rw [he]; infer_instance
  constructor
  · constructor
    · intro h
      exact Module.Finite.of_surjective e.toLinearMap e.surjective
    · intro h
      have := Module.Finite.of_injective e.toLinearMap e.injective
      exact Module.Finite.of_submodule_quotient N
  intro h
  have hn : A.mkQ z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero _).mp h)
  have eq := Submodule.finrank_quotient_add_finrank N
  rw [e.finrank_eq, he, finrank_span_singleton hn] at eq
  exact eq.symm

end Linear

private def IndexFormula (d : Point C →₀ ℤ) : Prop :=
  Module.Finite k (bounded d) ∧ Module.Finite k (restricted C ⧸ principal d) ∧
    (finrank k (bounded d) : ℤ) - finrank k (restricted C ⧸ principal d) =
      1 - (finrank k (restricted C ⧸ principal (0 : Point C →₀ ℤ)) : ℤ) + Finsupp.degree d

private theorem index_step (d : Point C →₀ ℤ) (x : Point C) :
    IndexFormula d ↔ IndexFormula (d + Finsupp.single x 1) := by
  obtain ⟨u, hu, he⟩ := box_step d x
  have hw : Finsupp.degree (d + Finsupp.single x 1) = Finsupp.degree d + 1 := by
    rw [map_add, Finsupp.degree_single]
  unfold IndexFormula
  rw [hw]
  rcases alternatives (diagonal C) (box d) hu with ⟨h₁, h₂⟩ | ⟨z, hz, h₁, h₂⟩
  · have hb : bounded (d + Finsupp.single x 1) = bounded d := by
      unfold bounded; rw [he]; exact h₁
    have hp : principal (d + Finsupp.single x 1) = principal d ⊔ Submodule.span k {u} := by
      unfold principal; rw [he, sup_right_comm]
    obtain ⟨hf, hr⟩ := quotient_step (principal d) h₂
    rw [hb, hp, ← hf]
    exact and_congr_right fun _ => and_congr_right fun h => by have := hr h; omega
  · have hb : bounded (d + Finsupp.single x 1) = bounded d ⊔ Submodule.span k {z} := by
      unfold bounded; rw [he]; exact h₁
    have hp : principal (d + Finsupp.single x 1) = principal d := by
      unfold principal; rw [he]; exact h₂
    obtain ⟨hf, hr⟩ := subspace_step (bounded d) hz
    rw [hb, hp, ← hf]
    exact and_congr_right fun h => and_congr_right fun _ => by have := hr h; omega

private theorem index_formula (d : Point C →₀ ℤ) : IndexFormula d := by
  induction d using Finsupp.induction₂ with
  | zero =>
    obtain ⟨i, _, h⟩ := represented_zero C
    have he : finrank k (bounded (0 : Point C →₀ ℤ)) = 1 :=
      h.zeroEquiv.finrank_eq.symm.trans (finrank_cohomology_zero_structureModule C.hom)
    exact ⟨Module.finite_of_finrank_pos (by rw [he]; decide), finite_principal_zero C,
      by rw [he, map_zero, add_zero, Nat.cast_one]⟩
  | add_single x n d _ _ ih =>
    suffices ∀ i : ℤ, IndexFormula (d + Finsupp.single x i) from this n
    intro i
    induction i using Int.induction_on with
    | zero => simpa using ih
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact (index_step _ x).mp h
    | pred n h =>
      apply (index_step _ x).mpr
      rw [add_assoc, ← Finsupp.single_add, sub_add_cancel]
      exact h

/-- For any divisor on a smooth proper integral curve over an algebraically
closed field the space of bounded functions is finite-dimensional. -/
public theorem bounded_finite (d : Point C →₀ ℤ) : Module.Finite k (bounded d) :=
  (index_formula d).1

/-- For any divisor on a smooth proper integral curve over an algebraically
closed field principal parts modulo rational functions are finite-dimensional. -/
public theorem principal_finite (d : Point C →₀ ℤ) :
    Module.Finite k (restricted C ⧸ principal d) :=
  (index_formula d).2.1

/-- On a smooth proper integral curve over an algebraically closed field,
the dimension of bounded functions minus the dimension of the principal part
quotient changes from its value at zero by the sum of the divisor coefficients. -/
public theorem principal_index (d : Point C →₀ ℤ) :
    (finrank k (bounded d) : ℤ) - finrank k (restricted C ⧸ principal d) =
      1 - (finrank k (restricted C ⧸ principal (0 : Point C →₀ ℤ)) : ℤ) + Finsupp.degree d :=
  (index_formula d).2.2

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
