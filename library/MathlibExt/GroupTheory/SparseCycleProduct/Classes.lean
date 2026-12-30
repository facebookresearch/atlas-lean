/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Assembly
public import MathlibExt.GroupTheory.SparseCycleProduct.Greedy
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Group

/-!
# Aligning alternating conjugacy classes

Relabel the reference permutations on the desired alphabet. Symmetric
conjugators to the three specified permutations determine three signs.
Choose a product-one variant with exactly those signs, so the conjugators
from the specified permutations to the variant are even.
-/

public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

local notation "sg" => Equiv.Perm.sign
local notation "κ" => MetaMathlibExt.cycleQuotientCount

-- Apply cycleType_extendDomain to the subtype containing every letter.
private theorem relabel (e : α ≃ β) (A : Equiv.Perm α) :
    (e.permCongr A).cycleType = A.cycleType := by
  let i : α ≃ {b : β // True} :=
    e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) (fun _ => trivial)).symm
  have he : e.permCongr A = A.extendDomain i := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact (A.extendDomain_apply_image i a).symm
  rw [he, Equiv.Perm.cycleType_extendDomain]

private theorem match_type (e : α ≃ β) (A : Equiv.Perm α) (a : Equiv.Perm β)
    {p : α} {X : Profile} (h : Marked A p X)
    (ht : X.1 ::ₘ X.2 = a.partition.parts) :
    ∃ r : Equiv.Perm β, r * e.permCongrHom A * r⁻¹ = a := by
  apply isConj_iff.mp
  apply Equiv.Perm.isConj_iff_cycleType_eq.mpr
  change (e.permCongr A).cycleType = _
  rw [relabel, h.type, ht, Equiv.Perm.filter_parts_partition_eq_cycleType]

private theorem adjust (e : α ≃ β) {A u : Equiv.Perm α} {a r : Equiv.Perm β}
    (h : r * e.permCongrHom A * r⁻¹ = a) (hs : sg u = sg r) :
    ∃ v : Equiv.Perm β, sg v = 1 ∧ v * a * v⁻¹ = e.permCongrHom (u * A * u⁻¹) := by
  refine ⟨e.permCongrHom u * r⁻¹, ?_, ?_⟩
  · change sg (e.permCongr u * r⁻¹) = 1
    rw [map_mul, Equiv.Perm.sign_permCongr, hs, map_inv, mul_inv_cancel]
  · rw [← h, map_mul, map_mul, map_inv]
    group

private theorem align (a b c : Equiv.Perm β)
    (h : Built (Fintype.card β) a.partition.parts b.partition.parts c.partition.parts) :
    ∃ u v : Equiv.Perm β, sg u = 1 ∧ sg v = 1 ∧
      (u * a * u⁻¹) * (v * b * v⁻¹) * c = 1 := by
  obtain ⟨X, Y, Z, ⟨γ, _, _, p, A, B, C, hn, hA, hB, hC, hv⟩, hx, hy, hz⟩ := h
  let e := Fintype.equivOfCardEq hn
  obtain ⟨r, hr⟩ := match_type e A a hA hx
  obtain ⟨s, hs⟩ := match_type e B b hB hy
  obtain ⟨t, ht⟩ := match_type e C c hC hz
  obtain ⟨u, v, w, _, _, _, hu, hv, hw, he⟩ := hv (sg r) (sg s) (sg t)
  obtain ⟨l, hl, el⟩ := adjust e hr hu
  obtain ⟨k, hk, ek⟩ := adjust e hs hv
  obtain ⟨j, hj, ej⟩ := adjust e ht hw
  have hp : (l * a * l⁻¹) * (k * b * k⁻¹) * (j * c * j⁻¹) = 1 := by
    rw [el, ek, ej, ← map_mul, ← map_mul, he, map_one]
  refine ⟨j⁻¹ * l, j⁻¹ * k, by simp [hj, hl], by simp [hj, hk], ?_⟩
  calc
    _ = j⁻¹ * ((l * a * l⁻¹) * (k * b * k⁻¹) * (j * c * j⁻¹)) * j := by group
    _ = 1 := by rw [hp]; group

private theorem positive (a : alternatingGroup α) : PositiveSign a.val.partition.parts := by
  have he := Equiv.Perm.mem_alternatingGroup.mp a.property
  simpa only [PositiveSign, Equiv.Perm.filter_parts_partition_eq_cycleType,
    ← Equiv.Perm.sign_of_cycleType] using he

/-- The partition of a finite permutation has one part per cycle including fixed
points, by `MetaMathlibExt.cycleQuotientCount_eq` and `Equiv.Perm.parts_partition`. -/
theorem parts_card (a : Equiv.Perm α) : a.partition.parts.card = κ a := by
  rw [Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    MetaMathlibExt.cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType]

/-- On at least 256 letters, if each of three alternating permutations has
at most one cycle per 128 letters, fixed points included, one can conjugate the
first two within the alternating group to make the ordered product equal one. -/
theorem triple (a b c : alternatingGroup α) (hn : 256 ≤ Fintype.card α)
    (ha : 128 * κ a.val ≤ Fintype.card α) (hb : 128 * κ b.val ≤ Fintype.card α)
    (hc : 128 * κ c.val ≤ Fintype.card α) :
    ∃ x y : alternatingGroup α, IsConj a x ∧ IsConj b y ∧ x * y * c = 1 := by
  obtain ⟨u, v, hu, hv, he⟩ := align a.val b.val c.val (assemble _ _ _ hn
    a.val.partition.parts_sum b.val.partition.parts_sum c.val.partition.parts_sum
    (fun _ => a.val.partition.parts_pos) (fun _ => b.val.partition.parts_pos)
    (fun _ => c.val.partition.parts_pos) (positive a) (positive b) (positive c)
    (by rwa [parts_card]) (by rwa [parts_card]) (by rwa [parts_card]))
  let l : alternatingGroup α := ⟨u, Equiv.Perm.mem_alternatingGroup.mpr hu⟩
  let r : alternatingGroup α := ⟨v, Equiv.Perm.mem_alternatingGroup.mpr hv⟩
  exact ⟨_, _, isConj_iff.mpr ⟨l, rfl⟩, isConj_iff.mpr ⟨r, rfl⟩, Subtype.ext he⟩

/-- On at least 1024 letters, the alternating conjugates of three alternating
permutations each having fewer than one cycle per 256 letters (including
fixed points) can be chosen to have any prescribed alternating product. -/
theorem cover (a b c π : alternatingGroup α) (hn : 1024 ≤ Fintype.card α)
    (ha : 256 * κ a.val < Fintype.card α) (hb : 256 * κ b.val < Fintype.card α)
    (hc : 256 * κ c.val < Fintype.card α) :
    ∃ x y z : alternatingGroup α, IsConj a x ∧ IsConj b y ∧ IsConj c z ∧ x * y * z = π := by
  let _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu, he⟩ := minimize_even c.val π.val⁻¹
  let w : alternatingGroup α := ⟨u, Equiv.Perm.mem_alternatingGroup.mpr hu⟩
  let z := w * c * w⁻¹
  have hd : 128 * κ (z * π⁻¹).val ≤ Fintype.card α := by
    change 128 * κ (u * c.val * u⁻¹ * π.val⁻¹) ≤ _
    omega
  obtain ⟨x, y, hx, hy, hp⟩ := triple a b (z * π⁻¹) (by omega) (by omega) (by omega) hd
  exact ⟨x, y, z, hx, hy, isConj_iff.mpr ⟨w, rfl⟩, mul_inv_eq_one.mp (by rwa [mul_assoc _ z])⟩

end MathlibExt.GroupTheory.SparseCycleProduct
