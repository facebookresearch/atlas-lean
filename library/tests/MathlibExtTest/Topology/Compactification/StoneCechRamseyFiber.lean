/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.StoneCechRamseyFiber
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

open Set Filter Function Topology StoneCechProduct MetaMathlibExt

namespace StoneCechProductTest

-- Test the actual extension of the unit maps, not just an abstract homeomorphic model.
example : ¬ IsHomeomorph (stoneCechExtend ((continuous_stoneCechUnit.comp
    (continuous_fst (X := ℕ) (Y := ℕ))).prodMk (continuous_stoneCechUnit.comp continuous_snd))) :=
  fun h ↦ not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
    (by simpa using (canonical (D := ℕ) (E := ℕ)).2.mp h)

example : IsHomeomorph (marginals (D := Empty) (E := ℕ)) :=
  product_criterion.2.2.mpr (.inl inferInstance)

example (d : ℕ) : discreteModel ℕ (stoneCechUnit d) = pure d := by simp [discreteModel]

-- The freeness hypothesis cannot be dropped: both principal marginals force their pair.
example (d e : ℕ) : marginals ⁻¹' {(pure d, pure e)} = {pure (d,e)} := by
  simpa using principal_fibers.1 d (pure e : Ultrafilter ℕ)

-- A diagonal relation is compatible precisely when the two marginals agree.
example {D : Type*} (p q : Ultrafilter D) :
    (∃ w, marginals w = (p,q) ∧ diagonal D ∈ w) ↔ p = q := by
  rw [rectangle_iff]; constructor
  · intro h; apply Ultrafilter.eq_of_le; intro A hA; by_contra ha
    obtain ⟨x,hx,y,hy,(he : x = y)⟩ := h Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr ha) A hA
    exact hx (he.symm ▸ hy)
  · rintro rfl A hA B hB; obtain ⟨i,ha,hb⟩ := p.nonempty_of_mem (inter_mem hA hB)
    exact ⟨i,ha,i,hb,rfl⟩

-- Transport the iterated free ultrafilter to ℕ. Each vertical row is small, but no member
-- meets each row in at most one point. Thus the five-point alternative is not vacuous.
example : ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ cofinite ∧ ¬ IsRamseyUltrafilter p ∧
    5 ≤ (marginals ⁻¹' {(p,p)}).encard := by
  let u := hyperfilter ℕ
  let c := Nat.pairEquiv
  let p := u.bind fun x ↦ u.map fun y ↦ c (x,y)
  have mem (H : Set ℕ) : H ∈ p ↔ {x : ℕ | {y : ℕ | c (x,y) ∈ H} ∈ u} ∈ u := Iff.rfl
  let row (k : ℕ) := {i : ℕ | (c.symm i).1 = k}
  have small (k : ℕ) : row k ∉ p := by
    intro h
    have H := (mem _).mp h
    have sub : {x : ℕ | {y : ℕ | c (x,y) ∈ row k} ∈ u} ⊆ {k} := by
      intro x hx; obtain ⟨y,hy⟩ := u.nonempty_of_mem hx
      simpa [row] using hy
    exact notMem_hyperfilter_of_finite (finite_singleton k) (mem_of_superset H sub)
  have fr : (p : Filter ℕ) ≤ cofinite := by
    rcases p.le_cofinite_or_eq_pure with h | ⟨k,h⟩
    · exact h
    · exact (small (c.symm k).1 (h ▸ (show k ∈ row (c.symm k).1 from rfl))).elim
  have nr : ¬ IsRamseyUltrafilter p := by
    intro hp
    obtain ⟨H,hH,hs⟩ := hp row (fun _ _ ne ↦
      disjoint_left.mpr (fun _ hx hy ↦ ne (hx.symm.trans hy)))
      (by ext; simp [row]) small
    obtain ⟨x,hx⟩ := u.nonempty_of_mem ((mem H).mp hH)
    apply notMem_hyperfilter_of_finite _ hx
    apply Set.Subsingleton.finite; intro y hy z hz
    have h := hs x (show c (x,y) ∈ H ∩ row x from ⟨hy, by simp [row]⟩)
      (show c (x,z) ∈ H ∩ row x from ⟨hz, by simp [row]⟩)
    exact congrArg Prod.snd (c.injective h)
  exact ⟨p,fr,nr,five_of_not_ramsey p fr nr⟩

end StoneCechProductTest
