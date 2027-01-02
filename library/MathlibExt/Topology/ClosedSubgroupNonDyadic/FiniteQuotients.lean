/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ClosedSubgroupNonDyadic.LargeFamily
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Regular

/-! # Interpolation over a finite quotient of a profinite group -/

open Cardinal Set TopologicalSpace

namespace ClosedSubgroupNonDyadic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

private local instance permTopology (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

private local instance permDiscrete (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

private lemma perm_separates (x : G) (hx : x ≠ 1) :
    ∃ n, ∃ f : G →ₜ* Equiv.Perm (Fin n), f x ≠ 1 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x)) (show 1 ∈ ({x} : Set G)ᶜ from hx.symm)
  let Q := G ⧸ N.toSubgroup
  have : Finite Q := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
  let _ := Fintype.ofFinite Q
  let e := (Fintype.equivFin Q).permCongrHom
  let ρ := e.toMonoidHom.comp (MulAction.toPermHom Q Q)
  have hi : Function.Injective ρ := e.injective.comp MulAction.toPerm_injective
  let f : G →ₜ* Equiv.Perm (Fin (Fintype.card Q)) :=
    { ρ.comp (QuotientGroup.mk' N.toSubgroup) with
      continuous_toFun := (continuous_of_discreteTopology (f := ρ)).comp
        QuotientGroup.continuous_mk }
  refine ⟨_, f, (map_ne_one_iff ρ hi).mpr ?_⟩
  exact fun h => hN ((QuotientGroup.eq_one_iff x).mp h) rfl

/-- **Finite interpolation for profinite groups.** If a totally disconnected compact Hausdorff
group has weight greater than an infinite cardinal `c`, some finite discrete group admits
continuous homomorphisms from it indexed by any well-ordered set of size at most `c` whose
joint image contains the full power of a nontrivial subgroup. -/
public theorem finite_interpolation {I : Type} [LinearOrder I] [WellFoundedLT I] {c : Cardinal.{0}}
    (hc : ℵ₀ ≤ c) (hi : #I ≤ c) (hw : ∀ B : Set (Set G), IsTopologicalBasis B → c < #B) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F), Finite F ∧ DiscreteTopology F ∧
      ∃ D : Subgroup F, Nontrivial D ∧
        ∃ π : I → G →ₜ* F, ∀ d : I → D, ∃ x, ∀ i, π i x = (d i).val := by
  classical
  have hcnt (n : ℕ) : {D : Subgroup (Equiv.Perm (Fin n)) |
      IsClosed (D : Set (Equiv.Perm (Fin n))) ∧ D ≠ ⊤}.Countable := by
    have : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective SetLike.coe SetLike.coe_injective
    exact (Set.toFinite _).countable
  obtain ⟨n, h⟩ := exists_interpolating_family (fun n => Equiv.Perm (Fin n)) hc hi hw
    perm_separates hcnt (fun _ _ _ _ => Set.toFinite _)
  exact ⟨Equiv.Perm (Fin n), inferInstance, permTopology n, inferInstance, permDiscrete n, h⟩

end ClosedSubgroupNonDyadic
