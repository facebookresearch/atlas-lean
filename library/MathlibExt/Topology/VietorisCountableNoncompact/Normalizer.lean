/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof

/-!
# Small normal subgroups and open tests

In a σ-compact locally compact group one can shrink countably many identity neighborhoods
to a compact normal subgroup. Countably many translates then test containment modulo this
subgroup, even if the ambient group has no countable neighborhood basis.
-/

open Set Filter Topology Pointwise

namespace VietorisSubgroups

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem uniform_conjugation {C : Set G} (hc : IsCompact C) {U : Set G}
    (hu : U ∈ 𝓝 (1 : G)) : ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ C, ∀ x ∈ V, g * x * g⁻¹ ∈ U := by
  let f := fun p : G × G ↦ p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := by fun_prop
  have h : C ×ˢ ({1} : Set G) ⊆ f ⁻¹' interior U := by
    rintro ⟨g, x⟩ ⟨-, hx⟩
    change x = 1 at hx
    simpa [f, hx] using mem_interior_iff_mem_nhds.mpr hu
  obtain ⟨W, V, -, ho, hw, hv, hsub⟩ := generalized_tube_lemma hc isCompact_singleton
    (isOpen_interior.preimage hf) h
  exact ⟨V, ho.mem_nhds (hv rfl), fun g hg x hx ↦
    interior_subset (hsub (show (g, x) ∈ W ×ˢ V from ⟨hw hg, hx⟩))⟩

variable [LocallyCompactSpace G] [SigmaCompactSpace G]

/-- Any sequence of identity neighborhoods in a σ-compact locally compact group
contains a common normal subgroup given by a decreasing intersection of compact identity
neighborhoods. -/
public theorem exists_normal_subgroup (U : ℕ → Set G) (hu : ∀ n, U n ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, N.Normal ∧ (∀ n, (N : Set G) ⊆ U n) ∧
      ∃ V : ℕ → Set G, Antitone V ∧ (∀ n, IsCompact (V n) ∧ V n ∈ 𝓝 (1 : G)) ∧
        (N : Set G) = ⋂ n, V n := by
  let C := CompactExhaustion.choice G
  obtain ⟨D, hd, hd1⟩ := exists_compact_mem_nhds (1 : G)
  let S := {V : Set G // IsCompact V ∧ V ∈ 𝓝 (1 : G)}
  have step (n : ℕ) (s : S) : ∃ t : S, t.val ⊆ s.val ∧ t.val ⊆ U n ∧ t.val⁻¹ = t.val ∧
      t.val * t.val ⊆ s.val ∧ ∀ g ∈ C n, ∀ x ∈ t.val, g * x * g⁻¹ ∈ s.val := by
    obtain ⟨W, hw, hwc⟩ := uniform_conjugation (C.isCompact n) s.property.2
    obtain ⟨V, hv, hc, hi, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset
      (inter_mem s.property.2 (inter_mem (hu n) hw))
    have hsub (x : G) (hx : x ∈ V) : x ∈ s.val ∩ (U n ∩ W) :=
      hm ⟨x, hx, 1, mem_of_mem_nhds hv, mul_one _⟩
    have hvs : V ⊆ s.val := fun _ hx ↦ (hsub _ hx).1
    exact ⟨⟨V, s.property.1.of_isClosed_subset hc hvs, hv⟩, hvs, fun _ hx ↦ (hsub _ hx).2.1,
      hi, fun _ hx ↦ (hm hx).1, fun g hg x hx ↦ hwc g hg x (hsub x hx).2.2⟩
  choose shrink hnext using step
  let v : ℕ → S := Nat.rec ⟨D, hd, hd1⟩ shrink
  let V := fun n ↦ (v n).val
  have hs (n : ℕ) : V (n + 1) ⊆ V n ∧ V (n + 1) ⊆ U n ∧ (V (n + 1))⁻¹ = V (n + 1) ∧
      V (n + 1) * V (n + 1) ⊆ V n ∧
      ∀ g ∈ C n, ∀ x ∈ V (n + 1), g * x * g⁻¹ ∈ V n := hnext n (v n)
  have ha : Antitone V := antitone_nat_of_succ_le fun n ↦ (hs n).1
  let N : Subgroup G :=
    { carrier := ⋂ n, V n
      one_mem' := mem_iInter.mpr fun n ↦ mem_of_mem_nhds (v n).property.2
      mul_mem' := fun a b ↦ mem_iInter.mpr fun n ↦ (hs n).2.2.2.1
        (mul_mem_mul (mem_iInter.mp a (n + 1)) (mem_iInter.mp b (n + 1)))
      inv_mem' := fun a ↦ mem_iInter.mpr fun n ↦ (hs n).1 (by
        rw [← (hs n).2.2.1]
        exact inv_mem_inv.mpr (mem_iInter.mp a (n + 1))) }
  refine ⟨N, ⟨?_⟩, fun n _ hx ↦ (hs n).2.1 (mem_iInter.mp hx (n + 1)), V, ha,
    fun n ↦ (v n).property, rfl⟩
  intro x hx g
  obtain ⟨m, hm⟩ := C.exists_mem g
  refine mem_iInter.mpr fun n ↦ ha (le_max_right m n) ?_
  exact (hs (max m n)).2.2.2.2 g (C.subset (le_max_left m n) hm) x
    (mem_iInter.mp hx (max m n + 1))

omit [LocallyCompactSpace G] in
/-- Countably many open sets distinguish points outside `K N` from a closed subgroup `K`,
where `N` is a decreasing intersection of compact identity neighborhoods. -/
public theorem exists_saturation_tests [T2Space G] (V : ℕ → Set G) (ha : Antitone V)
    (hv : ∀ n, IsCompact (V n) ∧ V n ∈ 𝓝 (1 : G)) :
    ∃ T : Set (Set G), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧
      ∀ (K : Set G), IsClosed K → ∀ x ∉ K * (⋂ n, V n), ∃ U ∈ T, K ⊆ Uᶜ ∧ x ∈ U := by
  have cover (n : ℕ) : ∃ T : Set (Set G), T.Countable ∧ (∀ U ∈ T, IsOpen U) ∧
      ∀ x : G, ∃ U ∈ T, x ∈ U ∧ ∀ y ∈ U, y⁻¹ * x ∈ V n := by
    obtain ⟨W, hw, -, hi, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hv n).2
    let B := fun g : G ↦ g • interior W
    have ho (g) : IsOpen (B g) := isOpen_interior.smul g
    have hb : (univ : Set G) ⊆ ⋃ g, B g := fun x _ ↦ mem_iUnion.mpr
      ⟨x, mem_smul_set.mpr ⟨1, mem_interior_iff_mem_nhds.mpr hw, mul_one x⟩⟩
    obtain ⟨s, hs, hcov⟩ := isSigmaCompact_univ.isLindelof.elim_countable_subcover B ho hb
    refine ⟨B '' s, hs.image B, ?_, ?_⟩
    · rintro _ ⟨g, -, rfl⟩
      exact ho g
    intro x
    obtain ⟨g, hg, hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    refine ⟨B g, mem_image_of_mem B hg, hx, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_smul_set.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_smul_set.mp hy
    have hbi : b⁻¹ ∈ W := hi ▸ inv_mem_inv.mpr (interior_subset hb)
    simpa [smul_eq_mul] using hm (mul_mem_mul hbi (interior_subset ha))
  choose T ht ho hc using cover
  refine ⟨⋃ n, T n, countable_iUnion ht, ?_, ?_⟩
  · intro U hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    exact ho n U hn
  intro K hk x hx
  by_contra! h
  let A := {v : G | x * v⁻¹ ∈ K}
  have hA : IsClosed A := hk.preimage (by fun_prop)
  have hn (n : ℕ) : (V n ∩ A).Nonempty := by
    obtain ⟨U, hu, hxU, hsmall⟩ := hc n x
    have hnot : ¬ K ⊆ Uᶜ := fun hsub ↦ h U (mem_iUnion.mpr ⟨n, hu⟩) hsub hxU
    obtain ⟨y, hy, hy'⟩ := not_subset.mp hnot
    exact ⟨y⁻¹ * x, hsmall y (not_not.mp hy'), by simpa [A] using hy⟩
  obtain ⟨v, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ V n ∩ A) (fun i _ hy ↦ ⟨ha (Nat.le_succ i) hy.1, hy.2⟩) hn
    ((hv 0).1.inter_right hA) (fun n ↦ (hv n).1.isClosed.inter hA)
  exact hx ⟨x * v⁻¹, (mem_iInter.mp h 0).2, v,
    mem_iInter.mpr fun n ↦ (mem_iInter.mp h n).1, inv_mul_cancel_right _ _⟩

end VietorisSubgroups
