/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VietorisCountableNoncompact.Profiles
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Set.Card

/-!
# Recovering σ-compactness of the group

Project cyclic subgroups onto the cosets of an open subgroup. Finite images are controlled
by both Vietoris tests. For infinite images the cyclic subgroups are discrete, and a pair
of generators in any sequence in a compact piece must lie in a common infinite cyclic group.
-/

open Set Filter Topology Pointwise
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

namespace VietorisSubgroups

attribute [local instance] vietorisTopology

variable {G : Type} [Group G]

private theorem countable_generators {S : Set G}
    (hpair : ∀ f : ℕ → G, (∀ i, f i ∈ S) → ∃ i j : ℕ, i < j ∧
      ∃ (z : G) (a b : ℤ), Function.Injective (fun n : ℤ ↦ z ^ n) ∧
        a ≠ 0 ∧ b ≠ 0 ∧ z ^ a = f i ∧ z ^ b = f j) : S.Countable := by
  classical
  have hf (m : ℤ) (hm : m ≠ 0) (y : G) : {x ∈ S | x ^ m = y}.Finite := by
    by_contra h
    let e := Set.Infinite.natEmbedding _ h
    obtain ⟨i, j, hij, z, a, b, hz, -, -, ha, hb⟩ :=
      hpair (fun i ↦ (e i).val) fun i ↦ (e i).property.1
    have he : a * m = b * m := hz (by
      dsimp
      rw [zpow_mul, zpow_mul, ha, hb, (e i).property.2, (e j).property.2])
    have hab := mul_right_cancel₀ hm he
    exact hij.ne (e.injective (Subtype.ext (ha.symm.trans (hab ▸ hb))))
  by_contra hs
  let A := fun y : G ↦ ⋃ (m : ℤ) (_ : m ≠ 0) (n : ℤ), {x ∈ S | x ^ m = y ^ n}
  have hc (y : G) : (A y).Countable := countable_iUnion fun m ↦
    countable_iUnion fun hm ↦ countable_iUnion fun n ↦ (hf m hm (y ^ n)).countable
  obtain ⟨f, hS, havoid⟩ := exists_seq_of_forall_finset_exists (· ∈ S)
      (fun y x ↦ x ∉ A y) fun t _ ↦ by
    have h := t.countable_toSet.biUnion fun y _ ↦ hc y
    obtain ⟨x, hx, hx'⟩ := not_subset.mp (fun hsub ↦ hs (h.mono hsub))
    exact ⟨x, hx, fun y hy hy' ↦ hx' (mem_iUnion₂.mpr ⟨y, hy, hy'⟩)⟩
  obtain ⟨i, j, hij, z, a, b, -, ha, -, hi, hj⟩ := hpair f hS
  apply havoid i j hij
  refine mem_iUnion₂.mpr ⟨a, ha, mem_iUnion.mpr ⟨b, hS j, ?_⟩⟩
  rw [← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm b a]

variable [TopologicalSpace G]

private theorem countable_finite_images [SigmaCompactSpace (Space G)] {Q : Type}
    [TopologicalSpace Q] [DiscreteTopology Q] {q : G → Q} (hq : Continuous q) :
    {y | ∃ H : Space G, (q '' (H.1 : Set G)).Finite ∧ y ∈ q '' (H.1 : Set G)}.Countable := by
  let F := fun H : Space G ↦ q '' (H.1 : Set G)
  let E := fun n : ℕ ↦ {H : Space G | ∀ s : Set Q, s.Finite → s ⊆ F H → s.ncard ≤ n}
  have hclosed (n) : IsClosed (E n) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro H hH
    change ¬ ∀ s : Set Q, s.Finite → s ⊆ F H → s.ncard ≤ n at hH
    push Not at hH
    obtain ⟨s, hs, hsub, hcard⟩ := hH
    have ho (y : Q) : IsOpen {K : Space G | y ∈ F K} := by
      convert isOpen_hit ((isOpen_discrete {y}).preimage hq) using 1
      ext K
      simp [F, Set.Nonempty]
    have h := hs.isOpen_biInter (f := fun y ↦ {K : Space G | y ∈ F K}) fun y _ ↦ ho y
    refine mem_of_superset (h.mem_nhds (mem_iInter₂.mpr fun _ hy ↦ hsub hy)) ?_
    exact fun K hK he ↦ hcard.not_ge (he s hs fun y hy ↦ mem_iInter₂.mp hK y hy)
  have hc (n) : (⋃ H ∈ E n, F H).Countable := by
    have hL := (isSigmaCompact_univ.of_isClosed_subset (hclosed n) (subset_univ _)).isLindelof
    let W := fun H : E n ↦ {K : Space G | (K.1 : Set G) ⊆ q ⁻¹' F H.val}
    obtain ⟨t, ht, hcov⟩ := hL.elim_countable_subcover W
      (fun H ↦ isOpen_upper ((isOpen_discrete _).preimage hq))
      (fun H hH ↦ mem_iUnion.mpr ⟨⟨H, hH⟩, fun x hx ↦ mem_image_of_mem q hx⟩)
    have hfin (H : E n) : (F H.val).Finite := by
      by_contra h
      obtain ⟨s, hsub, hs, he⟩ := Set.Infinite.exists_subset_ncard_eq h (n + 1)
      have hle := H.property s hs hsub
      rw [he] at hle
      exact (Nat.lt_succ_self n).not_ge hle
    apply (ht.biUnion fun H _ ↦ (hfin H).countable).mono
    intro y hy
    obtain ⟨H, hH, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨J, hJ, hj⟩ := mem_iUnion₂.mp (hcov hH)
    exact mem_iUnion₂.mpr ⟨J, hJ, hj hx⟩
  apply (countable_iUnion hc).mono
  rintro y ⟨H, hH, hy⟩
  exact mem_iUnion.mpr ⟨(F H).ncard, mem_iUnion₂.mpr
    ⟨H, fun _ _ hsub ↦ ncard_le_ncard hsub hH, hy⟩⟩

variable [IsTopologicalGroup G]

private theorem finite_cyclic_image {U : Subgroup G} (ho : IsOpen (U : Set G))
    {x : G} {m : ℤ} (hm : m ≠ 0) (hx : x ^ m ∈ U) :
    ((QuotientGroup.mk : G → G ⧸ U) ''
      ((Subgroup.zpowers x).topologicalClosure : Set G)).Finite := by
  let q : G → G ⧸ U := QuotientGroup.mk
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology_iff.mpr ho
  let s := (fun k : ℤ ↦ q (x ^ k)) '' Ico 0 |m|
  apply ((finite_Ico 0 |m|).image (fun k : ℤ ↦ q (x ^ k))).subset
  rw [image_subset_iff, Subgroup.topologicalClosure_coe]
  apply closure_minimal _ ((isClosed_discrete s).preimage QuotientGroup.continuous_mk)
  intro a ha
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  refine ⟨k % m, ⟨Int.emod_nonneg k hm, Int.emod_lt_abs k hm⟩, ?_⟩
  have he : x ^ k = x ^ (k % m) * (x ^ m) ^ (k / m) := by
    rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
  change q (x ^ (k % m)) = q (x ^ k)
  rw [he]
  exact (QuotientGroup.mk_mul_of_mem _ (U.zpow_mem hx (k / m))).symm

private def Escapes (U : Subgroup G) (x : G) : Prop := ∀ m : ℤ, x ^ m ∈ U → m = 0

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem Escapes.injective {U : Subgroup G} {x : G} (hx : Escapes U x) :
    Function.Injective fun k : ℤ ↦ x ^ k := by
  intro a b h
  change x ^ a = x ^ b at h
  apply sub_eq_zero.mp
  exact hx _ (by rw [zpow_sub, h, mul_inv_cancel]; exact U.one_mem)

variable [T2Space G]

private theorem cyclic {U : Subgroup G} (ho : IsOpen (U : Set G))
    {x : G} (hx : Escapes U x) :
    IsClosed (Subgroup.zpowers x : Set G) ∧ ¬ IsCompact (Subgroup.zpowers x : Set G) := by
  have : DiscreteTopology (Subgroup.zpowers x) := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    convert ho.preimage (continuous_subtype_val (p := fun y ↦ y ∈ Subgroup.zpowers x)) using 1
    ext y
    constructor
    · rintro (rfl : y = 1)
      exact U.one_mem
    · intro hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.property
      exact Subtype.ext (by rw [← hk, hx k (hk.symm ▸ (show y.val ∈ U from hy)), zpow_zero]; rfl)
  refine ⟨Subgroup.isClosed_of_discreteTopology, fun hc ↦ ?_⟩
  have hfin := hc.finite (isDiscrete_iff_discreteTopology.mpr this)
  rw [Subgroup.coe_zpowers] at hfin
  exact (infinite_range_of_injective hx.injective) hfin

variable [LocallyCompactSpace G]

private theorem countable_escaping {U : Subgroup G} (ho : IsOpen (U : Set G))
    {E : Set (Space G)} (hc : IsCompact E) (hn : ∀ K ∈ E, ¬ IsCompact (K.1 : Set G)) :
    {x | ∃ hx : Escapes U x, (⟨Subgroup.zpowers x, (cyclic ho hx).1⟩ : Space G) ∈ E}.Countable := by
  apply countable_generators
  intro f hf
  choose h he using hf
  let C := fun i ↦ (⟨Subgroup.zpowers (f i), (cyclic ho (h i)).1⟩ : Space G)
  obtain ⟨J, -, hj⟩ := exists_cluster_above hc hn C he
  have hJU (x : G) (hx : x ∈ J.1) (hu : x ∈ U) : x = 1 := by
    by_contra hx1
    have hm : J ∈ {K : Space G | ((K.1 : Set G) ∩ ((U : Set G) \ {1})).Nonempty} :=
      ⟨x, hx, hu, hx1⟩
    obtain ⟨i, ⟨y, hy, hyU, hy1⟩, -⟩ := (hj _
      ((isOpen_hit (ho.sdiff isClosed_singleton)).mem_nhds hm)).exists
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (show y ∈ Subgroup.zpowers (f i) from hy)
    exact hy1 (show y = 1 by rw [← hm, h i m (hm.symm ▸ hyU), zpow_zero])
  have hit (x : G) (hx : x ∈ J.1) : ∀ᶠ K : Space G in 𝓝 J, K.1 ≤ J.1 → x ∈ K.1 := by
    have hopen : IsOpen {y : G | x⁻¹ * y ∈ U} := ho.preimage (by fun_prop)
    have hx' : ((J.1 : Set G) ∩ {y : G | x⁻¹ * y ∈ U}).Nonempty :=
      ⟨x, hx, by simp⟩
    filter_upwards [(isOpen_hit hopen).mem_nhds hx'] with K hK hKJ
    obtain ⟨y, hy, hyU⟩ := hK
    have hxy := inv_mul_eq_one.mp (hJU _ (J.1.mul_mem (J.1.inv_mem hx) (hKJ hy)) hyU)
    exact hxy.symm ▸ hy
  obtain ⟨i, -, hi⟩ := (hj _ univ_mem).exists
  obtain ⟨j, hij, -, hj'⟩ := frequently_atTop'.mp (hj _ univ_mem) i
  obtain ⟨k, ⟨hki, hkj⟩, hk⟩ := (hj _ (inter_mem
    (hit _ (hi (Subgroup.mem_zpowers (f i)))) (hit _ (hj' (Subgroup.mem_zpowers (f j)))))).exists
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (show f i ∈ Subgroup.zpowers (f k) from hki hk)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (show f j ∈ Subgroup.zpowers (f k) from hkj hk)
  have nz (l : ℕ) (m : ℤ) (hm : f k ^ m = f l) : m ≠ 0 := by
    rintro rfl
    exact one_ne_zero (h l 1 (by rw [← hm, zpow_zero, one_zpow]; exact U.one_mem))
  exact ⟨i, j, hij, f k, a, b, (h k).injective, nz i a ha, nz j b hb, ha, hb⟩

/-- Every open subgroup has at most countably many left cosets when the Vietoris space
of closed subgroups of a locally compact Hausdorff group is σ-compact. -/
public theorem countable_cosets [SigmaCompactSpace (Space G)] {U : Subgroup G}
    (ho : IsOpen (U : Set G)) : Countable (G ⧸ U) := by
  let q : G → G ⧸ U := QuotientGroup.mk
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology_iff.mpr ho
  obtain ⟨E, hc, he⟩ := isSigmaCompact_univ.of_isClosed_subset (isClosed_noncompact G)
    (subset_univ _)
  have hn (i) : ∀ K ∈ E i, ¬ IsCompact (K.1 : Set G) := by
    intro K hK
    have : K ∈ ⋃ j, E j := mem_iUnion.mpr ⟨i, hK⟩
    rwa [he] at this
  rw [← countable_univ_iff]
  apply ((countable_finite_images (q := q) QuotientGroup.continuous_mk).union
    ((countable_iUnion fun i ↦ countable_escaping ho (hc i) (hn i)).image q)).mono
  intro y _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  by_cases hx : Escapes U x
  · right
    have hmem : (⟨_, (cyclic ho hx).1⟩ : Space G) ∈ ⋃ j, E j := by
      rw [he]; exact (cyclic ho hx).2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact ⟨x, mem_iUnion.mpr ⟨i, hx, hi⟩, rfl⟩
  · unfold Escapes at hx
    push Not at hx
    obtain ⟨m, hm, hm0⟩ := hx
    exact Or.inl ⟨⟨_, (Subgroup.zpowers x).isClosed_topologicalClosure⟩,
      finite_cyclic_image ho hm0 hm, x,
      (Subgroup.zpowers x).le_topologicalClosure (Subgroup.mem_zpowers x), rfl⟩

/-- A locally compact Hausdorff group is σ-compact if its Vietoris space of closed
subgroups is σ-compact. -/
public theorem sigmaCompactSpace (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SigmaCompactSpace (Space G)] : SigmaCompactSpace G := by
  obtain ⟨C, hc, hc1⟩ := exists_compact_mem_nhds (1 : G)
  let V := C ∪ C⁻¹
  have hv : IsCompact V := hc.union hc.inv
  have hsym : V⁻¹ = V := by
    ext x
    simp only [V, Set.mem_inv, mem_union, inv_inv, or_comm]
  let U : Subgroup G :=
    { carrier := ⋃ n : ℕ, V ^ n
      one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, hm⟩ := mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨m + n, by rw [pow_add]; exact mul_mem_mul hm hn⟩
      inv_mem' := by
        intro a ha
        obtain ⟨n, hn⟩ := mem_iUnion.mp ha
        exact mem_iUnion.mpr ⟨n, by simpa [← inv_pow, hsym] using inv_mem_inv.mpr hn⟩ }
  have ho := U.isOpen_of_mem_nhds (g := 1) (mem_of_superset hc1 fun a ha ↦
    mem_iUnion.mpr ⟨1, by rw [pow_one]; exact Or.inl ha⟩)
  have : Countable (G ⧸ U) := countable_cosets ho
  have hu : IsSigmaCompact (U : Set G) := by
    refine isSigmaCompact_iUnion_of_isCompact (fun n : ℕ ↦ V ^ n) ?_
    intro n
    induction n with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ _ ih => rw [pow_succ]; exact ih.mul hv
  choose r hr using (QuotientGroup.mk_surjective (s := U))
  have hcov : (⋃ y : G ⧸ U, (fun u ↦ r y * u) '' (U : Set G)) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    exact mem_iUnion.mpr ⟨QuotientGroup.mk x, _, QuotientGroup.eq.mp (hr (QuotientGroup.mk x)),
      mul_inv_cancel_left _ _⟩
  rw [← isSigmaCompact_univ_iff, ← hcov]
  exact isSigmaCompact_iUnion _ fun _ ↦ hu.image (by fun_prop)

end VietorisSubgroups
