/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card

/-!
# Simultaneous interpolation by continuous homomorphisms

Suppose a countable list of second-countable groups detects points of a compact group of
large weight. If each target has only countably many proper closed subgroups, all finite,
then one target admits a large family of homomorphisms realizing arbitrary tuples in a
fixed nontrivial subgroup. The key is to minimize the image of a common kernel, rather
than the size of a quotient of the original group.
-/

open Cardinal Set TopologicalSpace

namespace ClosedSubgroupNonDyadic

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {F : Type} [Group F] [TopologicalSpace F] [T2Space F] {c : Cardinal.{0}}

private lemma sigma_bound {ι : Type} {Y : ι → Type} (hc : ℵ₀ ≤ c) (hi : #ι ≤ c)
    (hY : ∀ i, #(Y i) ≤ c) : #(Σ i, Y i) ≤ c := by
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hc hi (ciSup_le' hY))

private lemma small_basis {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    {Y : ι → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, SecondCountableTopology (Y i)] (hc : ℵ₀ ≤ c) (hi : #ι ≤ c)
    (f : X → ∀ i, Y i) (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ c := by
  classical
  let L := Σ i, countableBasis (Y i)
  let W (s : Finset L) := ⋂ q ∈ s, (fun x : ∀ i, Y i => x q.1) ⁻¹' q.2.val
  have hb : IsTopologicalBasis (range W) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨s, rfl⟩
      exact isOpen_biInter_finset fun q _ =>
        ((isBasis_countableBasis _).isOpen q.2.property).preimage (continuous_apply _)
    · intro x U hx hU
      have hbasis := isTopologicalBasis_pi fun i => isBasis_countableBasis (Y i)
      obtain ⟨_, ⟨V, t, hV, rfl⟩, hxV, hsub⟩ := hbasis.mem_nhds_iff.mp (hU.mem_nhds hx)
      let p (i : t) : L := ⟨i.val, V i, hV i i.property⟩
      refine ⟨_, mem_range_self (f := W) (t.attach.image p), mem_iInter₂.mpr ?_, ?_⟩
      · intro q hq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
        exact hxV i i.property
      · intro y hy
        apply hsub
        intro i hi
        exact mem_iInter₂.mp hy (p ⟨i, hi⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
  have hL : #L ≤ c := sigma_bound hc hi fun i =>
    (mk_le_aleph0_iff.mpr (countable_coe_iff.mpr (countable_countableBasis (Y i)))).trans hc
  refine ⟨_, (hf.isClosedEmbedding hinj).isInducing.isTopologicalBasis hb, ?_⟩
  exact mk_image_le.trans (mk_range_le.trans ((mk_le_of_surjective List.toFinset_surjective).trans
    ((mk_list_le_max L).trans (max_le hc hL))))

private def joint (s : Set (G →ₜ* F)) : Subgroup G :=
  ⨅ f : s, f.val.toMonoidHom.ker

omit [CompactSpace G] [T2Space F] in
private lemma mem_joint {s : Set (G →ₜ* F)} {x : G} :
    x ∈ joint s ↔ ∀ f ∈ s, f x = 1 := by
  simp only [joint, Subgroup.mem_iInf, MonoidHom.mem_ker, Subtype.forall]
  rfl

omit [CompactSpace G] [T2Space F] in
private lemma joint_anti {s t : Set (G →ₜ* F)} (h : s ⊆ t) : joint t ≤ joint s :=
  fun _ hx => mem_joint.mpr fun f hf => mem_joint.mp hx f (h hf)

omit [CompactSpace G] in
private lemma joint_closed (s : Set (G →ₜ* F)) : IsClosed (joint s : Set G) := by
  rw [joint, Subgroup.coe_iInf]
  exact isClosed_iInter fun f => isClosed_eq (map_continuous f.val) continuous_const

private lemma large_target (Y : ℕ → Type) [∀ n, Group (Y n)] [∀ n, TopologicalSpace (Y n)]
    [∀ n, T2Space (Y n)] [∀ n, SecondCountableTopology (Y n)]
    (hc : ℵ₀ ≤ c) (hw : ∀ B : Set (Set G), IsTopologicalBasis B → c < #B)
    (hsep : ∀ x : G, x ≠ 1 → ∃ n, ∃ f : G →ₜ* Y n, f x ≠ 1) :
    ∃ n, ∀ t : Set (G →ₜ* Y n), #t ≤ c → ∃ f : G →ₜ* Y n, ∃ x ∈ joint t, f x ≠ 1 := by
  classical
  by_contra! h
  choose t ht hkill using h
  let e (x : G) (p : Σ n, t n) : Y p.1 := p.2.val x
  have he : Continuous e := continuous_pi fun p => map_continuous p.2.val
  have hi : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨n, f, hf⟩ := hsep (x⁻¹ * y) (mt inv_mul_eq_one.mp hne)
    apply hf
    apply hkill n f
    refine mem_joint.mpr fun g hg => ?_
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact congrFun hxy ⟨n, g, hg⟩
  obtain ⟨B, hB, hcard⟩ := small_basis hc (sigma_bound hc (mk_le_aleph0.trans hc) ht) e he hi
  exact (hw B hB).not_ge hcard

private def persists (G : Type) [Group G] [TopologicalSpace G] (c : Cardinal.{0})
    (D : Subgroup F) : Prop :=
  ∃ s : Set (G →ₜ* F), #s ≤ c ∧ ∀ t : Set (G →ₜ* F), #t ≤ c →
    ∃ f : G →ₜ* F, (joint s).map f.toMonoidHom ≤ D ∧ ∃ x ∈ joint t, f x ≠ 1

/-- Minimize the subgroup in which nontrivial images persist under small refinements. -/
private lemma stable_image (hc : ℵ₀ ≤ c)
    (hlarge : ∀ t : Set (G →ₜ* F), #t ≤ c → ∃ f : G →ₜ* F, ∃ x ∈ joint t, f x ≠ 1)
    (hcnt : {D : Subgroup F | IsClosed (D : Set F) ∧ D ≠ ⊤}.Countable)
    (hfin : ∀ D : Subgroup F, IsClosed (D : Set F) → D ≠ ⊤ → (D : Set F).Finite) :
    ∃ (D : Subgroup F) (H : Subgroup G), Nontrivial D ∧ IsClosed (H : Set G) ∧
      ∀ t : Set (G →ₜ* F), #t ≤ c → ∃ f : G →ₜ* F, H.map f.toMonoidHom ≤ D ∧
        ∀ d : D, ∃ x ∈ H, x ∈ joint t ∧ f x = d.val := by
  classical
  let P := {D : Subgroup F | IsClosed (D : Set F) ∧ persists G c D}
  have htop : ⊤ ∈ P := by
    refine ⟨isClosed_univ, ∅, by simp, fun t ht => ?_⟩
    obtain ⟨f, hf⟩ := hlarge t ht
    exact ⟨f, le_top, hf⟩
  let size (D : Subgroup F) := (D : Set F).encard
  obtain ⟨_, ⟨D, hD, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (size '' P) ⟨_, mem_image_of_mem _ htop⟩
  obtain ⟨s, hs, hp⟩ := hD.2
  have hne : Nontrivial D := by
    obtain ⟨f, hf, x, hx, hfx⟩ := hp s hs
    have hmem : f x ∈ D := hf (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
    exact ⟨⟨⟨f x, hmem⟩, 1, fun e => hfx (congrArg Subtype.val e)⟩⟩
  refine ⟨D, joint s, hne, joint_closed s, fun t ht => ?_⟩
  let u := s ∪ t
  have hu : #u ≤ c := (mk_union_le _ _).trans (add_le_of_le hc hs ht)
  let L := {E : Subgroup F | IsClosed (E : Set F) ∧ E < D}
  have hL : L.Countable := by
    refine Set.Countable.mono ?_ hcnt
    intro E hE
    exact ⟨hE.1, (hE.2.trans_le le_top).ne⟩
  have kill (E : L) : ∃ v : Set (G →ₜ* F), #v ≤ c ∧
      ∀ f : G →ₜ* F, (joint u).map f.toMonoidHom ≤ E.val → ∀ x ∈ joint v, f x = 1 := by
    have hproper := (E.property.2.trans_le le_top).ne
    have hlt : size E.val < size D := (hfin E.val E.property.1 hproper).encard_lt_encard
      (SetLike.coe_ssubset_coe.mpr E.property.2)
    by_contra! hv
    exact hmin _ (mem_image_of_mem size (show E.val ∈ P from ⟨E.property.1, u, hu, hv⟩)) hlt
  choose v hv hkill using kill
  have hsmall : #(⋃ E, v E) ≤ c := (mk_iUnion_le _).trans
    (mul_le_of_le hc ((mk_le_aleph0_iff.mpr (countable_coe_iff.mpr hL)).trans hc) (ciSup_le' hv))
  obtain ⟨f, hf, x, hx, hfx⟩ := hp _ hsmall
  have heq : (joint u).map f.toMonoidHom = D := by
    have hle := (Subgroup.map_mono (joint_anti (show s ⊆ u from subset_union_left))).trans hf
    by_contra hne'
    have hclosed : IsClosed ((joint u).map f.toMonoidHom : Set F) := by
      rw [Subgroup.coe_map]
      exact ((joint_closed u).isCompact.image (map_continuous f)).isClosed
    let E : L := ⟨_, hclosed, lt_of_le_of_ne hle hne'⟩
    exact hfx (hkill E f le_rfl x (joint_anti (subset_iUnion v E) hx))
  refine ⟨f, hf, fun d => ?_⟩
  obtain ⟨y, hy, hyd⟩ := Subgroup.mem_map.mp (heq.symm ▸ d.property :
    d.val ∈ (joint u).map f.toMonoidHom)
  exact ⟨y, joint_anti subset_union_left hy, joint_anti subset_union_right hy, hyd⟩

private lemma interpolate {I : Type} [LinearOrder I] [WellFoundedLT I] (hi : #I ≤ c)
    (D : Subgroup F) (H : Subgroup G) (hH : IsClosed (H : Set G))
    (h : ∀ t : Set (G →ₜ* F), #t ≤ c → ∃ f : G →ₜ* F, H.map f.toMonoidHom ≤ D ∧
      ∀ d : D, ∃ x ∈ H, x ∈ joint t ∧ f x = d.val) :
    ∃ π : I → G →ₜ* F, ∀ d : I → D, ∃ x, ∀ i, π i x = (d i).val := by
  classical
  let L := G →ₜ* F
  have step (i : I) (p : ∀ j, j < i → L) :=
    h (range fun j : Iio i => p j j.property) (mk_range_le.trans ((mk_set_le _).trans hi))
  let next (i : I) (p : ∀ j, j < i → L) := (step i p).choose
  let π : I → L := wellFounded_lt.fix (C := fun _ => L) next
  have hπ (i : I) : π i = next i (fun j _ => π j) := wellFounded_lt.fix_eq next i
  refine ⟨π, fun d => ?_⟩
  let C (i : I) := {x | π i x = (d i).val}
  have closed (i : I) : IsClosed (C i) := isClosed_eq (map_continuous (π i)) continuous_const
  have fin (s : Finset I) : ∃ x ∈ H, ∀ i ∈ s, π i x = (d i).val := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨1, H.one_mem, by simp⟩
    | insert i s hlt ih =>
      obtain ⟨x, hx, hxs⟩ := ih
      have hs : H.map (π i).toMonoidHom ≤ D ∧ ∀ a : D, ∃ y ∈ H,
          y ∈ joint (range fun j : Iio i => π j) ∧ π i y = a.val := by
        rw [hπ i]
        exact (step i fun j _ => π j).choose_spec
      have hxi : π i x ∈ D := hs.1 (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, hy', hyi⟩ := hs.2 (⟨π i x, hxi⟩⁻¹ * d i)
      refine ⟨x * y, H.mul_mem hx hy, fun j hj => ?_⟩
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hyi]
        exact mul_inv_cancel_left _ _
      · rw [hxs j hj, mem_joint.mp hy' (π j) ⟨⟨j, hlt j hj⟩, rfl⟩, mul_one]
  have aux (s : Finset I) : ((H : Set G) ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨x, hx, hxs⟩ := fin s
    exact ⟨x, hx, mem_iInter₂.mpr hxs⟩
  obtain ⟨x, -, hx⟩ := hH.isCompact.inter_iInter_nonempty C closed aux
  exact ⟨x, mem_iInter.mp hx⟩

/-- **Interpolation from a countable family of targets.** Let the continuous homomorphisms
from a compact group to a countable list of second-countable Hausdorff groups separate points.
Suppose each target has only countably many proper closed subgroups and all of them are finite.
If every basis of the domain is larger than an infinite cardinal `c`, one target admits a family
indexed by any well-ordered set of size at most `c` realizing every tuple in a fixed nontrivial
subgroup. -/
public theorem exists_interpolating_family {I : Type} [LinearOrder I] [WellFoundedLT I]
    (Y : ℕ → Type) [∀ n, Group (Y n)] [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    [∀ n, SecondCountableTopology (Y n)] (hc : ℵ₀ ≤ c) (hi : #I ≤ c)
    (hw : ∀ B : Set (Set G), IsTopologicalBasis B → c < #B)
    (hsep : ∀ x : G, x ≠ 1 → ∃ n, ∃ f : G →ₜ* Y n, f x ≠ 1)
    (hcnt : ∀ n, {D : Subgroup (Y n) | IsClosed (D : Set (Y n)) ∧ D ≠ ⊤}.Countable)
    (hfin : ∀ n (D : Subgroup (Y n)), IsClosed (D : Set (Y n)) → D ≠ ⊤ → (D : Set (Y n)).Finite) :
    ∃ n, ∃ D : Subgroup (Y n), Nontrivial D ∧
      ∃ π : I → G →ₜ* Y n, ∀ d : I → D, ∃ x, ∀ i, π i x = (d i).val := by
  obtain ⟨n, hn⟩ := large_target Y hc hw hsep
  obtain ⟨D, H, hD, hH, h⟩ := stable_image hc hn (hcnt n) (hfin n)
  exact ⟨n, D, hD, interpolate hi D H hH h⟩

end ClosedSubgroupNonDyadic
