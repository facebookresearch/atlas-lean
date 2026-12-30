/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import MathlibExt.GroupTheory.GroupClassesShared
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier
import MathlibExt.GroupTheory.LocallyFinite

/-!
# Local finiteness of `2`-groups with the minimal condition on centralizers

If every element of a group has `2`-power order and the centralizers of its subsets satisfy the
descending chain condition, then every finite subset of the group generates a finite subgroup. This
settles Problem 11.103 of the Kourovka Notebook in the affirmative.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 11.103 (John S. Wilson)
  (not read; unverified). UnsolvedMath record UM-00700795 (`KOU-11.103`), dataset
  ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* F. O. Wagner, *Nilpotency in groups with the minimal condition on centralizers*, J. Algebra 217,
  no. 2 (1999), 448-460, https://doi.org/10.1006/jabr.1998.7824.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103Wanted

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)

/-- **Minimal condition on centralizers.** For a subset $X$ of a group $G$, write $C_G(X)$ for the
centralizer of $X$ in $G$. The group $G$ satisfies the minimal condition on centralizers when there
is no sequence of subsets $X_0, X_1, X_2, \ldots$ of $G$ whose centralizers form a strictly
descending chain $C_G(X_0) > C_G(X_1) > C_G(X_2) > \cdots$, where $H > K$ means that $K$ is a
proper subgroup of $H$. -/
def MinimalConditionOnCentralizers (G : Type*) [Group G] : Prop :=
  ¬ ∃ X : ℕ → Set G, ∀ i, Subgroup.centralizer (X (i + 1)) < Subgroup.centralizer (X i)

/-- **Wilson's question on $2$-groups with the minimal condition on centralizers (Kourovka
problem 11.103).** The proposition that finitely many elements of a group $G$ always generate a
finite subgroup when the order of each element of $G$ is a power of $2$ and $G$ satisfies the
minimal condition on centralizers. -/
def twoGroupMinimalCentralizersLocallyFinite : Prop :=
  ∀ (G : Type) [Group G], IsPGroup 2 G → MinimalConditionOnCentralizers G → IsLocallyFinite G

open Subgroup
open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q]

/-! ### Locally finite subgroups -/

private lemma isLocallyFinite_of_injective {L : Subgroup G} (hL : IsLocallyFinite L)
    (f : Q →* G) (hf : Function.Injective f) (h : ∀ q, f q ∈ L) : IsLocallyFinite Q :=
  Group.IsLocallyFinite.of_injective hL (f.codRestrict L h)
    fun _ _ hab ↦ hf (congrArg Subtype.val hab)

private lemma isLocallyFinite_mono {H K : Subgroup G} (hK : IsLocallyFinite K) (h : H ≤ K) :
    IsLocallyFinite H :=
  isLocallyFinite_of_injective hK H.subtype H.subtype_injective fun x ↦ h x.2

private lemma finite_map (H : Subgroup G) [Finite H] (f : G →* Q) : Finite (H.map f) :=
  .of_surjective _ (f.subgroupMap_surjective H)

private lemma isLocallyFinite_iff {H : Subgroup G} :
    IsLocallyFinite H ↔ ∀ s : Set G, s.Finite → s ⊆ H → Finite (closure s) := by
  constructor
  · intro h s hs hsH
    have ht : (Subtype.val ⁻¹' s : Set H).Finite := hs.preimage Subtype.val_injective.injOn
    have := h ht.toFinset
    have hmap : (closure (ht.toFinset : Set H)).map H.subtype = closure s := by
      rw [MonoidHom.map_closure, Set.Finite.coe_toFinset]
      congr 1
      ext x
      simpa using fun hx ↦ hsH hx
    exact hmap ▸ finite_map _ _
  · intro h t
    have hfin := h (H.subtype '' t) (t.finite_toSet.image _) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    rw [← MonoidHom.map_closure] at hfin
    exact .of_equiv _ ((closure (t : Set H)).equivMapOfInjective _ H.subtype_injective).symm.toEquiv

private lemma isLocallyFinite_map {H : Subgroup G} (hH : IsLocallyFinite H) (f : G →* Q) :
    IsLocallyFinite (H.map f) := by
  refine isLocallyFinite_iff.2 fun s hs hsH ↦ ?_
  obtain ⟨t, htH, ht, rfl⟩ := Set.exists_subset_image_finite_and.1 ⟨s, hsH, hs, rfl⟩
  have := isLocallyFinite_iff.1 hH t ht htH
  rw [← MonoidHom.map_closure]
  exact finite_map _ _

/-- An extension of a locally finite group by a locally finite group is locally finite. -/
private lemma isLocallyFinite_of_ker_of_range (f : G →* Q) (hker : IsLocallyFinite f.ker)
    (hran : IsLocallyFinite f.range) : IsLocallyFinite G := by
  intro s
  set T := closure (s : Set G)
  let g := f.comp T.subtype
  have : Finite g.range := by
    rw [MonoidHom.range_comp, range_subtype, MonoidHom.map_closure]
    exact isLocallyFinite_iff.1 hran _ (s.finite_toSet.image f)
      (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  obtain ⟨t, ht⟩ := exists_of_isMulFG g.ker
  have hfin := isLocallyFinite_iff.1 hker (T.subtype '' t) (t.finite_toSet.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ht.le (subset_closure hx))
  rw [← MonoidHom.map_closure, ht] at hfin
  have : Finite g.ker := .of_equiv _ (g.ker.equivMapOfInjective _ T.subtype_injective).symm.toEquiv
  exact .of_subgroup_quotient g.ker

private lemma isLocallyFinite_sup {H K : Subgroup G} (hH : IsLocallyFinite H)
    (hK : IsLocallyFinite K) (hKH : K ≤ normalizer (H : Set G)) :
    IsLocallyFinite (H ⊔ K : Subgroup G) := by
  have : (H.subgroupOf (H ⊔ K)).Normal :=
    (normal_subgroupOf_iff_le_normalizer le_sup_left).2 (sup_le le_normalizer hKH)
  refine isLocallyFinite_of_ker_of_range (QuotientGroup.mk' (H.subgroupOf (H ⊔ K))) ?_ ?_
  · rw [QuotientGroup.ker_mk']
    exact isLocallyFinite_of_injective hH ((H ⊔ K).subtype.comp (Subgroup.subtype _))
      ((subtype_injective _).comp (subtype_injective _)) fun x ↦ x.2
  · have hK' : IsLocallyFinite (K.subgroupOf (H ⊔ K)) :=
      isLocallyFinite_of_injective hK ((H ⊔ K).subtype.comp (Subgroup.subtype _))
        ((subtype_injective _).comp (subtype_injective _)) fun x ↦ x.2
    refine isLocallyFinite_mono (isLocallyFinite_map hK' (QuotientGroup.mk' _)) ?_
    rw [MonoidHom.range_eq_map, ← subgroupOf_self (H ⊔ K), subgroupOf_sup le_sup_left le_sup_right,
      Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]

private lemma isLocallyFinite_zpowers (h2 : IsPGroup 2 G) (g : G) :
    IsLocallyFinite (zpowers g) := by
  have := (h2.isOfFinOrder two_ne_zero g).finite_zpowers
  exact fun _ ↦ inferInstance

open scoped IsMulCommutative in
private lemma isLocallyFinite_of_isMulCommutative [IsMulCommutative G] (h2 : IsPGroup 2 G) :
    IsLocallyFinite G := fun _ ↦
  CommGroup.finite_of_fg_isMulTorsion _ fun x ↦ (h2.to_subgroup _).isOfFinOrder two_ne_zero x

/-- `P` is maximal among the locally finite subgroups of `G`. -/
private abbrev MaximalLocallyFinite (P : Subgroup G) : Prop :=
  Maximal (fun H : Subgroup G ↦ IsLocallyFinite H) P

private lemma exists_le_maximalLocallyFinite {H : Subgroup G} (hH : IsLocallyFinite H) :
    ∃ P, H ≤ P ∧ MaximalLocallyFinite P := by
  refine zorn_le_nonempty₀ {K : Subgroup G | IsLocallyFinite K} (fun c hc hchain K hK ↦ ?_) H hH
  refine ⟨sSup c, isLocallyFinite_iff.2 fun s hs hsc ↦ ?_, fun _ ↦ le_sSup⟩
  obtain ⟨L, hL, hsL⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
    (f := fun K : Subgroup G ↦ (K : Set G)) (s := hs.toFinset) ⟨K, hK⟩ hchain.directedOn
    fun x hx ↦ by
      simpa using (mem_sSup_of_directedOn ⟨K, hK⟩ hchain.directedOn).1 (hsc (by simpa using hx))
  exact isLocallyFinite_iff.1 (hc hL) s hs (by simpa using hsL)

/-! ### Centralizers and centralizers modulo the centre -/

private lemma exists_min_centralizer (hG : MinimalConditionOnCentralizers G) {p : Set G → Prop}
    (hp : ∃ X, p X) :
    ∃ X, p X ∧ ∀ Y, p Y → centralizer Y ≤ centralizer X → centralizer X ≤ centralizer Y := by
  have hwf : WellFounded fun Y X : Set G ↦ centralizer Y < centralizer X :=
    wellFounded_iff_isEmpty_descending_chain.2 ⟨fun f ↦ hG ⟨f.1, f.2⟩⟩
  obtain ⟨X, hX, hmin⟩ := hwf.has_min {X | p X} hp
  refine ⟨X, hX, fun Y hY hle ↦ ?_⟩
  by_contra h
  exact hmin Y hY (lt_of_le_not_ge hle h)

private lemma exists_max_centralizer (hG : MinimalConditionOnCentralizers G) {p : Set G → Prop}
    (hp : ∃ X, p X) :
    ∃ X, p X ∧ ∀ Y, p Y → centralizer X ≤ centralizer Y → centralizer Y ≤ centralizer X := by
  obtain ⟨X₀, hX₀⟩ := hp
  obtain ⟨_, ⟨X, hX, rfl⟩, hmin⟩ := exists_min_centralizer hG
    (p := fun W ↦ ∃ X, p X ∧ (centralizer X : Set G) = W) ⟨_, X₀, hX₀, rfl⟩
  have hc (X : Set G) : centralizer (centralizer (centralizer X : Set G) : Set G) = centralizer X :=
    SetLike.coe_injective (Set.centralizer_centralizer_centralizer X)
  refine ⟨X, hX, fun Y hY hle ↦ ?_⟩
  rw [← hc X, ← hc Y]
  exact centralizer_le (hmin _ ⟨Y, hY, rfl⟩ (centralizer_le hle))

/-- The elements of `G` whose images in `G / Z(G)` centralize the image of `X`. -/
private def centralizerModCenter (X : Set G) : Subgroup G :=
  (centralizer (QuotientGroup.mk' (center G) '' X)).comap (QuotientGroup.mk' (center G))

private lemma mem_centralizerModCenter {X : Set G} {g : G} :
    g ∈ centralizerModCenter X ↔ ∀ x ∈ X, ⁅g, x⁆ ∈ center G := by
  simp only [centralizerModCenter, mem_comap, mem_centralizer_iff, Set.forall_mem_image]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, eq_comm]

private lemma centralizerModCenter_anti {X Y : Set G} (h : X ⊆ Y) :
    centralizerModCenter Y ≤ centralizerModCenter X := fun _ hg ↦
  mem_centralizerModCenter.2 fun x hx ↦ mem_centralizerModCenter.1 hg x (h hx)

private lemma subset_centralizerModCenter_comm {X Y : Set G} :
    X ⊆ centralizerModCenter Y ↔ Y ⊆ centralizerModCenter X := by
  suffices ∀ X Y : Set G, X ⊆ centralizerModCenter Y → Y ⊆ centralizerModCenter X from
    ⟨this X Y, this Y X⟩
  refine fun X Y h y hy ↦ mem_centralizerModCenter.2 fun x hx ↦ ?_
  rw [← commutatorElement_inv]
  exact inv_mem (mem_centralizerModCenter.1 (h hx) y hy)

private lemma centralizer_le_centralizerModCenter (X : Set G) :
    centralizer X ≤ centralizerModCenter X := fun g hg ↦
  mem_centralizerModCenter.2 fun x hx ↦ by
    rw [commutatorElement_eq_one_iff_mul_comm.2 (mem_centralizer_iff.1 hg x hx).symm]
    exact one_mem _

private lemma normalizer_le_normalizer_centralizer (X : Set G) :
    normalizer X ≤ normalizer (centralizer X : Set G) := by
  refine le_normalizer_iff.2 fun h hh k hk ↦ mem_centralizer_iff.2 fun x hx ↦ ?_
  have := mem_centralizer_iff.1 hk _ ((mem_set_normalizer_iff''.1 hh x).1 hx)
  calc x * (h * k * h⁻¹) = h * ((h⁻¹ * x * h) * k) * h⁻¹ := by group
    _ = h * k * h⁻¹ * x := by rw [this]; group

private lemma normalizer_le_normalizer_centralizerModCenter (X : Set G) :
    normalizer X ≤ normalizer (centralizerModCenter X : Set G) := by
  refine le_normalizer_iff.2 fun h hh k hk ↦ mem_centralizerModCenter.2 fun x hx ↦ ?_
  have := mem_centralizerModCenter.1 hk _ ((mem_set_normalizer_iff''.1 hh x).1 hx)
  have := (inferInstance : (center G).Normal).conj_mem _ this h
  rwa [conjugate_commutatorElement, show h * (h⁻¹ * x * h) * h⁻¹ = x by group] at this

private lemma commutatorElement_mul_left_of_mem_center {z : G} (hz : z ∈ center G) (x y : G) :
    ⁅z * x, y⁆ = ⁅x, y⁆ := by
  calc ⁅z * x, y⁆ = z * (x * y * x⁻¹) * z⁻¹ * y⁻¹ := by rw [commutatorElement_def]; group
    _ = ⁅x, y⁆ := by rw [← mem_center_iff.1 hz, commutatorElement_def]; group

private lemma conj_commutatorElement_of_mem_center {a y : G} (hy : ⁅a, y⁆ ∈ center G) (x : G) :
    a * ⁅x, y⁆ * a⁻¹ = ⁅a * x * a⁻¹, y⁆ := by
  rw [conjugate_commutatorElement, show a * y * a⁻¹ = ⁅a, y⁆ * y from conj_eq_commutatorElement_mul,
    ← commutatorElement_inv, commutatorElement_mul_left_of_mem_center hy, commutatorElement_inv]

private lemma centralizerModCenter_le_of_centralizer_le {X Y : Set G} (hXY : X ⊆ Y)
    (hX : centralizer X ≤ center G)
    (h : centralizer (centralizerModCenter Y : Set G) ≤
      centralizer (centralizerModCenter X : Set G)) :
    centralizerModCenter X ≤ centralizerModCenter Y := by
  refine fun a ha ↦ mem_centralizerModCenter.2 fun x hx ↦ ?_
  have hz : (a * x * a⁻¹)⁻¹ * x ∈ center G := by
    refine hX (mem_centralizer_iff.2 fun f hf ↦ ?_)
    have hxf : ⁅x, f⁆ ∈ centralizer (centralizerModCenter X : Set G) := by
      refine h (mem_centralizer_iff.2 fun b hb ↦ mul_inv_eq_iff_eq_mul.1 ?_)
      have hb := mem_centralizerModCenter.1 hb
      rw [conj_commutatorElement_of_mem_center (hb f (hXY hf)),
        show b * x * b⁻¹ = ⁅b, x⁆ * x from conj_eq_commutatorElement_mul,
        commutatorElement_mul_left_of_mem_center (hb x hx)]
    have := mul_inv_eq_iff_eq_mul.2 (mem_centralizer_iff.1 hxf a ha)
    rw [conj_commutatorElement_of_mem_center (mem_centralizerModCenter.1 ha f hf),
      commutatorElement_def, commutatorElement_def, mul_left_inj] at this
    calc f * ((a * x * a⁻¹)⁻¹ * x)
        = (a * x * a⁻¹)⁻¹ * (a * x * a⁻¹ * f * (a * x * a⁻¹)⁻¹) * x := by group
      _ = (a * x * a⁻¹)⁻¹ * x * f := by rw [this]; group
  have := (inferInstance : (center G).Normal).conj_mem _ (inv_mem hz) x
  rwa [show x * ((a * x * a⁻¹)⁻¹ * x)⁻¹ * x⁻¹ = ⁅a, x⁆ by rw [commutatorElement_def]; group] at this

private lemma exists_finite_centralizer_le (hG : MinimalConditionOnCentralizers G) (L : Set G) :
    ∃ s : Set G, s.Finite ∧ s ⊆ L ∧ centralizer s ≤ centralizer L := by
  obtain ⟨s, ⟨hs, hsL⟩, hmin⟩ := exists_min_centralizer hG (p := fun s ↦ s.Finite ∧ s ⊆ L)
    ⟨∅, Set.finite_empty, Set.empty_subset _⟩
  refine ⟨s, hs, hsL, fun g hg ↦ mem_centralizer_iff.2 fun x hx ↦ ?_⟩
  exact mem_centralizer_iff.1 (hmin (insert x s) ⟨hs.insert x, Set.insert_subset hx hsL⟩
    (centralizer_le (Set.subset_insert x s)) hg) x (Set.mem_insert x s)

private lemma exists_finite_centralizerModCenter_le (hG : MinimalConditionOnCentralizers G)
    {L : Set G} (hL : centralizer L ≤ center G) :
    ∃ s : Set G, s.Finite ∧ s ⊆ L ∧ centralizerModCenter s ≤ centralizerModCenter L := by
  obtain ⟨s₀, hs₀, hs₀L, hs₀c⟩ := exists_finite_centralizer_le hG L
  obtain ⟨_, ⟨s, ⟨hs, hsL, hsc⟩, rfl⟩, hmax⟩ := exists_max_centralizer hG
    (p := fun W ↦ ∃ s : Set G, (s.Finite ∧ s ⊆ L ∧ centralizer s ≤ center G) ∧
      (centralizerModCenter s : Set G) = W) ⟨_, s₀, ⟨hs₀, hs₀L, hs₀c.trans hL⟩, rfl⟩
  refine ⟨s, hs, hsL, fun a ha ↦ mem_centralizerModCenter.2 fun x hx ↦ ?_⟩
  have hsx := Set.subset_insert x s
  exact mem_centralizerModCenter.1 (centralizerModCenter_le_of_centralizer_le hsx hsc
    (hmax _ ⟨insert x s, ⟨hs.insert x, Set.insert_subset hx hsL, (centralizer_le hsx).trans hsc⟩,
      rfl⟩ (centralizer_le (centralizerModCenter_anti hsx))) ha) x (Set.mem_insert x s)

/-! ### Normalizers in `2`-groups -/

private lemma exists_mem_normalizer (h2 : IsPGroup 2 G) {P D : Subgroup G}
    (hP : IsLocallyFinite P) (hDP : D < P) {s : Set G} (hs : s.Finite) (hsD : s ⊆ D) :
    ∃ E : Subgroup G, s ⊆ E ∧ E ≤ D ∧ ∃ h ∈ P, h ∉ D ∧ h ∈ normalizer (E : Set G) := by
  obtain ⟨g, hgP, hgD⟩ := IsConcreteLE.exists_of_lt hDP
  set T := closure (insert g s)
  have hT : insert g s ⊆ (P : Set G) := Set.insert_subset hgP (hsD.trans hDP.le)
  have : Finite T := isLocallyFinite_iff.1 hP _ (hs.insert g) hT
  have : Group.IsNilpotent T := (h2.to_subgroup T).isNilpotent
  have hlt : D.subgroupOf T < ⊤ := lt_top_iff_ne_top.2 fun h ↦
    hgD (subgroupOf_eq_top.1 h (subset_closure (Set.mem_insert g s)))
  obtain ⟨h, hh, hhD⟩ := IsConcreteLE.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  refine ⟨T ⊓ D, fun x hx ↦ ⟨subset_closure (Set.mem_insert_of_mem g hx), hsD hx⟩, inf_le_right,
    h, (closure_le P).2 hT h.2, hhD, ?_⟩
  rw [← inf_subgroupOf_left, ← subgroupOf_normalizer_eq inf_le_left] at hh
  exact hh

private lemma exists_sq_mem (h2 : IsPGroup 2 G) {D : Subgroup G} {a : G} (ha : a ∉ D) :
    ∃ n : ℕ, a ^ n ∉ D ∧ (a ^ n) ^ 2 ∈ D := by
  classical
  have hex : ∃ k, a ^ 2 ^ k ∈ D := (h2 a).imp fun k hk ↦ by simp [hk]
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ ha (by simpa [h] using Nat.find_spec hex)
  refine ⟨2 ^ k, Nat.find_min hex (by lia), ?_⟩
  rw [← pow_mul, ← pow_succ, ← hk]
  exact Nat.find_spec hex

private lemma exists_isLocallyFinite_of_sq_mem (h2 : IsPGroup 2 G) {D : Subgroup G}
    (hD : IsLocallyFinite D) {a b : G} (ha : a ∈ normalizer (D : Set G))
    (hb : b ∈ normalizer (D : Set G)) (ha2 : a ^ 2 ∈ D) (hb2 : b ^ 2 ∈ D) :
    ∃ R : Subgroup G, IsLocallyFinite R ∧ D ≤ R ∧ a ∈ R ∧ b ∈ R := by
  have hK := isLocallyFinite_sup hD (isLocallyFinite_zpowers h2 (a * b))
    (zpowers_le.2 (mul_mem ha hb))
  have hab : a * b ∈ D ⊔ zpowers (a * b) := mem_sup_right (mem_zpowers _)
  have haK : a ∈ normalizer ((D ⊔ zpowers (a * b) : Subgroup G) : Set G) := by
    have hD' : a ^ 2 * b ^ 2 ∈ D := mul_mem ha2 hb2
    have hconj : (MulAut.conj a : G →* G) (a * b) = a ^ 2 * b ^ 2 * (a * b)⁻¹ := by
      simp [pow_two, mul_assoc]
    rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_sup, mem_normalizer_iff_map_conj_eq.1 ha,
      MonoidHom.map_zpowers, hconj]
    refine le_antisymm
      (sup_le le_sup_left (zpowers_le.2 (mul_mem (mem_sup_left hD') (inv_mem hab))))
      (sup_le le_sup_left (zpowers_le.2 ?_))
    have h := mul_mem (inv_mem (mem_sup_right (S := D)
      (mem_zpowers (a ^ 2 * b ^ 2 * (a * b)⁻¹)))) (mem_sup_left hD')
    rwa [show (a ^ 2 * b ^ 2 * (a * b)⁻¹)⁻¹ * (a ^ 2 * b ^ 2) = a * b by group] at h
  refine ⟨_, isLocallyFinite_sup hK (isLocallyFinite_zpowers h2 a) (zpowers_le.2 haK),
    le_sup_left.trans le_sup_left, mem_sup_right (mem_zpowers a), ?_⟩
  have := mul_mem (inv_mem (mem_sup_right (S := D ⊔ zpowers (a * b)) (mem_zpowers a)))
    (mem_sup_left (T := zpowers a) hab)
  rwa [inv_mul_cancel_left] at this

/-- Let `K` send the subsets of a `2`-group to subgroups so that `X ⊆ K Y` implies `Y ⊆ K X` and the
normalizer of `X` normalizes `K X`. Then no distinct maximal locally finite subgroups `P` and `Q`
satisfy all of the following: `K (P ⊓ Q) ≤ K (P' ⊓ Q')` for all distinct maximal locally finite
subgroups `P'` and `Q'` with `P ⊓ Q ≤ P' ⊓ Q'`; `K {e}` is locally finite for some
`e ∈ K (P ⊓ Q)`; and `K s ≤ K (P ⊓ Q)` for some finite `s ⊆ P ⊓ Q`. -/
private lemma false_of_maximalLocallyFinite (h2 : IsPGroup 2 G) {K : Set G → Subgroup G}
    (hK : ∀ X Y : Set G, X ⊆ K Y → Y ⊆ K X)
    (hKn : ∀ X : Set G, normalizer X ≤ normalizer (K X : Set G)) {P Q : Subgroup G}
    (hP : MaximalLocallyFinite P) (hQ : MaximalLocallyFinite Q) (hPQ : P ≠ Q)
    (hmax : ∀ P' Q' : Subgroup G, MaximalLocallyFinite P' → MaximalLocallyFinite Q' → P' ≠ Q' →
      P ⊓ Q ≤ P' ⊓ Q' → K (P ⊓ Q : Subgroup G) ≤ K (P' ⊓ Q' : Subgroup G))
    {e : G} (he : e ∈ K (P ⊓ Q : Subgroup G)) (heK : IsLocallyFinite (K {e}))
    {s : Set G} (hs : s.Finite) (hsD : s ⊆ (P ⊓ Q : Subgroup G))
    (hsK : K s ≤ K (P ⊓ Q : Subgroup G)) : False := by
  have anti {X Y : Set G} (h : X ⊆ Y) : K Y ≤ K X := hK _ _ (h.trans (hK _ _ le_rfl))
  set S := K (K (P ⊓ Q : Subgroup G))
  have hS {P' Q' : Subgroup G} (hP' : MaximalLocallyFinite P') (hQ' : MaximalLocallyFinite Q')
      (hne : P' ≠ Q') (hle : P ⊓ Q ≤ P' ⊓ Q') : P' ⊓ Q' ≤ S :=
    hK _ _ (hmax P' Q' hP' hQ' hne hle)
  have hDS : P ⊓ Q ≤ S := hS hP hQ hPQ le_rfl
  have hSfin : IsLocallyFinite S :=
    isLocallyFinite_mono heK (anti (Set.singleton_subset_iff.2 he))
  have hnorm (E : Subgroup G) (hsE : s ⊆ E) (hES : E ≤ S) :
      normalizer (E : Set G) ≤ normalizer (S : Set G) := by
    have hE : K E = K (P ⊓ Q : Subgroup G) := le_antisymm ((anti hsE).trans hsK) (hK _ _ hES)
    simpa only [hE] using (hKn E).trans (hKn (K E))
  obtain ⟨M, hSM, hM⟩ := exists_le_maximalLocallyFinite hSfin
  obtain ⟨P₁, hP₁, hne₁, hDP₁⟩ : ∃ P₁, MaximalLocallyFinite P₁ ∧ P₁ ≠ M ∧ P ⊓ Q ≤ P₁ := by
    by_cases h : P = M
    · exact ⟨Q, hQ, fun h' ↦ hPQ (h.trans h'.symm), inf_le_right⟩
    · exact ⟨P, hP, h, inf_le_left⟩
  have hD₁ : P ⊓ Q ≤ P₁ ⊓ M := le_inf hDP₁ (hDS.trans hSM)
  have hD₁S : P₁ ⊓ M ≤ S := hS hP₁ hM hne₁ hD₁
  -- Some `a ∈ P₁ \ M` normalizes `S`, so `S` is not maximal and some `b ∈ M \ S` normalizes it.
  obtain ⟨E, hsE, hED, a, haP, haD, haE⟩ := exists_mem_normalizer h2 hP₁.prop
    (inf_le_left.lt_of_ne fun h ↦ hne₁ (hP₁.eq_of_le hM.prop (inf_eq_left.1 h))) hs
    (hsD.trans hD₁)
  have haS := hnorm E hsE (hED.trans hD₁S) haE
  have hSM' : S < M := hSM.lt_of_ne fun h ↦ haD ⟨haP, hM.le_of_ge
    (isLocallyFinite_sup hSfin (isLocallyFinite_zpowers h2 a) (zpowers_le.2 haS))
    (h ▸ le_sup_left) (mem_sup_right (mem_zpowers a))⟩
  obtain ⟨F, hsF, hFS, b, hbM, hbS, hbF⟩ :=
    exists_mem_normalizer h2 hM.prop hSM' hs (hsD.trans hDS)
  -- Powers of `a` and `b` are involutions modulo `S`, so they lie in a locally finite `R ≥ S`.
  obtain ⟨m, hm, hm2⟩ := exists_sq_mem h2 fun h ↦ haD ⟨haP, hSM h⟩
  obtain ⟨n, hn, hn2⟩ := exists_sq_mem h2 hbS
  obtain ⟨R, hR, hSR, haR, hbR⟩ := exists_isLocallyFinite_of_sq_mem h2 hSfin (pow_mem haS m)
    (pow_mem (hnorm F hsF hFS hbF) n) hm2 hn2
  obtain ⟨M', hRM', hM'⟩ := exists_le_maximalLocallyFinite hR
  have hne : M' ≠ M := by
    rintro rfl
    exact hm (hD₁S ⟨pow_mem haP m, hRM' haR⟩)
  exact hn (hS hM' hM hne (hDS.trans (le_inf (hSR.trans hRM') hSM)) ⟨hRM' hbR, pow_mem hbM n⟩)

/-! ### Groups whose noncentral elements have locally finite centralizers -/

private lemma isLocallyFinite_centralizerModCenter (h2 : IsPGroup 2 G) {x : G}
    (hx : IsLocallyFinite (centralizer {x})) : IsLocallyFinite (centralizerModCenter {x}) := by
  have hmem (g : centralizerModCenter {x}) : ⁅(g : G), x⁆ ∈ center G :=
    mem_centralizerModCenter.1 g.2 x rfl
  let f : centralizerModCenter {x} →* center G :=
    { toFun g := ⟨⁅(g : G), x⁆, hmem g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' g h := Subtype.ext (by
        have := mem_center_iff.1 (hmem h) g
        calc ⁅(g * h : G), x⁆ = g * ⁅(h : G), x⁆ * x * (g : G)⁻¹ * x⁻¹ := by
              simp only [commutatorElement_def]; group
          _ = ⁅(h : G), x⁆ * ⁅(g : G), x⁆ := by
              rw [this]; simp only [commutatorElement_def]; group
          _ = ⁅(g : G), x⁆ * ⁅(h : G), x⁆ := mem_center_iff.1 (hmem g) _) }
  refine isLocallyFinite_of_ker_of_range f ?_ ?_
  · refine isLocallyFinite_of_injective hx ((Subgroup.subtype _).comp f.ker.subtype)
      ((subtype_injective _).comp (subtype_injective _)) fun g ↦ ?_
    exact mem_centralizer_singleton_iff.2
      (commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val g.2))
  · exact isLocallyFinite_of_isMulCommutative ((h2.to_subgroup _).to_subgroup _)

private lemma exists_le_centralizerModCenter (h2 : IsPGroup 2 G)
    (hG : MinimalConditionOnCentralizers G) {P : Subgroup G} (hP : IsLocallyFinite P)
    (hZ : center G ≠ ⊤) : ∃ x ∉ center G, P ≤ centralizerModCenter {x} := by
  by_cases hPZ : P ≤ center G
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ center G := by simpa [Subgroup.eq_top_iff'] using hZ
    exact ⟨x, hx, (hPZ.trans (center_le_centralizer _)).trans
      (centralizer_le_centralizerModCenter _)⟩
  obtain ⟨y, hyP, hyZ⟩ := IsConcreteLE.not_le_iff_exists.1 hPZ
  by_cases hc : centralizer (P : Set G) ≤ center G
  · obtain ⟨s, hs, hsP, hsle⟩ := exists_finite_centralizerModCenter_le hG hc
    have hyP' : insert y s ⊆ (P : Set G) := Set.insert_subset hyP hsP
    set E := (closure (insert y s)).map (QuotientGroup.mk' (center G))
    have := isLocallyFinite_iff.1 hP _ (hs.insert y) hyP'
    have : Finite E := finite_map _ _
    have hyE : QuotientGroup.mk' (center G) y ∈ E :=
      mem_map_of_mem _ (subset_closure (Set.mem_insert y s))
    have : Nontrivial E := ⟨⟨_, hyE⟩, 1, fun h ↦ hyZ
      ((QuotientGroup.eq_one_iff y).1 (congrArg Subtype.val h))⟩
    have := ((h2.to_quotient (center G)).to_subgroup E).center_nontrivial
    obtain ⟨⟨⟨_, x, hx, rfl⟩, hxc⟩, hne⟩ := exists_ne (1 : center E)
    refine ⟨x, fun hxZ ↦ hne (Subtype.ext (Subtype.ext ((QuotientGroup.eq_one_iff x).2 hxZ))), ?_⟩
    have hxs : x ∈ centralizerModCenter (P : Set G) := by
      refine hsle (mem_centralizerModCenter.2 fun z hz ↦ ?_)
      have := congrArg Subtype.val (mem_center_iff.1 hxc
        ⟨_, mem_map_of_mem _ (subset_closure (Set.mem_insert_of_mem y hz))⟩)
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact this.symm
    exact subset_centralizerModCenter_comm.1 (Set.singleton_subset_iff.2 hxs)
  · obtain ⟨x, hxP, hxZ⟩ := IsConcreteLE.not_le_iff_exists.1 hc
    exact ⟨x, hxZ, subset_centralizerModCenter_comm.1 (Set.singleton_subset_iff.2
      (centralizer_le_centralizerModCenter _ hxP))⟩

private lemma isLocallyFinite_of_centralizer (h2 : IsPGroup 2 G)
    (hG : MinimalConditionOnCentralizers G)
    (hC : ∀ x ∉ center G, IsLocallyFinite (centralizer {x})) : IsLocallyFinite G := by
  by_contra hnot
  have htop (H : Subgroup G) (hH : IsLocallyFinite H) : H ≠ ⊤ := by
    rintro rfl
    exact hnot (isLocallyFinite_of_injective hH (MonoidHom.id G) Function.injective_id mem_top)
  obtain ⟨P₀, Q₀, hPQ₀⟩ : ∃ P Q : Subgroup G,
      MaximalLocallyFinite P ∧ MaximalLocallyFinite Q ∧ P ≠ Q := by
    obtain ⟨P, -, hP⟩ := exists_le_maximalLocallyFinite (isLocallyFinite_zpowers h2 (1 : G))
    obtain ⟨g, hg⟩ : ∃ g, g ∉ P := by simpa [Subgroup.eq_top_iff'] using htop P hP.prop
    obtain ⟨Q, hgQ, hQ⟩ := exists_le_maximalLocallyFinite (isLocallyFinite_zpowers h2 g)
    exact ⟨P, Q, hP, hQ, fun h ↦ hg (h ▸ hgQ (mem_zpowers g))⟩
  by_cases hcase : ∃ P Q : Subgroup G, MaximalLocallyFinite P ∧ MaximalLocallyFinite Q ∧ P ≠ Q ∧
      centralizer ((P ⊓ Q : Subgroup G) : Set G) ≤ center G
  · obtain ⟨P₁, Q₁, h₁⟩ := hcase
    obtain ⟨_, ⟨P, Q, ⟨hP, hQ, hPQ, hc⟩, rfl⟩, hmax⟩ := exists_max_centralizer hG
      (p := fun W ↦ ∃ P Q : Subgroup G, (MaximalLocallyFinite P ∧ MaximalLocallyFinite Q ∧ P ≠ Q ∧
        centralizer ((P ⊓ Q : Subgroup G) : Set G) ≤ center G) ∧
        (centralizerModCenter ((P ⊓ Q : Subgroup G) : Set G) : Set G) = W)
      ⟨_, P₁, Q₁, h₁, rfl⟩
    obtain ⟨x, hx, hPx⟩ := exists_le_centralizerModCenter h2 hG hP.prop
      (htop _ (isLocallyFinite_of_isMulCommutative (h2.to_subgroup _)))
    obtain ⟨s, hs, hsD, hsN⟩ := exists_finite_centralizerModCenter_le hG hc
    exact false_of_maximalLocallyFinite h2 (fun _ _ ↦ subset_centralizerModCenter_comm.1)
      normalizer_le_normalizer_centralizerModCenter hP hQ hPQ
      (fun P' Q' hP' hQ' hne hle ↦ centralizerModCenter_le_of_centralizer_le hle hc
        (hmax _ ⟨P', Q', ⟨hP', hQ', hne, (centralizer_le hle).trans hc⟩, rfl⟩
          (centralizer_le (centralizerModCenter_anti hle))))
      (Set.singleton_subset_iff.1 (subset_centralizerModCenter_comm.1 (inf_le_left.trans hPx)))
      (isLocallyFinite_centralizerModCenter h2 (hC x hx)) hs hsD hsN
  · obtain ⟨_, ⟨P, Q, ⟨hP, hQ, hPQ⟩, rfl⟩, hmin⟩ := exists_min_centralizer hG
      (p := fun W ↦ ∃ P Q : Subgroup G,
        (MaximalLocallyFinite P ∧ MaximalLocallyFinite Q ∧ P ≠ Q) ∧ (P ⊓ Q : Subgroup G) = W)
      ⟨_, P₀, Q₀, hPQ₀, rfl⟩
    obtain ⟨e, he, heZ⟩ := IsConcreteLE.not_le_iff_exists.1
      fun h ↦ hcase ⟨P, Q, hP, hQ, hPQ, h⟩
    obtain ⟨s, hs, hsD, hsC⟩ := exists_finite_centralizer_le hG ((P ⊓ Q : Subgroup G) : Set G)
    exact false_of_maximalLocallyFinite h2
      (fun _ _ h y hy ↦ mem_centralizer_iff.2 fun x hx ↦ (mem_centralizer_iff.1 (h hx) y hy).symm)
      normalizer_le_normalizer_centralizer hP hQ hPQ
      (fun P' Q' hP' hQ' hne hle ↦ hmin _ ⟨P', Q', ⟨hP', hQ', hne⟩, rfl⟩ (centralizer_le hle))
      he (hC e heZ) hs hsD hsC

/-! ### The theorem -/

private lemma minimalConditionOnCentralizers_subgroup (hG : MinimalConditionOnCentralizers G)
    (H : Subgroup G) : MinimalConditionOnCentralizers H := by
  rintro ⟨X, hX⟩
  refine hG ⟨fun i ↦ H.subtype '' (centralizer (centralizer (X i) : Set H) : Set H), fun i ↦
    lt_of_le_not_ge (centralizer_le (Set.image_mono (centralizer_le (hX i).le)))
      fun hle ↦ (hX i).not_ge fun h hh ↦ mem_centralizer_iff.2 fun x hx ↦ Subtype.ext ?_⟩
  refine mem_centralizer_iff.1 (hle (mem_centralizer_iff.2 ?_)) x
    ⟨x, Set.subset_centralizer_centralizer hx, rfl⟩
  rintro _ ⟨k, hk, rfl⟩
  exact congrArg Subtype.val (mem_centralizer_iff.1 hk h hh).symm

/--
**Every $2$-group with the minimal condition on centralizers is locally finite (Kourovka 11.103).**
Let $G$ be a group in which the order of each element is a power of $2$. If no infinite sequence
$X_0, X_1, X_2, \ldots$ of subsets of $G$ has centralizers $C_G(X_i)$ forming a strictly descending
chain $C_G(X_0) > C_G(X_1) > C_G(X_2) > \cdots$, then every finite subset of $G$ generates a finite
subgroup. This settles Kourovka Problem 11.103 (John S. Wilson) in the affirmative; the result is
credited to F. O. Wagner (1999).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 11.103 (John S. Wilson)
(not read; unverified); resolution: F. O. Wagner, Nilpotency in groups with the minimal condition
on centralizers, J. Algebra 217, no. 2 (1999), 448-460, https://doi.org/10.1006/jabr.1998.7824.
-/
public theorem twoGroupMinimalCentralizersLocallyFinite_holds :
    twoGroupMinimalCentralizersLocallyFinite := by
  intro G _ h2 hG
  by_contra hnot
  obtain ⟨X, hX, hmin⟩ := exists_min_centralizer hG
    (p := fun X ↦ ¬ IsLocallyFinite (centralizer X)) ⟨∅, fun h ↦ hnot
      (isLocallyFinite_of_injective h (MonoidHom.id G) Function.injective_id
        fun _ ↦ mem_centralizer_iff.2 fun _ ↦ False.elim)⟩
  refine hX (isLocallyFinite_of_centralizer (h2.to_subgroup _)
    (minimalConditionOnCentralizers_subgroup hG _) fun x hx ↦ ?_)
  by_contra hxn
  refine hx (mem_center_iff.2 fun y ↦ Subtype.ext ?_)
  refine (mem_centralizer_iff.1 (hmin (insert (x : G) X) (fun h ↦ hxn ?_)
    (centralizer_le (Set.subset_insert _ X)) y.2) x (Set.mem_insert _ X)).symm
  refine isLocallyFinite_of_injective h ((centralizer X).subtype.comp (Subgroup.subtype _))
    ((subtype_injective _).comp (subtype_injective _)) fun q ↦ mem_centralizer_iff.2 ?_
  rintro z (rfl | hz)
  · exact congrArg Subtype.val (mem_centralizer_iff.1 q.2 x rfl)
  · exact mem_centralizer_iff.1 q.1.2 z hz

end MathlibExt.GroupTheory.TwoGroupMinimalConditionCentralizersKourovka11Problem103Wanted
