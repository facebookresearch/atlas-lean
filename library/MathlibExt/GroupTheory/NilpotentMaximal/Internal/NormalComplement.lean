/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Normalizers
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.NoncommRing

/-!
# The odd prime criterion and nilpotent maximal subgroups
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (IsMaxAbelian thompson_eq_of_forall_le)
open MathlibExt.GroupTheory.TwoAutomorphismSquare renaming
  thompson → JJ, thompson_le → JJ_le, normalizer_le_normalizer_thompson → nz_le_JJ
open HeinekenWitness.Key renaming
  innerCenter → ZZ, map_inside → map_ZZ
open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj

/-! ## Induction for Thompson’s normal complement theorem -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

/- Invariance under isomorphisms. -/
lemma PNil.map {G G' : Type*} [Group G] [Group G'] {p : ℕ} {X : Subgroup G} (h : PNil p X)
    (e : G ≃* G') : PNil p (X.map e.toMonoidHom) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hap hbp
  have ho : ∀ x : G, orderOf (e.toMonoidHom x) = orderOf x := fun x ↦
    orderOf_injective e.toMonoidHom e.injective x
  rw [ho] at hap hbp
  rw [← map_mul, ho]
  exact h a ha b hb hap hbp

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

lemma nz_map_conj (H : Subgroup G) (g : G) :
    nz (H.map (MulAut.conj g).toMonoidHom) = (nz H).map (MulAut.conj g).toMonoidHom := by
  have hle : ∀ (K : Subgroup G) (u : G), (nz K).map (MulAut.conj u).toMonoidHom ≤
      nz (K.map (MulAut.conj u).toMonoidHom) := by
    rintro K u _ ⟨x, hx, rfl⟩
    refine mem_nz_of_conj ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨x * y * x⁻¹, nz_conj hx hy, ?_⟩
    change u * (x * y * x⁻¹) * u⁻¹ = u * x * u⁻¹ * (u * y * u⁻¹) * (u * x * u⁻¹)⁻¹
    group
  apply le_antisymm
  · intro x hx
    have h1 := hle (H.map (MulAut.conj g).toMonoidHom) g⁻¹ ⟨x, hx, rfl⟩
    have h2 : (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = H := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have : g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z := by group
        change g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ ∈ H
        rwa [this]
      · intro hy
        refine ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩, ?_⟩
        change g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y
        group
    rw [h2] at h1
    refine ⟨_, h1, ?_⟩
    change g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x
    group
  · exact hle H g

/- The hypothesis of Thompson's theorem for a Sylow subgroup. -/
def Hyp (P : Sylow p G) : Prop :=
  PNil p (nz (ZZ (P : Subgroup G))) ∧ PNil p (nz (JJ (P : Subgroup G)))

/- The hypothesis does not depend on the Sylow subgroup. -/
lemma Hyp.conj {P : Sylow p G} (h : Hyp P) (Q : Sylow p G) : Hyp Q := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  have h1 : ((g • P : Sylow p G) : Subgroup G) =
      (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
    ext x
    change x ∈ g • P ↔ _
    rw [← SetLike.mem_coe, Sylow.coe_smul]
    rfl
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  unfold Hyp
  rw [h1, ← map_ZZ _ hinj, ← map_JJ _ hinj, nz_map_conj, nz_map_conj]
  exact ⟨h.1.map (MulAut.conj g), h.2.map (MulAut.conj g)⟩

omit hp in
/- The hypothesis passes to subgroups that contain the Sylow subgroup. -/
lemma Hyp.subtype {P : Sylow p G} (h : Hyp P) {Y : Subgroup G} (hPY : (P : Subgroup G) ≤ Y) :
    Hyp (P.subtype hPY) := by
  have h1 : ((P.subtype hPY : Sylow p Y) : Subgroup Y).map Y.subtype = P := by
    rw [Sylow.coe_subtype, Subgroup.map_subgroupOf_eq_of_le hPY]
  constructor
  · apply pnil_nz_subtype
    rw [map_ZZ _ Y.subtype_injective, h1]
    exact h.1
  · apply pnil_nz_subtype
    rw [map_JJ _ Y.subtype_injective, h1]
    exact h.2

/- The induction hypothesis of Thompson's theorem. -/
def IH (p : ℕ) (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Nat.card G < n → ∀ P : Sylow p G, Hyp P →
    PNil p (⊤ : Subgroup G)

omit hp in
lemma pnil_of_lt (hIH : IH.{u} p (Nat.card G)) {P : Sylow p G} (h : Hyp P) {Y : Subgroup G}
    (hPY : (P : Subgroup G) ≤ Y) (hY : Y ≠ ⊤) : PNil p Y := by
  rw [← pnil_top_subtype]
  refine hIH Y ?_ (P.subtype hPY) (h.subtype hPY)
  exact lt_of_le_of_ne (Subgroup.card_le_card_group Y) fun h ↦ hY (Subgroup.eq_top_of_card_eq Y h)

/- In a minimal counterexample there is a nontrivial normal `p`-subgroup. -/
lemma exists_normal (hIH : IH.{u} p (Nat.card G)) {P : Sylow p G} (h : Hyp P)
    (hn : ¬ PNil p (⊤ : Subgroup G)) : ∃ H : Subgroup G, H ≠ ⊥ ∧ IsPGroup p H ∧ H.Normal := by
  have hex : ∃ H : Subgroup G, H ≠ ⊥ ∧ IsPGroup p H ∧ ¬ PNil p (nz H) := by
    by_contra hcon
    push Not at hcon
    exact hn (frobenius _ G le_rfl hcon)
  let S : Set (Subgroup G) := {H | H ≠ ⊥ ∧ IsPGroup p H ∧ ¬ PNil p (nz H)}
  obtain ⟨H, ⟨hH1, hH2, hH3⟩, hmax⟩ := (Set.toFinite S).exists_maximalFor
    (fun H : Subgroup G ↦ (Nat.card (nz H)).factorization p) S hex
  refine ⟨H, hH1, hH2, ?_⟩
  by_contra hnorm
  have hne : nz H ≠ ⊤ := fun h ↦ hnorm (Subgroup.normalizer_eq_top_iff.mp h)
  have hHN : H ≤ nz H := Subgroup.le_normalizer
  obtain ⟨R⟩ : Nonempty (Sylow p (nz H)) := inferInstance
  have hRp : IsPGroup p ((R : Subgroup (nz H)).map (nz H).subtype) := R.isPGroup.map _
  obtain ⟨T, hT⟩ := hRp.exists_le_sylow
  set R' := (R : Subgroup (nz H)).map (nz H).subtype with hR'
  have hTh : Hyp T := h.conj T
  by_cases hRT : R' = T
  · -- the normalizer contains a Sylow subgroup
    apply hH3
    refine pnil_of_lt hIH hTh ?_ hne
    rw [← hRT]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  · -- the normalizer of `R'` is larger
    have hlt : R' < T := lt_of_le_of_ne hT hRT
    obtain ⟨g, hgT, hgR, hgN⟩ := exists_nz T.isPGroup hlt
    have hHR : H ≤ R' := by
      have h1 : IsPGroup p (H.subgroupOf (nz H)) :=
        hH2.comap_of_injective _ (Subgroup.subtype_injective _)
      have h2 : (H.subgroupOf (nz H)).Normal := Subgroup.normal_in_normalizer
      have h3 : H.subgroupOf (nz H) ≤ R := h1.le_sylow_of_normal R
      intro x hx
      exact ⟨⟨x, hHN hx⟩, h3 (Subgroup.mem_subgroupOf.mpr hx), rfl⟩
    have hR1 : R' ≠ ⊥ := fun h ↦ hH1 (le_bot_iff.mp (h ▸ hHR))
    have key : ∀ C : Subgroup G, C ≠ ⊥ → C ≤ R' → nz R' ≤ nz C → PNil p (nz C) := by
      intro C hC1 hC2 hC3
      by_contra hcon
      have h1 := hmax (show C ∈ S from ⟨hC1, hRp.to_le hC2, hcon⟩)
      -- compare the orders of Sylow subgroups
      have h2 : Nat.card R' = p ^ (Nat.card (nz H)).factorization p := by
        rw [hR', Subgroup.card_map_of_injective (nz H).subtype_injective]
        exact R.card_eq_multiplicity
      have h3 : R' < (T : Subgroup G) ⊓ nz C := by
        refine lt_of_le_of_ne (le_inf hT (Subgroup.le_normalizer.trans hC3)) fun h ↦ hgR ?_
        rw [h]
        exact ⟨hgT, hC3 hgN⟩
      have h4 : IsPGroup p ((T : Subgroup G) ⊓ nz C : Subgroup G) := T.isPGroup.to_le inf_le_left
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp h4
      have h5 : Nat.card R' < Nat.card ((T : Subgroup G) ⊓ nz C : Subgroup G) :=
        Set.Finite.card_lt_card (Set.toFinite _) (SetLike.coe_ssubset_coe.mpr h3)
      rw [h2, hm] at h5
      have h6 := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp h5
      have h7 : p ^ m ∣ Nat.card (nz C) := by
        rw [← hm]; exact Subgroup.card_dvd_of_le inf_le_right
      have h8 := (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h7
      have h9 := h1 (by simp only; omega)
      simp only at h9
      omega
    apply hH3
    rw [← pnil_top_subtype]
    refine hIH (nz H) (lt_of_le_of_ne (Subgroup.card_le_card_group _) fun h ↦
      hne (Subgroup.eq_top_of_card_eq _ h)) R ⟨?_, ?_⟩
    · apply pnil_nz_subtype
      rw [map_ZZ _ (nz H).subtype_injective]
      exact key _ (ZZ_ne_bot hRp hR1) (ZZ_le _) (nz_le_ZZ _)
    · apply pnil_nz_subtype
      rw [map_JJ _ (nz H).subtype_injective]
      exact key _ (JJ_ne_bot hR1) (JJ_le _) (nz_le_JJ _)

end PNilp

/-! ## The normal p-core in a minimal counterexample -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/- A minimal counterexample to Thompson's theorem. -/
structure Cex (P : Sylow p G) : Prop where
  ih : IH.{u} p (Nat.card G)
  hyp : Hyp P
  not : ¬ PNil p (⊤ : Subgroup G)

/- The largest normal `p`-subgroup. -/
abbrev OO (P : Sylow p G) : Subgroup G := (P : Subgroup G).normalCore

variable {P : Sylow p G}

omit [Finite G] hp in
lemma le_OO {H : Subgroup G} [hn : H.Normal] (hH : IsPGroup p H) : H ≤ OO P :=
  Subgroup.normal_le_normalCore.mpr (hH.le_sylow_of_normal P)

omit [Finite G] hp in
lemma OO_le : OO P ≤ P := Subgroup.normalCore_le _

omit [Finite G] hp in
lemma OO_isPGroup : IsPGroup p (OO P) := P.isPGroup.to_le OO_le

lemma Cex.OO_ne_bot (C : Cex P) : OO P ≠ ⊥ := by
  obtain ⟨H, h1, h2, h3⟩ := exists_normal C.ih C.hyp C.not
  intro h
  exact h1 (le_bot_iff.mp (h ▸ le_OO h2))

omit hp in
lemma Cex.pnil_of_ne (C : Cex P) {Y : Subgroup G} (hPY : (P : Subgroup G) ≤ Y) (hY : Y ≠ ⊤) :
    PNil p Y := pnil_of_lt C.ih C.hyp hPY hY

/- The quotient by the largest normal `p`-subgroup is `p`-nilpotent. -/
lemma Cex.pnil_quotient (C : Cex P) : PNil p (⊤ : Subgroup (G ⧸ OO P)) := by
  by_cases hd : p ∣ Nat.card (G ⧸ OO P)
  swap
  · intro a _ b _ _ _
    exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard _)
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hd)
  set f := QuotientGroup.mk' (OO P) with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  let Pq : Sylow p (G ⧸ OO P) := P.mapSurjective hsurj
  have hPq : (Pq : Subgroup (G ⧸ OO P)) = (P : Subgroup G).map f := rfl
  have hPq1 : (Pq : Subgroup (G ⧸ OO P)) ≠ ⊥ := Pq.ne_bot_of_dvd_card hd
  have hker : f.ker = OO P := QuotientGroup.ker_mk' _
  have hcard : Nat.card (G ⧸ OO P) < Nat.card G := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (OO P)
    have h2 : 1 < Nat.card (OO P) := Subgroup.one_lt_card_iff_ne_bot _ |>.mpr C.OO_ne_bot
    have h3 : 0 < Nat.card (G ⧸ OO P) := Nat.card_pos
    rw [h1]
    nlinarith
  have key : ∀ K : Subgroup (G ⧸ OO P), K ≠ ⊥ → K ≤ Pq →
      nz (Pq : Subgroup (G ⧸ OO P)) ≤ nz K → PNil p (nz K) := by
    intro K hK1 hK2 hK3
    apply pnil_of_comap f hsurj
    -- the preimage of `K`
    have hKP : K.comap f ≤ P := by
      intro x hx
      have h1 : f x ∈ (P : Subgroup G).map f := hK2 hx
      obtain ⟨y, hy, hxy⟩ := h1
      have h2 : y⁻¹ * x ∈ OO P := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
      have : x = y * (y⁻¹ * x) := by group
      rw [this]
      exact mul_mem hy (OO_le h2)
    have h1 : (nz K).comap f ≤ nz (K.comap f) := by
      intro x hx
      refine mem_nz_of_conj fun y hy ↦ ?_
      change f (x * y * x⁻¹) ∈ K
      rw [map_mul, map_mul, map_inv]
      exact nz_conj hx hy
    refine (C.pnil_of_ne ?_ ?_).mono h1
    · intro x hx
      refine h1 (hK3 (Subgroup.le_normalizer ?_))
      exact ⟨x, hx, rfl⟩
    · intro h2
      have h3 : (K.comap f).Normal := Subgroup.normalizer_eq_top_iff.mp h2
      have h4 : K.comap f ≤ OO P := le_OO (P.isPGroup.to_le hKP)
      apply hK1
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      have h5 : x ∈ OO P := h4 hy
      rw [← hker] at h5
      exact h5
  exact C.ih (G ⧸ OO P) hcard Pq ⟨key _ (ZZ_ne_bot Pq.isPGroup hPq1) (ZZ_le _) (nz_le_ZZ _),
    key _ (JJ_ne_bot hPq1) (JJ_le _) (nz_le_JJ _)⟩

omit [Finite G] in
lemma relIndex_dvd_index_of_normal_right [Finite G] (H R : Subgroup G) [R.Normal] :
    H.relIndex R ∣ H.index := by
  have h1 : H.relIndex (R ⊔ H) = H.relIndex R := by
    have e1 := Subgroup.relIndex_mul_card H (R ⊔ H)
    have e2 := Subgroup.relIndex_mul_card R (R ⊔ H)
    have e3 := Subgroup.relIndex_mul_card R H
    have e4 := Subgroup.relIndex_mul_card H R
    rw [inf_eq_left.mpr le_sup_right] at e1
    rw [inf_eq_left.mpr le_sup_left, Subgroup.relIndex_sup_left] at e2
    rw [inf_comm] at e3
    have h2 : 0 < Nat.card (H ⊓ R : Subgroup G) := Nat.card_pos
    have h3 : 0 < R.relIndex H := by
      rcases Nat.eq_zero_or_pos (R.relIndex H) with h | h
      · rw [h, zero_mul] at e3
        exact absurd e3.symm Nat.card_pos.ne'
      · exact h
    have h4 : H.relIndex (R ⊔ H) * (R.relIndex H * Nat.card (H ⊓ R : Subgroup G)) =
        H.relIndex R * (R.relIndex H * Nat.card (H ⊓ R : Subgroup G)) := by
      rw [e3, e1, ← e2, ← e4, ← e3]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h3 h2) h4
  rw [← h1]
  exact Subgroup.relIndex_dvd_index_of_le le_sup_right

/- A subgroup that contains a normal subgroup `R` with `P ⊓ R` larger than `OO P`, the Sylow
subgroup and the centralizer of `OO P` is everything. -/
lemma Cex.eq_top (C : Cex P) {R X : Subgroup G} [R.Normal] (hR : OO P < (P : Subgroup G) ⊓ R)
    (hRX : R ≤ X) (hPX : (P : Subgroup G) ≤ X)
    (hcX : Subgroup.centralizer (OO P : Set G) ≤ X) : X = ⊤ := by
  set N := nz ((P : Subgroup G) ⊓ R) with hN
  have hPN : (P : Subgroup G) ≤ N := by
    intro x hx
    refine mem_nz_of_conj fun y hy ↦ ⟨?_, ?_⟩
    · exact (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem hx hy.1)
        ((P : Subgroup G).inv_mem hx)
    · exact ‹R.Normal›.conj_mem y hy.2 x
  have hNtop : N ≠ ⊤ := by
    intro h
    have h1 : ((P : Subgroup G) ⊓ R).Normal := Subgroup.normalizer_eq_top_iff.mp h
    exact hR.not_ge (le_OO (P.isPGroup.to_le inf_le_left))
  have hNil := C.pnil_of_ne hPN hNtop
  -- elements of order prime to `p` centralize `OO P`
  have h1 : N ≤ X := by
    refine le_of_sylow_le P hPN hPX fun g hg hgp ↦ hcX ?_
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    exact (hNil.commute OO_isPGroup (OO_le.trans hPN)
      (fun x _ d hd ↦ (Subgroup.normalCore_normal (P : Subgroup G)).conj_mem d hd x)
      hg hgp hd).symm
  -- Frattini
  have h2 : N ⊔ R = ⊤ := by
    have h3 : IsPGroup p (((P : Subgroup G) ⊓ R).subgroupOf R) :=
      (P.isPGroup.to_le inf_le_left).comap_of_injective _ (Subgroup.subtype_injective _)
    have hidx : ¬ p ∣ (((P : Subgroup G) ⊓ R).subgroupOf R).index := by
      have h4 : (((P : Subgroup G) ⊓ R).subgroupOf R).index = (P : Subgroup G).relIndex R := by
        rw [← Subgroup.inf_relIndex_right]; rfl
      rw [h4]
      intro h5
      exact P.not_dvd_index (h5.trans (relIndex_dvd_index_of_normal_right _ _))
    let PR : Sylow p R := h3.toSylow hidx
    have h4 := Sylow.normalizer_sup_eq_top PR
    have h5 : ((PR : Subgroup R).map R.subtype) = (P : Subgroup G) ⊓ R := by
      change (((P : Subgroup G) ⊓ R).subgroupOf R).map R.subtype = _
      exact Subgroup.map_subgroupOf_eq_of_le inf_le_right
    rw [h5] at h4
    exact h4
  rw [eq_top_iff, ← h2]
  exact sup_le h1 hRX

end PNilp

/-! ## Centralizers in the p-core -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] {P : Sylow p G}

omit [Finite G] in
lemma mem_cent {K : Subgroup G} {g : G} :
    g ∈ Subgroup.centralizer (K : Set G) ↔ ∀ h ∈ K, h * g = g * h := by
  rw [Subgroup.mem_centralizer_iff]; rfl

omit hp in
lemma Cex.ZZ_not_central (C : Cex P) (h : Subgroup.centralizer (ZZ (P : Subgroup G) : Set G) = ⊤) :
    False := by
  apply C.not
  have h1 : nz (ZZ (P : Subgroup G)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    refine mem_nz_of_conj fun z hz ↦ ?_
    have h2 : g ∈ Subgroup.centralizer (ZZ (P : Subgroup G) : Set G) := by rw [h]; exact mem_top g
    rw [← mem_cent.mp h2 z hz, mul_inv_cancel_right]
    exact hz
  rw [← h1]
  exact C.hyp.1

/- The centre of `P` lies in the largest normal `p`-subgroup. -/
lemma Cex.ZZ_le_OO (C : Cex P) : ZZ (P : Subgroup G) ≤ OO P := by
  by_contra hcon
  set D := OO P with hD
  let CD : Subgroup G := Subgroup.centralizer (D : Set G)
  have hCDn : CD.Normal := Subgroup.normal_centralizer
  let R : Subgroup G := D ⊔ CD
  have hZC : ZZ (P : Subgroup G) ≤ CD := by
    intro z hz
    exact mem_cent.mpr fun d hd ↦ (mem_ZZ.mp hz).2 d (OO_le hd)
  have hlt : D < (P : Subgroup G) ⊓ R := by
    refine lt_of_le_of_ne (le_inf OO_le le_sup_left) fun h ↦ hcon ?_
    rw [h]
    exact le_inf (ZZ_le _) (hZC.trans le_sup_right)
  have h1 : (P : Subgroup G) ⊔ CD = ⊤ :=
    C.eq_top hlt (sup_le (OO_le.trans le_sup_left) le_sup_right) le_sup_left le_sup_right
  -- elements of order prime to `p` centralize `D`
  have h2 : ∀ g : G, p.Coprime (orderOf g) → g ∈ CD := by
    intro g hg
    have h3 : g ∈ (P : Subgroup G) ⊔ CD := by rw [h1]; exact mem_top g
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at h3
    obtain ⟨x, hx, c, hc, rfl⟩ := h3
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
    have hk' : x ^ p ^ k = 1 := congrArg Subtype.val hk
    have h4 : (QuotientGroup.mk' CD (x * c)) ^ p ^ k = 1 := by
      have h5 : QuotientGroup.mk' CD c = 1 := by
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hc
      rw [map_mul, h5, mul_one, ← map_pow, hk', map_one]
    have h6 := eq_one_of_coprime_of_pow
      (Nat.Coprime.coprime_dvd_right (orderOf_map_dvd (QuotientGroup.mk' CD) _) hg) h4
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h6
    exact h6
  exact C.not (pnil_of_centralize C.pnil_quotient fun g hg d hd ↦
    (mem_cent.mp (h2 g hg) d hd).symm)

/- The abelian normal subgroup on which everything acts. -/
abbrev VV (P : Sylow p G) : Subgroup G := ZZ (OO P)

omit hp [Finite G] in
lemma VV_normal : (VV P).Normal := by
  have h1 : nz (VV P) = ⊤ := by
    rw [eq_top_iff]
    exact le_trans (Subgroup.normalizer_eq_top_iff.mpr
      (Subgroup.normalCore_normal (P : Subgroup G))).ge
      (nz_le_ZZ (OO P))
  exact Subgroup.normalizer_eq_top_iff.mp h1

omit [Finite G] hp in
lemma VV_comm {a b : G} (ha : a ∈ VV P) (hb : b ∈ VV P) : a * b = b * a :=
  (mem_ZZ.mp hb).2 a (ZZ_le _ ha)

lemma Cex.ZZ_le_VV (C : Cex P) : ZZ (P : Subgroup G) ≤ VV P := by
  intro z hz
  exact mem_ZZ.mpr ⟨C.ZZ_le_OO hz, fun d hd ↦ (mem_ZZ.mp hz).2 d (OO_le hd)⟩

omit hp [Finite G] in
lemma OO_le_cent : OO P ≤ Subgroup.centralizer (VV P : Set G) := by
  intro d hd
  exact mem_cent.mpr fun v hv ↦ ((mem_ZZ.mp hv).2 d hd).symm

omit hp [Finite G] in
lemma cent_OO_le : Subgroup.centralizer (OO P : Set G) ≤ Subgroup.centralizer (VV P : Set G) := by
  intro g hg
  exact mem_cent.mpr fun v hv ↦ mem_cent.mp hg v (ZZ_le _ hv)

/- A normal subgroup `R` that contains the centralizer of `VV P` and centralizes the centre of `P`
meets `P` in `OO P`. -/
lemma Cex.inf_le (C : Cex P) {R : Subgroup G} [R.Normal] (hR : OO P ≤ R)
    (hRZ : R ≤ Subgroup.centralizer (ZZ (P : Subgroup G) : Set G)) :
    (P : Subgroup G) ⊓ R ≤ OO P := by
  by_contra hcon
  have hlt : OO P < (P : Subgroup G) ⊓ R :=
    lt_of_le_of_ne (le_inf OO_le hR) fun h ↦ hcon h.ge
  refine C.ZZ_not_central (C.eq_top hlt hRZ ?_ ?_)
  · intro x hx
    exact mem_cent.mpr fun z hz ↦ ((mem_ZZ.mp hz).2 x hx).symm
  · intro g hg
    exact mem_cent.mpr fun z hz ↦ mem_cent.mp hg z (C.ZZ_le_OO hz)

lemma Cex.inf_cent (C : Cex P) :
    (P : Subgroup G) ⊓ Subgroup.centralizer (VV P : Set G) ≤ OO P := by
  have h1 : (VV P).Normal := VV_normal
  have h2 : (Subgroup.centralizer (VV P : Set G)).Normal := Subgroup.normal_centralizer
  refine C.inf_le OO_le_cent fun g hg ↦ ?_
  exact mem_cent.mpr fun z hz ↦ mem_cent.mp hg z (C.ZZ_le_VV hz)

omit hp in
/- Some abelian subgroup of maximal order does not lie in the largest normal `p`-subgroup. -/
lemma Cex.exists_maxAb (C : Cex P) : ∃ A, IsMaxAbelian (P : Subgroup G) A ∧ ¬ A ≤ OO P := by
  by_contra hcon
  push Not at hcon
  have h2 := thompson_eq_of_forall_le OO_le hcon
  apply C.not
  have h3 : nz (JJ (P : Subgroup G)) = ⊤ := by
    rw [eq_top_iff, ← h2]
    exact le_trans (Subgroup.normalizer_eq_top_iff.mpr
      (Subgroup.normalCore_normal (P : Subgroup G))).ge
      (nz_le_JJ (OO P))
  rw [← h3]
  exact C.hyp.2

end PNilp

/-! ## Replacement of abelian subgroups -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- A subgroup of a finite p-group contained in its relative commutator is trivial. -/
public lemma eq_bot_of_le_commutator {P : Subgroup G} (hP : IsPGroup p P)
    {M : Subgroup G} (hM : M ≤ P)
    (h : M ≤ ⁅M, P⁆) : M = ⊥ := by
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have h1 : ∀ n, M.subgroupOf P ≤ Subgroup.lowerCentralSeries (⊤ : Subgroup P) n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      have h2 : M.subgroupOf P ≤ ⁅M.subgroupOf P, (⊤ : Subgroup P)⁆ := by
        have h3 : (⁅M.subgroupOf P, (⊤ : Subgroup P)⁆).map P.subtype = ⁅M, P⁆ := by
          rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hM,
            ← MonoidHom.range_eq_map,
            Subgroup.range_subtype]
        intro x hx
        have h4 : (x : G) ∈ (⁅M.subgroupOf P, (⊤ : Subgroup P)⁆).map P.subtype := by
          rw [h3]; exact h (Subgroup.mem_subgroupOf.mp hx)
        obtain ⟨y, hy, hxy⟩ := h4
        exact Subtype.ext hxy ▸ hy
      exact h2.trans (Subgroup.commutator_mono ih le_rfl)
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have h2 := h1 n
  rw [hn, le_bot_iff, Subgroup.subgroupOf_eq_bot] at h2
  exact h2.eq_bot_of_le hM

/-- Thompson replacement: if some abelian subgroup of largest order in a finite `p`-group `P` does
not centralize an abelian normal subgroup `V`, there is such a subgroup `A` with
`v * (a * v * a⁻¹)⁻¹ ∈ A` for all `v ∈ V`, `a ∈ A`. -/
public theorem exists_quadratic {P V : Subgroup G} (hP : IsPGroup p P) (hVP : V ≤ P)
    (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) (hVn : ∀ g ∈ P, ∀ v ∈ V, g * v * g⁻¹ ∈ V)
    (hex : ∃ A, IsMaxAbelian P A ∧ ¬ A ≤ Subgroup.centralizer (V : Set G)) :
    ∃ A, IsMaxAbelian P A ∧ ¬ A ≤ Subgroup.centralizer (V : Set G) ∧
      ∀ v ∈ V, ∀ a ∈ A, v * (a * v * a⁻¹)⁻¹ ∈ A := by
  let S : Set (Subgroup G) := {A | IsMaxAbelian P A ∧ ¬ A ≤ Subgroup.centralizer (V : Set G)}
  obtain ⟨A, ⟨hA1, hA2⟩, hmax⟩ := (Set.toFinite S).exists_maximalFor
    (fun A : Subgroup G ↦ Nat.card (A ⊓ V : Subgroup G)) S hex
  refine ⟨A, hA1, hA2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, a₀, ha₀, hc₀⟩ := hcon
  -- the action of `A` on `V`
  have hact : ∀ a ∈ A, ∀ v ∈ V, a * v * a⁻¹ ∈ V := fun a ha v hv ↦ hVn a (hA1.le ha) v hv
  let q : G → G := fun a ↦ v₀ * (a * v₀ * a⁻¹)⁻¹
  have hqV : ∀ a ∈ A, q a ∈ V := fun a ha ↦ mul_mem hv₀ (inv_mem (hact a ha v₀ hv₀))
  let M : Subgroup G := Subgroup.closure (q '' (A : Set G))
  have hMV : M ≤ V := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hqV a ha
  have hqM : ∀ a ∈ A, q a ∈ M := fun a ha ↦ Subgroup.subset_closure ⟨a, ha, rfl⟩
  let C : Subgroup G := A ⊓ Subgroup.centralizer (M : Set G)
  have hCc : ∀ c ∈ C, ∀ m ∈ M, m * c = c * m := fun c hc m hm ↦ mem_cent.mp hc.2 m hm
  have hAMC : ∀ x ∈ M, x ∈ A → x ∈ C := fun x hxM hxA ↦
    ⟨hxA, mem_cent.mpr fun m hm ↦ hVc m (hMV hm) x (hMV hxM)⟩
  -- the crucial step
  have hinj : ∀ a ∈ A, ∀ b ∈ A, (q a)⁻¹ * q b ∈ A → a⁻¹ * b ∈ C := by
    intro a ha b hb hab
    refine Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem ha) hb, ?_⟩
    have hle : M ≤ Subgroup.centralizer {a⁻¹ * b} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      -- `u = (a v₀⁻¹ a⁻¹)⁻¹ (b v₀⁻¹ b⁻¹)` is fixed by `c`
      have e1 : (q a)⁻¹ * q b = a * v₀ * a⁻¹ * (b * v₀ * b⁻¹)⁻¹ := by
        change (v₀ * (a * v₀ * a⁻¹)⁻¹)⁻¹ * (v₀ * (b * v₀ * b⁻¹)⁻¹) = _
        group
      have h1 := (maxAb_comm hA1) c hc _ hab
      rw [e1] at h1
      have hcomm : ∀ x ∈ A, ∀ y ∈ A, ∀ v, x * (y * v * y⁻¹) * x⁻¹ = y * (x * v * x⁻¹) * y⁻¹ := by
        intro x hx y hy v
        have h2 := (maxAb_comm hA1) x hx y hy
        calc x * (y * v * y⁻¹) * x⁻¹ = (x * y) * v * (x * y)⁻¹ := by group
          _ = (y * x) * v * (y * x)⁻¹ := by rw [h2]
          _ = _ := by group
      set α := a * v₀ * a⁻¹ with hα
      set β := b * v₀ * b⁻¹ with hβ
      have hαV : α ∈ V := hact a ha _ hv₀
      have hβV : β ∈ V := hact b hb _ hv₀
      have hcα : c * α * c⁻¹ ∈ V := hact c hc _ hαV
      have hcβ : c * β * c⁻¹ ∈ V := hact c hc _ hβV
      -- `c α c⁻¹ (c β c⁻¹)⁻¹ = α β⁻¹`
      have h3 : c * α * c⁻¹ * (c * β * c⁻¹)⁻¹ = α * β⁻¹ := by
        have : c * α * c⁻¹ * (c * β * c⁻¹)⁻¹ = c * (α * β⁻¹) * c⁻¹ := by group
        rw [this, h1]; group
      -- hence `α (c α c⁻¹)⁻¹ = β (c β c⁻¹)⁻¹`
      have h4 : α * (c * α * c⁻¹)⁻¹ = β * (c * β * c⁻¹)⁻¹ := by
        have h5 : c * α * c⁻¹ = α * β⁻¹ * (c * β * c⁻¹) := by rw [← h3]; group
        have h6 : β⁻¹ * (c * β * c⁻¹) ∈ V := mul_mem (inv_mem hβV) hcβ
        rw [h5]
        have h7 : α * (α * β⁻¹ * (c * β * c⁻¹))⁻¹ = α * (β⁻¹ * (c * β * c⁻¹))⁻¹ * α⁻¹ := by group
        rw [h7, hVc α hαV _ (inv_mem h6)]
        group
        have h8 := hVc (c * β⁻¹ * c⁻¹) (by
          have : c * β⁻¹ * c⁻¹ = (c * β * c⁻¹)⁻¹ := by group
          rw [this]; exact inv_mem hcβ) β hβV
        calc c * β ^ (-1 : ℤ) * c ^ (-1 : ℤ) * β = c * β⁻¹ * c⁻¹ * β := by group
          _ = β * (c * β⁻¹ * c⁻¹) := h8
          _ = _ := by group
      -- both sides are conjugates of `q c`
      have h9 : a * q c * a⁻¹ = α * (c * α * c⁻¹)⁻¹ := by
        rw [hα, hcomm c hc a ha v₀]
        change a * (v₀ * (c * v₀ * c⁻¹)⁻¹) * a⁻¹ = _
        group
      have h10 : b * q c * b⁻¹ = β * (c * β * c⁻¹)⁻¹ := by
        rw [hβ, hcomm c hc b hb v₀]
        change b * (v₀ * (c * v₀ * c⁻¹)⁻¹) * b⁻¹ = _
        group
      have h11 : a * q c * a⁻¹ = b * q c * b⁻¹ := by rw [h9, h10, h4]
      calc a⁻¹ * b * q c = a⁻¹ * (b * q c * b⁻¹) * b := by group
        _ = a⁻¹ * (a * q c * a⁻¹) * b := by rw [h11]
        _ = q c * (a⁻¹ * b) := by group
    rw [mem_cent]
    intro m hm
    exact (Subgroup.mem_centralizer_iff.mp (hle hm) _ rfl).symm
  -- orders
  have hrel : C.relIndex A ≤ A.relIndex M := by
    change Nat.card (A ⧸ C.subgroupOf A) ≤ Nat.card (M ⧸ A.subgroupOf M)
    refine Nat.card_le_card_of_injective (fun x ↦ QuotientGroup.mk
      (⟨q (Quotient.out x : A), hqM _ (Quotient.out x : A).2⟩ : M)) ?_
    intro x y hxy
    have h1 := QuotientGroup.eq.mp hxy
    rw [Subgroup.mem_subgroupOf] at h1
    have h2 := hinj _ (Quotient.out x : A).2 _ (Quotient.out y : A).2 h1
    have h3 : (Quotient.out x : A)⁻¹ * (Quotient.out y : A) ∈ C.subgroupOf A :=
      Subgroup.mem_subgroupOf.mpr h2
    have h4 := QuotientGroup.eq.mpr h3
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h4
  have hCA : C ≤ A := inf_le_left
  have hcard : Nat.card A ≤ Nat.card (M ⊔ C : Subgroup G) := by
    have e1 := Subgroup.relIndex_mul_card C A
    have e2 := Subgroup.relIndex_mul_card C (M ⊔ C)
    rw [inf_eq_left.mpr hCA] at e1
    rw [inf_eq_left.mpr le_sup_right] at e2
    have e3 : A.relIndex M = C.relIndex M := by
      rw [← Subgroup.inf_relIndex_right A M, ← Subgroup.inf_relIndex_right C M]
      congr 1
      ext x
      exact ⟨fun h ↦ ⟨hAMC x h.2 h.1, h.2⟩, fun h ↦ ⟨hCA h.1, h.2⟩⟩
    have e4 : C.relIndex M ≤ C.relIndex (M ⊔ C) :=
      Subgroup.relIndex_le_of_le_right le_sup_left (by
        intro h
        rw [h, zero_mul] at e2
        exact Nat.card_pos.ne e2)
    rw [← e1, ← e2]
    exact Nat.mul_le_mul_right _ (hrel.trans (e3.le.trans e4))
  -- The replacement subgroup.
  have hMM : M ≤ Subgroup.centralizer (M : Set G) := fun m hm ↦
    mem_cent.mpr fun x hx ↦ hVc x (hMV hx) m (hMV hm)
  have hCM : C ≤ Subgroup.centralizer (M : Set G) := inf_le_right
  have hCC : C ≤ Subgroup.centralizer (C : Set G) := fun m hm ↦
    mem_cent.mpr fun x hx ↦ (maxAb_comm hA1) x (hCA hx) m (hCA hm)
  have hMC : M ≤ Subgroup.centralizer (C : Set G) := fun m hm ↦
    mem_cent.mpr fun c hc ↦ (hCc c hc m hm).symm
  have hswap : ∀ {X Y : Subgroup G}, X ≤ Subgroup.centralizer (Y : Set G) →
      Y ≤ Subgroup.centralizer (X : Set G) := fun h y hy ↦
    mem_cent.mpr fun x hx ↦ (mem_cent.mp (h hx) y hy).symm
  have hself : M ⊔ C ≤ Subgroup.centralizer ((M ⊔ C : Subgroup G) : Set G) :=
    sup_le (hswap (sup_le hMM hCM)) (hswap (sup_le hMC hCC))
  have hnew : IsMaxAbelian P (M ⊔ C) :=
    { le := sup_le (hMV.trans hVP) (hCA.trans hA1.le)
      le_centralizer := hself
      card_le := fun B hB hB' ↦ (hA1.card_le B hB hB').trans hcard }
  have hinter : Nat.card (A ⊓ V : Subgroup G) < Nat.card ((M ⊔ C) ⊓ V : Subgroup G) := by
    have h1 : A ⊓ V < (M ⊔ C) ⊓ V := by
      refine lt_of_le_of_ne (le_inf ?_ inf_le_right) fun h ↦ hc₀ ?_
      · intro x hx
        exact Subgroup.mem_sup_right (Subgroup.mem_inf.mpr ⟨hx.1, mem_cent.mpr fun m hm ↦
          hVc m (hMV hm) x hx.2⟩)
      · have h2 : q a₀ ∈ (M ⊔ C) ⊓ V :=
          ⟨Subgroup.mem_sup_left (hqM a₀ ha₀), hqV a₀ ha₀⟩
        rw [← h] at h2
        exact h2.1
    exact Set.Finite.card_lt_card (Set.toFinite _) (SetLike.coe_ssubset_coe.mpr h1)
  have hcentV : M ⊔ C ≤ Subgroup.centralizer (V : Set G) := by
    by_contra h
    have h1 := hmax (show M ⊔ C ∈ S from ⟨hnew, h⟩) hinter.le
    exact absurd h1 (by simp only; omega)
  -- hence `V ≤ M ⊔ C`
  have hVMC : V ≤ M ⊔ C := by
    have hVV : V ≤ Subgroup.centralizer (V : Set G) := fun v hv ↦
      mem_cent.mpr fun x hx ↦ hVc x hx v hv
    have h1 : (M ⊔ C) ⊔ V ≤ Subgroup.centralizer (((M ⊔ C) ⊔ V : Subgroup G) : Set G) :=
      sup_le (hswap (sup_le hself (hswap hcentV))) (hswap (sup_le hcentV hVV))
    have h2 := hnew.card_le ((M ⊔ C) ⊔ V) (sup_le hnew.le hVP) h1
    have h3 : M ⊔ C = (M ⊔ C) ⊔ V := Subgroup.eq_of_le_of_card_ge le_sup_left h2
    rw [h3]
    exact le_sup_right
  -- products
  have hprod : ∀ x ∈ M ⊔ C, ∃ m ∈ M, ∃ c ∈ C, x = m * c := by
    let K : Subgroup G :=
      { carrier := {x | ∃ m ∈ M, ∃ c ∈ C, x = m * c}
        mul_mem' := by
          rintro _ _ ⟨m, hm, c, hc, rfl⟩ ⟨m', hm', c', hc', rfl⟩
          refine ⟨m * m', M.mul_mem hm hm', c * c', C.mul_mem hc hc', ?_⟩
          have := hCc c hc m' hm'
          calc m * c * (m' * c') = m * (c * m') * c' := by group
            _ = m * (m' * c) * c' := by rw [this]
            _ = _ := by group
        one_mem' := ⟨1, M.one_mem, 1, C.one_mem, by group⟩
        inv_mem' := by
          rintro _ ⟨m, hm, c, hc, rfl⟩
          refine ⟨m⁻¹, M.inv_mem hm, c⁻¹, C.inv_mem hc, ?_⟩
          rw [mul_inv_rev]
          exact (hCc c⁻¹ (C.inv_mem hc) m⁻¹ (M.inv_mem hm)).symm }
    have hK : M ⊔ C ≤ K := sup_le (fun m hm ↦ ⟨m, hm, 1, C.one_mem, by group⟩)
      (fun c hc ↦ ⟨1, M.one_mem, c, hc, by group⟩)
    exact fun x hx ↦ hK hx
  obtain ⟨m, hm, c, hc, hv⟩ := hprod v₀ (hVMC hv₀)
  have hMcomm : M ≤ ⁅M, P⁆ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    have h1 : q a = ⁅m, a⁆ := by
      change v₀ * (a * v₀ * a⁻¹)⁻¹ = _
      have h2 := (maxAb_comm hA1) a ha c (hCA hc)
      rw [hv, commutatorElement_def]
      calc m * c * (a * (m * c) * a⁻¹)⁻¹ = m * c * (a * c⁻¹) * m⁻¹ * a⁻¹ := by group
        _ = m * (c * a) * c⁻¹ * m⁻¹ * a⁻¹ := by group
        _ = m * (a * c) * c⁻¹ * m⁻¹ * a⁻¹ := by rw [h2]
        _ = _ := by group
    rw [SetLike.mem_coe, h1]
    exact Subgroup.commutator_mem_commutator hm (hA1.le ha)
  have hMbot := eq_bot_of_le_commutator hP (hMV.trans hVP) hMcomm
  apply hc₀
  have h1 : q a₀ ∈ M := hqM a₀ ha₀
  rw [hMbot, Subgroup.mem_bot] at h1
  change q a₀ ∈ A
  rw [h1]
  exact A.one_mem

end PNilp

/-! ## Invariant Sylow subgroups -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

/- A subgroup that contains all elements of prime power order is everything. -/
lemma eq_top_of_prime_power {H : Type*} [Group H] [Finite H] {C : Subgroup H}
    (hC : ∀ q : ℕ, q.Prime → ∀ x : H, (∃ j : ℕ, x ^ q ^ j = 1) → x ∈ C) : C = ⊤ := by
  rw [← Subgroup.index_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ : Nonempty (Sylow q H) := inferInstance
  refine Q.not_dvd_index (hqd.trans (Subgroup.index_dvd_of_le fun g hg ↦ hC q hq g ?_))
  obtain ⟨k, hk⟩ := Q.isPGroup ⟨g, hg⟩
  exact ⟨k, congrArg Subtype.val hk⟩

/- An element of order prime to `p` lies in every subgroup that contains the elements of prime
power order, for the primes different from `p`. -/
lemma mem_of_prime_power {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {C : Subgroup G} (hC : ∀ q : ℕ, q.Prime → q ≠ p → ∀ x : G, (∃ j : ℕ, x ^ q ^ j = 1) → x ∈ C)
    {g : G} (hg : p.Coprime (orderOf g)) : g ∈ C := by
  have h1 : C.subgroupOf (Subgroup.zpowers g) = ⊤ := by
    refine eq_top_of_prime_power fun q hq x hx ↦ ?_
    obtain ⟨j, hj⟩ := hx
    rw [Subgroup.mem_subgroupOf]
    by_cases hqp : q = p
    · subst hqp
      have h2 : q.Coprime (orderOf x) := by
        have h3 : orderOf (x : G) ∣ orderOf g := orderOf_dvd_of_mem_zpowers x.2
        rw [Subgroup.orderOf_coe] at h3
        exact Nat.Coprime.coprime_dvd_right h3 hg
      rw [eq_one_of_coprime_of_pow h2 hj]
      exact C.one_mem
    · exact hC q hq hqp x ⟨j, congrArg Subtype.val hj⟩
  exact Subgroup.subgroupOf_eq_top.mp h1 (Subgroup.mem_zpowers g)

/- A `p`-subgroup normalizes some Sylow `q`-subgroup, if the elements of order prime to `p` form
a normal subgroup. -/
lemma exists_invariant_sylow {H : Type*} [Group H] [Finite H] {p : ℕ} [hp : Fact p.Prime]
    (h : PNil p (⊤ : Subgroup H)) {P : Subgroup H} (hP : IsPGroup p P) {q : ℕ} [hq : Fact q.Prime]
    (hqp : q ≠ p) : ∃ Q : Sylow q H, P ≤ nz (Q : Subgroup H) := by
  set K := core p ⊤ h with hK
  have hQK : ∀ Q : Sylow q H, (Q : Subgroup H) ≤ K := by
    intro Q x hx
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨x, hx⟩
    have h1 : x ^ q ^ k = 1 := congrArg Subtype.val hk
    exact ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h1)
      (Nat.Coprime.pow_right k ((Nat.coprime_primes hp.out hq.out).mpr hqp.symm))⟩
  have hKp : p.Coprime (Nat.card K) := by
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 := x.2.2
    rw [Subgroup.orderOf_coe, hx] at h1
    exact hp.out.one_lt.ne' ((Nat.coprime_self p).mp h1)
  have htrans : MulAction.IsPretransitive K (Sylow q H) := by
    constructor
    intro Q₁ Q₂
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K (Q₁.subtype (hQK Q₁)) (Q₂.subtype (hQK Q₂))
    refine ⟨k, ?_⟩
    apply Sylow.subtype_injective (hP := (Sylow.smul_le (hQK Q₁) k)) (hQ := hQK Q₂)
    rw [← hk]
    exact (Sylow.smul_subtype (hQK Q₁) k).symm
  obtain ⟨Q₀⟩ : Nonempty (Sylow q H) := inferInstance
  have hcard : ¬ p ∣ Nat.card (Sylow q H) := by
    intro hd
    have h1 : (MulAction.stabilizer K Q₀).index = Nat.card (Sylow q H) :=
      MulAction.index_stabilizer_of_transitive K Q₀
    rw [← h1] at hd
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp hKp (hd.trans (Subgroup.index_dvd_card _))
  obtain ⟨Q, hQ⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q H) hcard
  exact ⟨Q, Subgroup.sylow_mem_fixedPoints_iff P |>.mp hQ⟩

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] {P : Sylow p G}

omit hp in
/- In a proper subgroup that contains `P`, elements of order prime to `p` centralize `OO P`. -/
lemma Cex.mem_cent_of_lt (C : Cex P) {Y : Subgroup G} (hPY : (P : Subgroup G) ≤ Y) (hY : Y ≠ ⊤)
    {g : G} (hg : g ∈ Y) (hgp : p.Coprime (orderOf g)) :
    g ∈ Subgroup.centralizer (OO P : Set G) :=
  mem_cent.mpr fun _d hd ↦ ((C.pnil_of_ne hPY hY).commute OO_isPGroup (OO_le.trans hPY)
    (fun x _ d hd ↦ (Subgroup.normalCore_normal (P : Subgroup G)).conj_mem d hd x) hg hgp hd).symm

/- The subgroup of elements of order prime to `p` modulo `OO P`. -/
def KK (C : Cex P) : Subgroup G := (core p ⊤ C.pnil_quotient).comap (QuotientGroup.mk' (OO P))

/- The commutators of elements of `KK` centralize `VV P`. -/
theorem Cex.commutator_mem (C : Cex P) {a b : G} (ha : a ∈ KK C) (hb : b ∈ KK C) :
    ⁅a, b⁆ ∈ Subgroup.centralizer (VV P : Set G) := by
  set f := QuotientGroup.mk' (OO P) with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hker : f.ker = OO P := QuotientGroup.ker_mk' _
  set K := core p ⊤ C.pnil_quotient with hK
  have hKn : K.Normal := ⟨fun n hn g ↦
    ⟨mem_top _, by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hn.2⟩⟩
  set P' := (P : Subgroup G).map f with hP'
  have hP'p : IsPGroup p P' := P.isPGroup.map _
  have hCDn : (Subgroup.centralizer (OO P : Set G)).Normal := Subgroup.normal_centralizer
  have hKP : ∀ x ∈ K, x ∈ P' → x = 1 := by
    intro x hx hx'
    obtain ⟨k, hk⟩ := hP'p ⟨x, hx'⟩
    exact eq_one_of_coprime_of_pow hx.2 (congrArg Subtype.val hk)
  -- subgroups of the quotient that contain the image of `P`
  have hcomap : ∀ M : Subgroup (G ⧸ OO P), P' ≤ M → M ≠ ⊤ → ∀ g : G, f g ∈ M →
      p.Coprime (orderOf g) → g ∈ Subgroup.centralizer (OO P : Set G) := by
    intro M hM hM' g hg hgp
    refine C.mem_cent_of_lt (Y := M.comap f) (fun x hx ↦ hM ⟨x, hx, rfl⟩) ?_ hg hgp
    intro h
    apply hM'
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have : x ∈ M.comap f := by rw [h]; exact mem_top x
    exact this
  -- one prime suffices
  obtain ⟨q, hq, hqp, Q, hQ1, hQ2⟩ : ∃ q : ℕ, ∃ _ : Fact q.Prime, ∃ _ : q ≠ p,
      ∃ Q : Sylow q (G ⧸ OO P), P' ≤ nz (Q : Subgroup (G ⧸ OO P)) ∧
        (Q : Subgroup (G ⧸ OO P)) ⊔ P' = ⊤ := by
    by_contra hcon
    push Not at hcon
    refine C.not (pnil_of_centralize C.pnil_quotient fun g hg d hd ↦ ?_)
    have h1 : g ∈ Subgroup.centralizer (OO P : Set G) := by
      refine mem_of_prime_power (fun q hq hqp x hx ↦ ?_) hg
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨Q, hQ⟩ := exists_invariant_sylow C.pnil_quotient hP'p hqp
      have hne := hcon q ⟨hq⟩ hqp Q hQ
      obtain ⟨j, hj⟩ := hx
      have h2 : IsPGroup q (Subgroup.zpowers (f x)) := by
        have h3 : (f x) ^ q ^ j = 1 := by rw [← map_pow, hj, map_one]
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one h3)
        exact IsPGroup.of_card (n := i) (by rw [Nat.card_zpowers, hi])
      obtain ⟨Q', hQ'⟩ := h2.exists_le_sylow
      obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (G ⧸ OO P) Q Q'
      obtain ⟨u₀, rfl⟩ := hsurj u
      have h4 : f x ∈ f u₀ • Q := by rw [hu]; exact hQ' (Subgroup.mem_zpowers _)
      rw [← SetLike.mem_coe, Sylow.coe_smul] at h4
      obtain ⟨w, hw, hwx⟩ := h4
      have h5 : f (u₀⁻¹ * x * u₀) = w := by
        have : f u₀ * w * (f u₀)⁻¹ = f x := hwx
        rw [map_mul, map_mul, map_inv, ← this]; group
      have h6 : p.Coprime (orderOf (u₀⁻¹ * x * u₀)) := by
        have e : u₀⁻¹ * x * u₀ = u₀⁻¹ * x * u₀⁻¹⁻¹ := by group
        rw [e, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
        exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hj)
          (Nat.Coprime.pow_right j ((Nat.coprime_primes hp.out hq).mpr hqp.symm))
      have h7 := hcomap _ le_sup_right hne (u₀⁻¹ * x * u₀)
        (by rw [h5]; exact Subgroup.mem_sup_left hw) h6
      have h8 := hCDn.conj_mem _ h7 u₀
      have h9 : u₀ * (u₀⁻¹ * x * u₀) * u₀⁻¹ = x := by group
      rwa [h9] at h8
    exact (mem_cent.mp h1 d hd).symm
  -- the elements of order prime to `p` of the quotient form a `q`-group
  have hsup : ∀ L : Subgroup (G ⧸ OO P), L.Normal → L ≤ K → L ⊔ P' = ⊤ → K ≤ L := by
    intro L hL hLK hLP x hx
    have h1 : x ∈ L ⊔ P' := by rw [hLP]; exact mem_top x
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at h1
    obtain ⟨u, hu, v, hv, rfl⟩ := h1
    have h2 : v ∈ K := by
      have : v = u⁻¹ * (u * v) := by group
      rw [this]
      exact mul_mem (inv_mem (hLK hu)) hx
    rw [hKP v h2 hv]
    simpa using hu
  have hQn : (Q : Subgroup (G ⧸ OO P)).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hQ2]
    exact sup_le Subgroup.le_normalizer hQ1
  have hQK : (Q : Subgroup (G ⧸ OO P)) ≤ K := by
    intro x hx
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨x, hx⟩
    have h1 : x ^ q ^ k = 1 := congrArg Subtype.val hk
    exact ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h1)
      (Nat.Coprime.pow_right k ((Nat.coprime_primes hp.out hq.out).mpr hqp.symm))⟩
  have hKq : IsPGroup q K := Q.isPGroup.to_le (hsup _ hQn hQK hQ2)
  -- the derived subgroup is smaller
  have hK1n : (⁅K, K⁆).Normal := Subgroup.commutator_normal K K
  have hK1 : ⁅K, K⁆ ≤ K := Subgroup.commutator_le_right K K
  have hne : ⁅K, K⁆ ⊔ P' ≠ ⊤ := by
    intro h
    have h1 : K = ⊥ := eq_bot_of_le_commutator hKq le_rfl (hsup _ hK1n hK1 h)
    apply C.not
    have h2 : ∀ g : G, p.Coprime (orderOf g) → g = 1 := by
      intro g hg
      have h3 : f g ∈ K := ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_map_dvd _ _) hg⟩
      rw [h1, Subgroup.mem_bot, ← MonoidHom.mem_ker, hker] at h3
      obtain ⟨k, hk⟩ := OO_isPGroup (P := P) ⟨g, h3⟩
      exact eq_one_of_coprime_of_pow hg (congrArg Subtype.val hk)
    intro x _ y _ hx hy
    rw [h2 x hx, h2 y hy, mul_one, orderOf_one]
    exact Nat.coprime_one_right p
  -- lift the commutator
  have hc : f ⁅a, b⁆ ∈ ⁅K, K⁆ := by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator ha hb
  obtain ⟨c, hc1, hc2, -⟩ := exists_lift f (hK1 hc).2
  have h1 := hcomap _ le_sup_right hne c (by rw [hc1]; exact Subgroup.mem_sup_left hc) hc2
  have h2 : c⁻¹ * ⁅a, b⁆ ∈ OO P := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hc1, inv_mul_cancel]
  have h3 : ⁅a, b⁆ = c * (c⁻¹ * ⁅a, b⁆) := by group
  rw [h3]
  exact mul_mem (cent_OO_le h1) (OO_le_cent h2)

end PNilp

/-! ## Quadratic actions in odd characteristic -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

/- The algebra behind quadratic action in odd characteristic. -/
lemma commute_of_quadratic {E : Type*} [Ring E] {X X' Y : E} {m : ℕ} (hm : m ≠ 0)
    (hX : X * X' = 1) (hn : (X - 1) * (X - 1) = 0)
    (h1 : Y * (X * Y * X') = X * Y * X' * Y) (h2 : Y * (X' * Y * X) = X' * Y * X * Y)
    (hY : Y ^ m = 1) (t2 : ∀ φ : E, (2 : ℕ) • φ = 0 → φ = 0) (tm : ∀ φ : E, m • φ = 0 → φ = 0) :
    X * Y = Y * X := by
  obtain ⟨n, hXn⟩ : ∃ n, X = 1 + n := ⟨X - 1, by abel⟩
  have hnn : n * n = 0 := by
    have : X - 1 = n := by rw [hXn]; abel
    rwa [this] at hn
  have hX' : X' = 1 - n := by
    have h3 : (1 - n) * X = 1 := by
      rw [hXn]
      have : (1 - n) * (1 + n) = 1 - n * n := by noncomm_ring
      rw [this, hnn, sub_zero]
    calc X' = (1 - n) * X * X' := by rw [h3, one_mul]
      _ = (1 - n) * (X * X') := by rw [mul_assoc]
      _ = 1 - n := by rw [hX, mul_one]
  set c := n * Y - Y * n with hc
  have e1 : X * Y * X' = Y + c - n * Y * n := by rw [hXn, hX', hc]; noncomm_ring
  have e2 : X' * Y * X = Y - c - n * Y * n := by rw [hXn, hX', hc]; noncomm_ring
  have hcY : Y * c = c * Y := by
    rw [e1] at h1
    rw [e2] at h2
    have h3 : (2 : ℕ) • (Y * c - c * Y) = 0 := by
      have h4 : Y * (Y + c - n * Y * n) - Y * (Y - c - n * Y * n) =
          (Y + c - n * Y * n) * Y - (Y - c - n * Y * n) * Y := by rw [h1, h2]
      have h5 : Y * (Y + c - n * Y * n) - Y * (Y - c - n * Y * n) = Y * c + Y * c := by
        noncomm_ring
      have h6 : (Y + c - n * Y * n) * Y - (Y - c - n * Y * n) * Y = c * Y + c * Y := by
        noncomm_ring
      rw [h5, h6] at h4
      rw [two_nsmul]
      calc Y * c - c * Y + (Y * c - c * Y) = (Y * c + Y * c) - (c * Y + c * Y) := by abel
        _ = 0 := by rw [h4, sub_self]
    exact sub_eq_zero.mp (t2 _ h3)
  have hpow : ∀ i : ℕ, n * Y ^ (i + 1) = Y ^ (i + 1) * n + (i + 1) • (Y ^ i * c) := by
    intro i
    induction i with
    | zero => rw [pow_zero, one_mul, zero_add, pow_one, one_smul, hc]; abel
    | succ i ih =>
      have hcY' : ∀ j : ℕ, c * Y ^ j = Y ^ j * c := fun j ↦
        ((show Commute c Y from hcY.symm).pow_right j).eq
      calc n * Y ^ (i + 1 + 1) = n * Y ^ (i + 1) * Y := by rw [pow_succ Y (i + 1), mul_assoc]
        _ = (Y ^ (i + 1) * n + (i + 1) • (Y ^ i * c)) * Y := by rw [ih]
        _ = Y ^ (i + 1) * (n * Y) + (i + 1) • (Y ^ i * (c * Y)) := by
          rw [add_mul, mul_assoc, smul_mul_assoc, mul_assoc]
        _ = Y ^ (i + 1) * (Y * n + c) + (i + 1) • (Y ^ i * (Y * c)) := by
          rw [← hcY]; congr 2; rw [hc]; abel
        _ = Y ^ (i + 1 + 1) * n + Y ^ (i + 1) * c + (i + 1) • (Y ^ (i + 1) * c) := by
          rw [mul_add, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ]
        _ = _ := by rw [add_smul (i + 1) 1, one_smul]; abel
  have hc0 : c = 0 := by
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have h3 := hpow i
    rw [hY, mul_one, one_mul] at h3
    have h4 : (i + 1) • (Y ^ i * c) = 0 := by
      have : n + (i + 1) • (Y ^ i * c) = n + 0 := by rw [add_zero]; exact h3.symm
      exact add_left_cancel this
    have h5 := tm _ h4
    calc c = Y ^ (i + 1) * c := by rw [hY, one_mul]
      _ = Y * (Y ^ i * c) := by rw [pow_succ', mul_assoc]
      _ = 0 := by rw [h5, mul_zero]
  have h3 : n * Y = Y * n := sub_eq_zero.mp hc0
  rw [hXn, add_mul, one_mul, mul_add, mul_one, h3]

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

omit [Finite G] hp in
/- Conjugation on an abelian normal subgroup, as a monoid homomorphism to a ring. -/
lemma exists_action {V : Subgroup G} [hVn : V.Normal] (hV : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVp : IsPGroup p V) : ∃ (E : Type u) (_ : Ring E) (α : G →* E),
      (∀ g, α g = 1 ↔ g ∈ Subgroup.centralizer (V : Set G)) ∧
      (∀ x : G, (∀ v ∈ V, x * (x * v * x⁻¹ * v⁻¹) * x⁻¹ = x * v * x⁻¹ * v⁻¹) →
        (α x - 1) * (α x - 1) = 0) ∧
      ∀ (m : ℕ), p.Coprime m → ∀ φ : E, m • φ = 0 → φ = 0 := by
  let _ : CommGroup V :=
    { (inferInstance : Group V) with mul_comm := fun a b ↦ Subtype.ext (hV a a.2 b b.2) }
  let α : G →* AddMonoid.End (Additive V) :=
    { toFun := fun g ↦ (MulAut.conjNormal g : V ≃* V).toMonoidHom.toAdditive
      map_one' := by
        ext v
        change ((MulAut.conjNormal (1 : G) v.toMul : V) : G) = ((v.toMul : V) : G)
        rw [MulAut.conjNormal_apply]; group
      map_mul' := fun g h ↦ by
        ext v
        change ((MulAut.conjNormal (g * h) v.toMul : V) : G) =
          ((MulAut.conjNormal g (MulAut.conjNormal h v.toMul) : V) : G)
        rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, MulAut.conjNormal_apply]; group }
  have hα : ∀ (g : G) (v : V), ((α g (Additive.ofMul v)).toMul : V) = MulAut.conjNormal g v :=
    fun g v ↦ rfl
  refine ⟨AddMonoid.End (Additive V), inferInstance, α, ?_, ?_, ?_⟩
  · intro g
    rw [mem_cent]
    constructor
    · intro h v hv
      have h1 := hα g ⟨v, hv⟩
      rw [h] at h1
      have h2 : v = g * v * g⁻¹ := by
        have := congrArg Subtype.val h1
        rwa [MulAut.conjNormal_apply] at this
      calc v * g = g * v * g⁻¹ * g := by rw [← h2]
        _ = g * v := by group
    · intro h
      ext v
      have h1 := h v.toMul v.toMul.2
      change ((MulAut.conjNormal g v.toMul : V) : G) = ((v.toMul : V) : G)
      rw [MulAut.conjNormal_apply, ← h1]
      group
  · intro x hx
    ext v
    have h1 := hx v.toMul v.toMul.2
    have key : ∀ w : V, ((((α x - 1) (Additive.ofMul w)).toMul : V) : G) =
        x * w * x⁻¹ * (w : G)⁻¹ := by
      intro w
      change (((MulAut.conjNormal x w : V) / w : V) : G) = _
      rw [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    change ((((α x - 1) ((α x - 1) v)).toMul : V) : G) = 1
    have h2 := key ((α x - 1) v).toMul
    have h3 := key v.toMul
    change ((((α x - 1) ((α x - 1) v)).toMul : V) : G) = _ at h2
    change ((((α x - 1) v).toMul : V) : G) = _ at h3
    rw [h2, h3, h1, mul_inv_cancel]
  · intro m hm φ hφ
    ext v
    have h1 : (φ v).toMul ^ m = 1 := by
      have h2 : (m • φ) v = 0 := by rw [hφ]; rfl
      have h3 : m • φ v = 0 := h2
      exact h3
    obtain ⟨k, hk⟩ := hVp (φ v).toMul
    have h2 : orderOf (φ v).toMul ∣ m := orderOf_dvd_of_pow_eq_one h1
    have h3 := eq_one_of_coprime_of_pow (Nat.Coprime.coprime_dvd_right h2 hm) hk
    exact congrArg Subtype.val h3

end PNilp

/-! ## The odd prime criterion -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] {P : Sylow p G}

lemma KK_normal (C : Cex P) : (KK C).Normal := by
  have hKn : (core p ⊤ C.pnil_quotient).Normal :=
    ⟨fun n hn g ↦ ⟨mem_top _, by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hn.2⟩⟩
  exact hKn.comap _

/- There is no minimal counterexample for an odd prime. -/
theorem Cex.false (C : Cex P) (hp2 : p ≠ 2) : False := by
  have hVn : (VV P).Normal := VV_normal
  have hKn : (KK C).Normal := KK_normal C
  set CV : Subgroup G := Subgroup.centralizer (VV P : Set G) with hCV
  have hCVn : CV.Normal := Subgroup.normal_centralizer
  have hVP : VV P ≤ P := (ZZ_le _).trans OO_le
  have hVc : ∀ a ∈ VV P, ∀ b ∈ VV P, a * b = b * a := fun a ha b hb ↦ VV_comm ha hb
  -- an abelian subgroup that acts quadratically
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_quadratic (V := VV P) P.isPGroup hVP hVc
    (fun g _ v hv ↦ hVn.conj_mem v hv g) (by
      obtain ⟨A, hA, hA'⟩ := C.exists_maxAb
      exact ⟨A, hA, fun h ↦ hA' (le_trans (le_inf hA.le h) C.inf_cent)⟩)
  -- it centralizes `KK` modulo the centralizer of `VV P`
  have hAK : ∀ x ∈ A, ∀ y ∈ KK C, ⁅x, y⁆ ∈ CV := by
    intro x hx y hy
    obtain ⟨E, _, α, hα1, hα2, hα3⟩ := exists_action hVc (P.isPGroup.to_le hVP)
    -- `y` has order prime to `p` modulo `OO P`
    set m := orderOf (QuotientGroup.mk' (OO P) y) with hm
    have hmp : p.Coprime m := hy.2
    have hym : y ^ m ∈ OO P := by
      have h1 : QuotientGroup.mk' (OO P) (y ^ m) = 1 := by rw [map_pow, hm, pow_orderOf_eq_one]
      rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
    have hcomm : ∀ g : G, y * (g * y * g⁻¹) * y⁻¹ * (g * y * g⁻¹)⁻¹ ∈ CV := fun g ↦
      C.commutator_mem hy (hKn.conj_mem y hy g)
    have hcomm' : ∀ g : G, α y * (α g * α y * α g⁻¹) = α g * α y * α g⁻¹ * α y := by
      intro g
      have h1 := (hα1 _).mpr (hcomm g)
      have h2 : y * (g * y * g⁻¹) = y * (g * y * g⁻¹) * y⁻¹ * (g * y * g⁻¹)⁻¹ *
          (g * y * g⁻¹ * y) := by group
      rw [← map_mul, ← map_mul, ← map_mul, h2, map_mul, h1, one_mul, map_mul]
    have hquad : ∀ v ∈ VV P, x * (x * v * x⁻¹ * v⁻¹) * x⁻¹ = x * v * x⁻¹ * v⁻¹ := by
      intro v hv
      have h1 := hA3 v hv x hx
      have h2 : x * v * x⁻¹ * v⁻¹ = (v * (x * v * x⁻¹)⁻¹)⁻¹ := by group
      have h3 : x * v * x⁻¹ * v⁻¹ ∈ A := by rw [h2]; exact inv_mem h1
      rw [(maxAb_comm hA1) x hx _ h3]; group
    have h1 := commute_of_quadratic (X := α x) (X' := α x⁻¹) (Y := α y) (m := m)
      (orderOf_pos _).ne' (by rw [← map_mul, mul_inv_cancel, map_one]) (hα2 x hquad) (hcomm' x)
      (by have := hcomm' x⁻¹; rwa [inv_inv] at this)
      (by rw [← map_pow]; exact (hα1 _).mpr (OO_le_cent hym))
      (fun φ hφ ↦ hα3 2 ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2) φ hφ)
      (fun φ hφ ↦ hα3 m hmp φ hφ)
    refine (hα1 _).mp ?_
    have h2 : ⁅x, y⁆ = x * y * (y * x)⁻¹ := by rw [commutatorElement_def]; group
    have h3 : α (x * y) = α (y * x) := by rw [map_mul, map_mul, h1]
    rw [h2, map_mul, h3, ← map_mul, mul_inv_cancel, map_one]
  -- the elements that centralize `KK` modulo `CV`
  let π := QuotientGroup.mk' CV
  let X₀ : Subgroup G :=
      (Subgroup.centralizer (((KK C).map π : Subgroup (G ⧸ CV)) : Set (G ⧸ CV))).comap π
  have hX₀ : ∀ g : G, g ∈ X₀ ↔ ∀ k ∈ KK C, ⁅g, k⁆ ∈ CV := by
    intro g
    rw [Subgroup.mem_comap, mem_cent]
    have key : ∀ k : G, π k * π g = π g * π k ↔ ⁅g, k⁆ ∈ CV := by
      intro k
      have h1 : ⁅g, k⁆ ∈ CV ↔ π ⁅g, k⁆ = 1 := by
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      rw [h1, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact eq_comm
    constructor
    · intro h k hk
      exact (key k).mp (h _ ⟨k, hk, rfl⟩)
    · rintro h _ ⟨k, hk, rfl⟩
      exact (key k).mpr (h k hk)
  have hX₀n : X₀.Normal := by
    have h1 : ((KK C).map π).Normal := hKn.map _ (QuotientGroup.mk'_surjective _)
    have h2 : (Subgroup.centralizer (((KK C).map π : Subgroup (G ⧸ CV)) : Set (G ⧸ CV))).Normal :=
      Subgroup.normal_centralizer
    exact h2.comap _
  let P₀ : Subgroup G := (P : Subgroup G) ⊓ X₀
  let W : Subgroup G := P₀ ⊔ CV
  have hKP : KK C ⊔ P = ⊤ := by
    refine eq_top_of_sylow_le P le_sup_right fun g hg ↦ Subgroup.mem_sup_left ?_
    exact ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_map_dvd _ _) hg⟩
  have hWn : W.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hKP]
    refine sup_le ?_ ?_
    · intro g hg
      refine mem_nz_of_conj fun x hx ↦ ?_
      rw [Subgroup.mul_normal] at hx
      obtain ⟨u, hu, c, hc, rfl⟩ := hx
      have h1 : ⁅u⁻¹, g⁆ ∈ CV := (hX₀ _).mp (X₀.inv_mem hu.2) g hg
      have h2 : g * (u * c) * g⁻¹ = u * (⁅u⁻¹, g⁆ * (g * c * g⁻¹)) := by
        rw [commutatorElement_def]; group
      change g * (u * c) * g⁻¹ ∈ W
      rw [h2]
      exact W.mul_mem (Subgroup.mem_sup_left hu)
        (Subgroup.mem_sup_right (mul_mem h1 (hCVn.conj_mem c hc g)))
    · intro g hg
      refine mem_nz_of_conj fun x hx ↦ ?_
      rw [Subgroup.mul_normal] at hx
      obtain ⟨u, hu, c, hc, rfl⟩ := hx
      have h2 : g * (u * c) * g⁻¹ = (g * u * g⁻¹) * (g * c * g⁻¹) := by group
      change g * (u * c) * g⁻¹ ∈ W
      rw [h2]
      refine W.mul_mem (Subgroup.mem_sup_left ⟨?_, hX₀n.conj_mem u hu.2 g⟩)
        (Subgroup.mem_sup_right (hCVn.conj_mem c hc g))
      exact (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem hg hu.1)
        ((P : Subgroup G).inv_mem hg)
  have h1 : (P : Subgroup G) ⊓ W ≤ OO P := by
    refine C.inf_le (OO_le_cent.trans le_sup_right) (sup_le ?_ ?_)
    · intro x hx
      exact mem_cent.mpr fun z hz ↦ ((mem_ZZ.mp hz).2 x hx.1).symm
    · intro g hg
      exact mem_cent.mpr fun z hz ↦ mem_cent.mp hg z (C.ZZ_le_VV hz)
  apply hA2
  refine le_trans (fun x hx ↦ h1 ⟨hA1.le hx, Subgroup.mem_sup_left ⟨hA1.le hx, ?_⟩⟩) OO_le_cent
  exact (hX₀ x).mpr fun k hk ↦ hAK x hx k hk

/- **Thompson's normal `p`-complement theorem**, in elementary form: for an odd prime `p`, if the
normalizers of the centre and of the Thompson subgroup of a Sylow `p`-subgroup are `p`-nilpotent,
then so is the group. -/
theorem thompson (hp2 : p ≠ 2) : ∀ n, IH.{u} p n := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hc
    omega
  | succ n ih =>
    intro G _ _ hc P hP
    by_contra hcon
    refine Cex.false (P := P) ⟨fun G' _ _ hG' ↦ ih G' (by omega), hP, hcon⟩ hp2

end PNilp

/-! ## Reduction to a maximal Sylow 2-subgroup -/

namespace PNilp

open Subgroup
open scoped commutatorElement

/- A finite nilpotent group is `p`-nilpotent. -/
lemma pnil_of_isNilpotent {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hnil : Group.IsNilpotent G) : PNil p (⊤ : Subgroup G) := by
  have hnorm : ∀ {q : ℕ} [Fact q.Prime] (Q : Sylow q G), (Q : Subgroup G).Normal := by
    intro q _ Q
    exact Q.normal_of_normalizerCondition (Group.normalizerCondition_of_isNilpotent (G := G))
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPn := hnorm P
  refine pnil_of_centralize (D := P) ?_ fun g hg d hd ↦ ?_
  · -- the quotient has order prime to `p`
    intro a _ b _ _ _
    refine Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard _) ?_
    rw [Nat.Prime.coprime_iff_not_dvd hp.out, ← Subgroup.index_eq_card]
    exact P.not_dvd_index
  · have h1 : g ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      refine mem_of_prime_power (fun q hq hqp x hx ↦ ?_) hg
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨j, hj⟩ := hx
      have h2 : IsPGroup q (Subgroup.zpowers x) := by
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one hj)
        exact IsPGroup.of_card (n := i) (by rw [Nat.card_zpowers, hi])
      obtain ⟨Q, hQ⟩ := h2.exists_le_sylow
      have hQn := hnorm Q
      have hxQ : x ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers x)
      refine mem_cent.mpr fun y hy ↦ ?_
      have h3 : y * x * y⁻¹ * x⁻¹ ∈ (P : Subgroup G) := by
        have : y * x * y⁻¹ * x⁻¹ = y * (x * y⁻¹ * x⁻¹) := by group
        rw [this]
        exact mul_mem hy (hPn.conj_mem _ (inv_mem hy) x)
      have h4 : y * x * y⁻¹ * x⁻¹ ∈ (Q : Subgroup G) :=
        mul_mem (hQn.conj_mem x hxQ y) (inv_mem hxQ)
      obtain ⟨i, hi⟩ := P.isPGroup ⟨_, h3⟩
      obtain ⟨j', hj'⟩ := Q.isPGroup ⟨_, h4⟩
      have h5 : p.Coprime (orderOf (y * x * y⁻¹ * x⁻¹)) :=
        Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj'))
          (Nat.Coprime.pow_right j' ((Nat.coprime_primes hp.out hq).mpr hqp.symm))
      have h6 := eq_one_of_coprime_of_pow h5 (congrArg Subtype.val hi)
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h6)
    exact (mem_cent.mp h1 d hd).symm

variable {G : Type} [Group G] [Finite G]

lemma comm_of_isPGroup (hG : IsSimpleGroup G) {p : ℕ} [hp : Fact p.Prime] (h : IsPGroup p G)
    (a b : G) : a * b = b * a := by
  have hnt : Nontrivial G := hG.toNontrivial
  have h1 : Nontrivial (Subgroup.center G) := h.center_nontrivial
  rcases hG.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h2 | h2
  · rw [h2] at h1
    exact absurd h1 (not_nontrivial_iff_subsingleton.mpr inferInstance)
  · have h3 : a ∈ Subgroup.center G := by rw [h2]; exact mem_top a
    exact (Subgroup.mem_center_iff.mp h3 b).symm

/- An odd prime cannot divide the order of a nilpotent maximal subgroup of a finite
nonabelian simple group. -/
theorem not_dvd_card_of_odd (hG : IsSimpleGroup G) (hna : ∃ a b : G, a * b ≠ b * a)
    {M : Subgroup G} (hM : IsCoatom M) (hn : Group.IsNilpotent M) {p : ℕ} (hp : p.Prime)
    (hodd : p ≠ 2) : ¬ p ∣ Nat.card M := by
  intro hd
  have hpf : Fact p.Prime := ⟨hp⟩
  obtain ⟨a₀, b₀, hab⟩ := hna
  -- the Sylow subgroup of `M`
  obtain ⟨Q⟩ : Nonempty (Sylow p M) := inferInstance
  have hQn : (Q : Subgroup M).Normal :=
    Q.normal_of_normalizerCondition (Group.normalizerCondition_of_isNilpotent (G := M))
  set P₀ : Subgroup G := (Q : Subgroup M).map M.subtype with hP₀
  have hP₀p : IsPGroup p P₀ := Q.isPGroup.map _
  have hP₀1 : P₀ ≠ ⊥ := by
    intro h
    exact Q.ne_bot_of_dvd_card hd
      ((Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp h)
  have hproper : ∀ K : Subgroup G, K ≠ ⊥ → IsPGroup p K → nz K ≠ ⊤ := by
    intro K hK1 hK2 hK3
    have hKn : K.Normal := Subgroup.normalizer_eq_top_iff.mp hK3
    rcases hG.eq_bot_or_eq_top_of_normal K with h | h
    · exact hK1 h
    · apply hab
      refine comm_of_isPGroup hG (p := p) ?_ a₀ b₀
      rw [h] at hK2
      exact hK2.of_equiv Subgroup.topEquiv
  have hMN : M ≤ nz P₀ := by
    intro m hm
    refine mem_nz_of_conj ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨m, hm⟩ * x * ⟨m, hm⟩⁻¹, hQn.conj_mem x hx ⟨m, hm⟩, rfl⟩
  have hNM : ∀ K : Subgroup G, K ≠ ⊥ → IsPGroup p K → M ≤ nz K → nz K = M := by
    intro K hK1 hK2 hK3
    exact (hM.le_iff.mp hK3).resolve_left (hproper K hK1 hK2)
  -- it is a Sylow subgroup of `G`
  obtain ⟨T, hT⟩ := hP₀p.exists_le_sylow
  have hTP : (T : Subgroup G) = P₀ := by
    by_contra hne
    have hlt : P₀ < T := lt_of_le_of_ne hT (Ne.symm hne)
    obtain ⟨g, hgT, hgP, hgN⟩ := exists_nz T.isPGroup hlt
    rw [hNM P₀ hP₀1 hP₀p hMN] at hgN
    apply hgP
    -- `T ⊓ M` is a `p`-subgroup of `M` above `Q`
    have h1 : IsPGroup p (((T : Subgroup G)).subgroupOf M) :=
      T.isPGroup.comap_of_injective _ M.subtype_injective
    have h2 : (Q : Subgroup M) ≤ (T : Subgroup G).subgroupOf M := by
      intro x hx
      exact Subgroup.mem_subgroupOf.mpr (hT ⟨x, hx, rfl⟩)
    have h3 := Q.maximal_isPGroup.eq_of_le h1 h2
    refine ⟨⟨g, hgN⟩, ?_, rfl⟩
    rw [h3]
    exact Subgroup.mem_subgroupOf.mpr hgT
  have hT1 : (T : Subgroup G) ≠ ⊥ := by rw [hTP]; exact hP₀1
  have hMT : M ≤ nz (T : Subgroup G) := by rw [hTP]; exact hMN
  have hMp : PNil p M := pnil_top_subtype.mp (pnil_of_isNilpotent hn)
  have hyp : Hyp T := by
    constructor
    · rw [hNM _ (ZZ_ne_bot T.isPGroup hT1) (T.isPGroup.to_le (ZZ_le _)) (hMT.trans (nz_le_ZZ _))]
      exact hMp
    · rw [hNM _ (JJ_ne_bot hT1) (T.isPGroup.to_le (JJ_le _)) (hMT.trans (nz_le_JJ _))]
      exact hMp
  have hGp : PNil p (⊤ : Subgroup G) := thompson hodd _ G (Nat.lt_succ_self _) T hyp
  -- the elements of order prime to `p` form a normal subgroup
  set K := core p ⊤ hGp with hK
  have hKn : K.Normal := ⟨fun n hn g ↦
    ⟨mem_top _, by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hn.2⟩⟩
  rcases hG.eq_bot_or_eq_top_of_normal K with h | h
  · -- the group is a `p`-group
    apply hab
    refine comm_of_isPGroup hG (p := p) ?_ a₀ b₀
    intro g
    obtain ⟨k, hk⟩ := exists_pow_coprime (p := p) g
    have h1 : g ^ p ^ k ∈ K := ⟨mem_top _, hk⟩
    rw [h, Subgroup.mem_bot] at h1
    exact ⟨k, h1⟩
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p
      (hd.trans (Subgroup.card_subgroup_dvd_card M))
    have h1 : x ∈ K := by rw [h]; exact mem_top x
    have h2 := h1.2
    rw [hx] at h2
    exact hp.one_lt.ne' ((Nat.coprime_self p).mp h2)

/-- A nilpotent coatom in a finite nonabelian simple group gives a maximal Sylow 2-subgroup. -/
public theorem exists_sylow_two_isCoatom (hG : IsSimpleGroup G) (hna : ∃ a b : G, a * b ≠ b * a)
    {M : Subgroup G} (hM : IsCoatom M) (hn : Group.IsNilpotent M) :
    ∃ S : Sylow 2 G, IsCoatom (S : Subgroup G) := by
  have h1 : IsPGroup 2 M := by
    refine IsPGroup.of_card (n := (Nat.card M).primeFactorsList.length) ?_
    refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdM ↦ ?_
    by_contra hd2
    exact not_dvd_card_of_odd hG hna hM hn hd hd2 hdM
  obtain ⟨S, hS⟩ := h1.exists_le_sylow
  have h2 : (S : Subgroup G) ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hab⟩ := hna
    apply hab
    refine comm_of_isPGroup hG (p := 2) ?_ a b
    have h3 := S.isPGroup
    rw [h] at h3
    exact h3.of_equiv Subgroup.topEquiv
  exact ⟨S, ((hM.le_iff.mp hS).resolve_left h2) ▸ hM⟩

end PNilp

end NilpotentMaximal.Internal
