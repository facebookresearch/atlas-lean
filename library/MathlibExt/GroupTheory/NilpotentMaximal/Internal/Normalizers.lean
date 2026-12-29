/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import MathlibExt.GroupTheory.TwoAutomorphismSquare.ThompsonSubgroup
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeySection
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic

/-!
# Normal complements and Thompson subgroups
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (IsMaxAbelian)
open MathlibExt.GroupTheory.TwoAutomorphismSquare renaming
  thompson → JJ
open HeinekenWitness.Key renaming
  innerCenter → ZZ, map_inside → map_ZZ
open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj, mem_normalizer_iff → mem_nz

/-! ## Products of elements of order prime to p -/

namespace PNilp

variable {G : Type*} [Group G]

/- The subgroup `X` is `p`-nilpotent in the elementary sense: the product of two elements of `X`
of order prime to `p` has order prime to `p`. -/
/-- Products of elements of `X` of order prime to `p` have order prime to `p`. -/
@[expose] public def PNil (p : ℕ) (X : Subgroup G) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, p.Coprime (orderOf a) → p.Coprime (orderOf b) → p.Coprime (orderOf (a * b))

/-- The product criterion passes to subgroups. -/
public lemma PNil.mono {p : ℕ} {X Y : Subgroup G} (h : PNil p Y) (hXY : X ≤ Y) : PNil p X :=
  fun a ha b hb ↦ h a (hXY ha) b (hXY hb)

/-- Under `PNil p X`, the elements of `X` of order prime to `p` form the subgroup `core p X h`. -/
@[expose] public def core (p : ℕ) (X : Subgroup G) (h : PNil p X) : Subgroup G where
  carrier := {g | g ∈ X ∧ p.Coprime (orderOf g)}
  mul_mem' := fun ha hb ↦ ⟨X.mul_mem ha.1 hb.1, h _ ha.1 _ hb.1 ha.2 hb.2⟩
  one_mem' := ⟨X.one_mem, by simp⟩
  inv_mem' := fun ha ↦ ⟨X.inv_mem ha.1, by rw [orderOf_inv]; exact ha.2⟩

/-- An element with coprime order killed by a power of p is trivial. -/
public lemma eq_one_of_coprime_of_pow {p : ℕ} {g : G} (h1 : p.Coprime (orderOf g))
    {k : ℕ} (h2 : g ^ p ^ k = 1) : g = 1 := by
  have h3 : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one h2
  exact orderOf_eq_one_iff.mp ((Nat.Coprime.pow_left k h1).symm.eq_one_of_dvd h3)

/-- Under `PNil p X`, elements of `X` of order prime to `p` centralize every normal `p`-subgroup
of `X`. -/
public lemma PNil.commute {p : ℕ} {X : Subgroup G} (h : PNil p X) {D : Subgroup G}
    (hD : IsPGroup p D) (hDX : D ≤ X) (hn : ∀ x ∈ X, ∀ d ∈ D, x * d * x⁻¹ ∈ D) {a d : G}
    (ha : a ∈ X) (hap : p.Coprime (orderOf a)) (hd : d ∈ D) : a * d = d * a := by
  have h1 : a * d * a⁻¹ * d⁻¹ ∈ D := D.mul_mem (hn a ha d hd) (D.inv_mem hd)
  have h2 : p.Coprime (orderOf (a * d * a⁻¹ * d⁻¹)) := by
    have e : a * d * a⁻¹ * d⁻¹ = a * (d * a⁻¹ * d⁻¹) := by group
    rw [e]
    refine h a ha _ (X.mul_mem (X.mul_mem (hDX hd) (X.inv_mem ha)) (X.inv_mem (hDX hd))) hap ?_
    rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_inv]
  obtain ⟨k, hk⟩ := hD ⟨_, h1⟩
  have h3 : (a * d * a⁻¹ * d⁻¹) ^ p ^ k = 1 := congrArg Subtype.val hk
  have h4 := eq_one_of_coprime_of_pow h2 h3
  have h5 : a * d * a⁻¹ = d := mul_inv_eq_one.mp h4
  exact mul_inv_eq_iff_eq_mul.mp h5

variable [Finite G]

/- A subgroup that contains a Sylow `p`-subgroup and all elements of order prime to `p` is the
whole group. -/
/-- In a finite group, a Sylow `p`-subgroup and the elements of order prime to `p` generate the
group. -/
public lemma eq_top_of_sylow_le {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) {C : Subgroup G}
    (hP : (P : Subgroup G) ≤ C) (hC : ∀ g : G, p.Coprime (orderOf g) → g ∈ C) : C = ⊤ := by
  rw [← Subgroup.index_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqp : q = p
  · subst hqp
    exact P.not_dvd_index (hqd.trans (Subgroup.index_dvd_of_le hP))
  · obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    refine Q.not_dvd_index (hqd.trans (Subgroup.index_dvd_of_le fun g hg ↦ hC g ?_))
    obtain ⟨k, hk⟩ := Q.isPGroup ⟨g, hg⟩
    have h1 : g ^ q ^ k = 1 := congrArg Subtype.val hk
    have h2 : orderOf g ∣ q ^ k := orderOf_dvd_of_pow_eq_one h1
    exact Nat.Coprime.coprime_dvd_right h2 (Nat.Coprime.pow_right k
      ((Nat.coprime_primes hp.out hq).mpr (Ne.symm hqp)))

/-- If `X` and `C` contain the same Sylow `p`-subgroup of a finite group and `C` contains every
element of `X` of order prime to `p`, then `X ≤ C`. -/
public lemma le_of_sylow_le {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) {X C : Subgroup G}
    (hPX : (P : Subgroup G) ≤ X) (hP : (P : Subgroup G) ≤ C)
    (hC : ∀ g ∈ X, p.Coprime (orderOf g) → g ∈ C) : X ≤ C := by
  have h1 := eq_top_of_sylow_le (P.subtype hPX) (C := C.subgroupOf X) (by
    intro g hg
    rw [Subgroup.mem_subgroupOf]
    exact hP hg) (by
    intro g hg
    rw [Subgroup.mem_subgroupOf]
    exact hC g g.2 (by rwa [Subgroup.orderOf_coe]))
  exact Subgroup.subgroupOf_eq_top.mp h1

/-- In a finite group, raising an element to a suitable power of a prime `p` gives an element of
order prime to `p`. -/
public lemma exists_pow_coprime {p : ℕ} [hp : Fact p.Prime] (g : G) :
    ∃ k : ℕ, p.Coprime (orderOf (g ^ p ^ k)) := by
  have hpos := orderOf_pos g
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos.ne' p hp.out.ne_one
  refine ⟨k, ?_⟩
  rw [orderOf_pow, he, Nat.gcd_eq_right (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos k)]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm

end PNilp

/-! ## Normalizers and fusion -/

namespace PNilp

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The subgroup `nz H` is the normalizer of `H` in the ambient group. -/
public abbrev nz (H : Subgroup G) : Subgroup G := Subgroup.normalizer (H : Set G)

/-- Conjugating by a normalizing element preserves membership. -/
public lemma nz_conj {H : Subgroup G} {g : G} (hg : g ∈ nz H) {h : G} (hh : h ∈ H) :
    g * h * g⁻¹ ∈ H :=
  (mem_nz.mp hg h).mp hh

variable [Finite G]

/-- In a finite p-group every proper subgroup grows in its normalizer. -/
public lemma exists_nz {p : ℕ} [Fact p.Prime] {P D : Subgroup G} (hP : IsPGroup p P) (hDP : D < P) :
    ∃ g ∈ P, g ∉ D ∧ g ∈ nz D := by
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have h1 := Group.normalizerCondition_of_isNilpotent (G := P) (D.subgroupOf P) (by
    rw [lt_top_iff_ne_top]
    intro h
    exact hDP.not_ge (Subgroup.subgroupOf_eq_top.mp h))
  obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.exists_of_lt h1
  refine ⟨g, g.2, fun h ↦ hg2 (Subgroup.mem_subgroupOf.mpr h), mem_nz_of_conj fun d hd ↦ ?_⟩
  have h2 := (Subgroup.mem_normalizer_iff.mp hg1 ⟨d, hDP.le hd⟩).mp (Subgroup.mem_subgroupOf.mpr hd)
  exact Subgroup.mem_subgroupOf.mp h2

/- Under `PNil p X`, elements of `X` are products of an element of order prime to `p` and
an element of the chosen Sylow `p`-subgroup. -/
lemma PNil.exists_mul {p : ℕ} [hp : Fact p.Prime] {X : Subgroup G} (h : PNil p X)
    (R : Sylow p X) {x : G} (hx : x ∈ X) :
    ∃ k ∈ X, p.Coprime (orderOf k) ∧ ∃ r : X, r ∈ R ∧ x = k * r := by
  have hT : PNil p (⊤ : Subgroup X) := by
    intro a _ b _ ha hb
    have := h a a.2 b b.2 (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe])
    rwa [← Subgroup.coe_mul, Subgroup.orderOf_coe] at this
  let K := core p ⊤ hT
  have hKn : K.Normal := ⟨fun n hn g ↦
    ⟨mem_top _, by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hn.2⟩⟩
  have h1 : K ⊔ (R : Subgroup X) = ⊤ :=
    eq_top_of_sylow_le R le_sup_right fun g hg ↦ mem_sup_left ⟨mem_top _, hg⟩
  have h2 : (⟨x, hx⟩ : X) ∈ K ⊔ (R : Subgroup X) := by rw [h1]; exact mem_top _
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at h2
  obtain ⟨k, hk, r, hr, he⟩ := h2
  refine ⟨k, k.2, by rw [Subgroup.orderOf_coe]; exact hk.2, r, hr, ?_⟩
  exact (congrArg Subtype.val he).symm

/- Two Sylow subgroups with a nontrivial intersection are conjugate by an element that
centralizes the intersection, if the normalizers of the nontrivial `p`-subgroups are
`p`-nilpotent. -/
lemma exists_conj_centralizer {p : ℕ} [hp : Fact p.Prime]
    (hloc : ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H → PNil p (nz H)) :
    ∀ n : ℕ, ∀ P Q : Sylow p G, (P : Subgroup G) ⊓ Q ≠ ⊥ →
      Nat.card G - Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ≤ n →
      ∃ c : G, (∀ d ∈ (P : Subgroup G) ⊓ Q, c * d = d * c) ∧ c • P = Q := by
  intro n
  induction n with
  | zero =>
    intro P Q hne hc
    have h1 : (P : Subgroup G) ⊓ Q = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ (le_antisymm (Subgroup.card_le_card_group _) (by omega))
    have h2 : P = Q := by
      apply Sylow.ext
      rw [show (P : Subgroup G) = ⊤ from top_le_iff.mp (h1 ▸ inf_le_left),
        show (Q : Subgroup G) = ⊤ from top_le_iff.mp (h1 ▸ inf_le_right)]
    exact ⟨1, by simp, by rw [one_smul, h2]⟩
  | succ n ih =>
    intro P Q hne hc
    by_cases hPQ : P = Q
    · exact ⟨1, by simp, by rw [one_smul, hPQ]⟩
    set D : Subgroup G := (P : Subgroup G) ⊓ Q with hD
    have hDP : D < (P : Subgroup G) := by
      refine lt_of_le_of_ne inf_le_left fun h ↦ hPQ ?_
      have h1 : (P : Subgroup G) ≤ Q := by rw [← h]; exact inf_le_right
      exact Sylow.ext (P.maximal_isPGroup.eq_of_le Q.isPGroup h1)
    have hDQ : D < (Q : Subgroup G) := by
      refine lt_of_le_of_ne inf_le_right fun h ↦ hPQ ?_
      have h1 : (Q : Subgroup G) ≤ P := by rw [← h]; exact inf_le_left
      exact Sylow.ext (Q.maximal_isPGroup.eq_of_le P.isPGroup h1).symm
    have hDp : IsPGroup p D := P.isPGroup.to_le hDP.le
    have hN := hloc D hne hDp
    obtain ⟨g₁, hg₁P, hg₁D, hg₁N⟩ := exists_nz P.isPGroup hDP
    obtain ⟨g₂, hg₂Q, hg₂D, hg₂N⟩ := exists_nz Q.isPGroup hDQ
    have hDN : D ≤ nz D := Subgroup.le_normalizer
    -- Sylow subgroups of the normalizer above `P ⊓ N` and `Q ⊓ N`
    have hP1 : IsPGroup p (((P : Subgroup G) ⊓ nz D).subgroupOf (nz D)) :=
      (P.isPGroup.to_le inf_le_left).comap_of_injective _ (Subgroup.subtype_injective _)
    have hQ1 : IsPGroup p (((Q : Subgroup G) ⊓ nz D).subgroupOf (nz D)) :=
      (Q.isPGroup.to_le inf_le_left).comap_of_injective _ (Subgroup.subtype_injective _)
    obtain ⟨R₁, hR₁⟩ := hP1.exists_le_sylow
    obtain ⟨R₂, hR₂⟩ := hQ1.exists_le_sylow
    obtain ⟨m, hm⟩ := MulAction.exists_smul_eq (nz D) R₁ R₂
    obtain ⟨k, hkN, hkp, r, hr, hmkr⟩ := hN.exists_mul R₁ m.2
    -- `k` conjugates `R₁` to `R₂` and centralizes `D`
    have hkD : ∀ d ∈ D, k * d = d * k := fun d hd ↦
      hN.commute hDp hDN (fun x hx d hd ↦ nz_conj hx hd) hkN hkp hd
    have hkR : (⟨k, hkN⟩ : nz D) • R₁ = R₂ := by
      have h1 : m = ⟨k, hkN⟩ * r := Subtype.ext hmkr
      have h2 : r • R₁ = R₁ := by
        rw [Sylow.smul_eq_iff_mem_normalizer]
        exact Subgroup.le_normalizer hr
      rw [← hm, h1, mul_smul, h2]
    -- a Sylow subgroup of the group above `R₁`
    have hRp : IsPGroup p ((R₁ : Subgroup (nz D)).map (nz D).subtype) := R₁.isPGroup.map _
    obtain ⟨T, hT⟩ := hRp.exists_le_sylow
    have hcard : ∀ {A B : Subgroup G} {g : G}, D ≤ A ⊓ B → g ∈ A → g ∈ B → g ∉ D →
        Nat.card D < Nat.card (A ⊓ B : Subgroup G) := by
      intro A B g h1 h2 h3 h4
      have h5 : D < A ⊓ B := lt_of_le_of_ne h1 fun h ↦ h4 (h ▸ Subgroup.mem_inf.mpr ⟨h2, h3⟩)
      exact Set.Finite.card_lt_card (Set.toFinite _) (SetLike.coe_ssubset_coe.mpr h5)
    have hDT : D ≤ T := by
      intro d hd
      refine hT ⟨⟨d, hDN hd⟩, hR₁ ?_, rfl⟩
      exact Subgroup.mem_subgroupOf.mpr ⟨hDP.le hd, hDN hd⟩
    have hg₁T : g₁ ∈ T := hT ⟨⟨g₁, hg₁N⟩, hR₁ (Subgroup.mem_subgroupOf.mpr ⟨hg₁P, hg₁N⟩), rfl⟩
    have hR₂T : ∀ y : nz D, y ∈ R₂ → (y : G) ∈ k • T := by
      intro y hy
      rw [← hkR] at hy
      have h1 : y ∈ ((⟨k, hkN⟩ : nz D) • R₁ : Sylow p (nz D)) := hy
      rw [← SetLike.mem_coe, Sylow.coe_smul] at h1
      obtain ⟨z, hz, hzy⟩ := h1
      rw [← SetLike.mem_coe, Sylow.coe_smul]
      refine ⟨z, hT ⟨z, hz, rfl⟩, ?_⟩
      have := congrArg Subtype.val hzy
      exact this
    have hDkT : D ≤ (k • T : Sylow p G) := by
      intro d hd
      exact hR₂T ⟨d, hDN hd⟩ (hR₂ (Subgroup.mem_subgroupOf.mpr ⟨hDQ.le hd, hDN hd⟩))
    have hg₂T : g₂ ∈ (k • T : Sylow p G) :=
      hR₂T ⟨g₂, hg₂N⟩ (hR₂ (Subgroup.mem_subgroupOf.mpr ⟨hg₂Q, hg₂N⟩))
    have hDle1 : D ≤ (P : Subgroup G) ⊓ T := le_inf hDP.le hDT
    have hDle2 : D ≤ ((k • T : Sylow p G) : Subgroup G) ⊓ Q := le_inf hDkT hDQ.le
    have hc1 := hcard hDle1 hg₁P hg₁T hg₁D
    have hc2 := hcard hDle2 hg₂T hg₂Q hg₂D
    have hle1 := Subgroup.card_le_card_group ((P : Subgroup G) ⊓ T)
    have hle2 := Subgroup.card_le_card_group (((k • T : Sylow p G) : Subgroup G) ⊓ Q)
    obtain ⟨c₁, hc₁, hc₁'⟩ := ih P T (fun h ↦ hne (le_bot_iff.mp (h ▸ hDle1))) (by omega)
    obtain ⟨c₂, hc₂, hc₂'⟩ := ih (k • T) Q (fun h ↦ hne (le_bot_iff.mp (h ▸ hDle2))) (by omega)
    refine ⟨c₂ * k * c₁, fun d hd ↦ ?_, by rw [mul_smul, mul_smul, hc₁', hc₂']⟩
    rw [mul_assoc, hc₁ d (hDle1 hd), ← mul_assoc, mul_assoc c₂ k d, hkD d hd, ← mul_assoc,
      hc₂ d (hDle2 hd)]
    group

/- If every nontrivial `p`-subgroup has a `p`-nilpotent normalizer, `P` controls its fusion. -/
lemma exists_fusion {p : ℕ} [hp : Fact p.Prime]
    (hloc : ∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H → PNil p (nz H)) (P : Sylow p G) {a g : G}
    (ha : a ∈ P) (hg : g * a * g⁻¹ ∈ P) : ∃ u ∈ P, g * a * g⁻¹ = u * a * u⁻¹ := by
  by_cases ha1 : a = 1
  · exact ⟨1, one_mem P, by rw [ha1]; group⟩
  have h1 : a ∈ (P : Subgroup G) ⊓ (g⁻¹ • P : Sylow p G) := by
    refine Subgroup.mem_inf.mpr ⟨ha, ?_⟩
    have : a ∈ g⁻¹ • P := by
      rw [← SetLike.mem_coe, Sylow.coe_smul]
      refine ⟨g * a * g⁻¹, hg, ?_⟩
      change g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a
      group
    exact this
  have hne : (P : Subgroup G) ⊓ (g⁻¹ • P : Sylow p G) ≠ ⊥ := by
    intro h
    rw [h] at h1
    exact ha1 (Subgroup.mem_bot.mp h1)
  obtain ⟨c, hc, hcP⟩ := exists_conj_centralizer hloc _ P (g⁻¹ • P) hne le_rfl
  have hn : g * c ∈ nz (P : Subgroup G) := by
    refine Sylow.smul_eq_iff_mem_normalizer.mp ?_
    rw [mul_smul, hcP, smul_inv_smul]
  have hP0 : (P : Subgroup G) ≠ ⊥ := by
    intro h
    have h2 : a ∈ (P : Subgroup G) := ha
    rw [h] at h2
    exact ha1 (Subgroup.mem_bot.mp h2)
  have hN := hloc P hP0 P.isPGroup
  have hPN : (P : Subgroup G) ≤ nz P := Subgroup.le_normalizer
  obtain ⟨k, hkN, hkp, u, hu, hgc⟩ := hN.exists_mul (P.subtype hPN) hn
  have hu' : (u : G) ∈ P := hu
  refine ⟨u, hu', ?_⟩
  have h3 : g * a * g⁻¹ = (g * c) * a * (g * c)⁻¹ := by
    have := hc a h1
    calc g * a * g⁻¹ = g * (a * c) * c⁻¹ * g⁻¹ := by group
      _ = g * (c * a) * c⁻¹ * g⁻¹ := by rw [this]
      _ = _ := by group
  have h4 : (u : G) * a * (u : G)⁻¹ ∈ (P : Subgroup G) :=
    mul_mem (mul_mem hu' ha) (inv_mem hu')
  have h5 := hN.commute P.isPGroup hPN (fun x hx d hd ↦ nz_conj hx hd) hkN hkp h4
  rw [h3, hgc]
  calc k * (u : G) * a * (k * (u : G))⁻¹ = k * ((u : G) * a * (u : G)⁻¹) * k⁻¹ := by group
    _ = _ := by rw [h5]; group

end PNilp

/-! ## The normal complement criterion of Frobenius -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

lemma pnil_of_comm {A : Type*} [CommGroup A] (p : ℕ) (X : Subgroup A) : PNil p X := by
  intro a _ b _ ha hb
  exact Nat.Coprime.coprime_dvd_right (Commute.all a b).orderOf_mul_dvd_mul_orderOf
    (Nat.Coprime.mul_right ha hb)

/-- For `H ≤ N ≤ G` with `G` finite, `PNil p` for the normalizer of the image of `H` in `G`
implies `PNil p` for its normalizer in `N`. -/
public lemma pnil_nz_subtype {G : Type*} [Group G] [Finite G] {p : ℕ} {N : Subgroup G}
    {H : Subgroup N}
    (h : PNil p (nz (H.map N.subtype))) : PNil p (nz H) := by
  have key : ∀ a : N, a ∈ nz H → (a : G) ∈ nz (H.map N.subtype) := by
    intro a ha
    refine mem_nz_of_conj ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨a * x * a⁻¹, nz_conj ha hx, rfl⟩
  intro a ha b hb hap hbp
  have := h a (key a ha) b (key b hb) (by rwa [Subgroup.orderOf_coe])
    (by rwa [Subgroup.orderOf_coe])
  rwa [← Subgroup.coe_mul, Subgroup.orderOf_coe] at this

/-- The product criterion agrees with its formulation on the subgroup type. -/
public lemma pnil_top_subtype {G : Type*} [Group G] {p : ℕ} {N : Subgroup G} :
    PNil p (⊤ : Subgroup N) ↔ PNil p N := by
  constructor
  · intro h a ha b hb hap hbp
    have := h ⟨a, ha⟩ (mem_top _) ⟨b, hb⟩ (mem_top _) (by rwa [Subgroup.orderOf_mk])
      (by rwa [Subgroup.orderOf_mk])
    rw [← Subgroup.orderOf_coe] at this
    exact this
  · intro h a _ b _ hap hbp
    have := h a a.2 b b.2 (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe])
    rwa [← Subgroup.coe_mul, Subgroup.orderOf_coe] at this

/- **Frobenius' criterion.** If the normalizers of all nontrivial `p`-subgroups are
`p`-nilpotent, so is the group. -/
/-- Frobenius’ criterion: for a prime `p` and a finite group of order at most `n`, if the
normalizer of every nontrivial `p`-subgroup satisfies `PNil p`, so does the whole group. -/
public theorem frobenius {p : ℕ} [hp : Fact p.Prime] : ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
    Nat.card G ≤ n → (∀ H : Subgroup G, H ≠ ⊥ → IsPGroup p H → PNil p (nz H)) →
      PNil p (⊤ : Subgroup G) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hc
    have : 0 < Nat.card G := Nat.card_pos
    omega
  | succ n ih =>
    intro G _ _ hc hloc
    by_cases hpG : p ∣ Nat.card G
    swap
    · intro a _ b _ _ _
      exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard _)
        ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpG)
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hpG
    -- the focal subgroup is the derived subgroup of `P`
    have hfoc : (P : Subgroup G).focalSubgroup ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
      rw [Subgroup.focalSubgroup_def, Subgroup.closure_le]
      rintro g ⟨hg, x, hx, u, rfl⟩
      have h1 : u * x⁻¹ * u⁻¹ ∈ P := by
        have : u * x⁻¹ * u⁻¹ = x⁻¹ * ⁅x, u⁆ := by rw [commutatorElement_def]; group
        rw [this]
        exact mul_mem (inv_mem hx) hg
      obtain ⟨v, hv, he⟩ := exists_fusion hloc P (inv_mem hx : x⁻¹ ∈ P) h1
      have h2 : ⁅x, u⁆ = ⁅x, v⁆ := by
        rw [commutatorElement_def, commutatorElement_def]
        calc x * u * x⁻¹ * u⁻¹ = x * (u * x⁻¹ * u⁻¹) := by group
          _ = x * (v * x⁻¹ * v⁻¹) := by rw [he]
          _ = _ := by group
      rw [h2]
      exact Subgroup.commutator_mem_commutator hx hv
    -- an element of `P` outside the derived subgroup of `G`
    obtain ⟨x, hxP, hx⟩ : ∃ x ∈ P, x ∉ _root_.commutator G := by
      by_contra hcon
      push Not at hcon
      have h1 : (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
        intro y hy
        apply hfoc
        rw [← Subgroup.commutator_inf_eq_focalSubgroup P]
        exact ⟨hcon y hy, hy⟩
      have hnil : Group.IsNilpotent P := P.isPGroup.isNilpotent
      have hnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr hP
      have h2 : _root_.commutator P < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial P
      apply h2.ne
      rw [eq_top_iff]
      intro y _
      have h3 : (y : G) ∈ (_root_.commutator P).map (P : Subgroup G).subtype := by
        rw [Subgroup.map_subtype_commutator]
        exact h1 y.2
      obtain ⟨z, hz, hzy⟩ := h3
      exact Subtype.ext hzy ▸ hz
    -- the normal subgroup
    have hfin : Finite (Group.Abelianization G) :=
      Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
    let N : Subgroup G := (core p (⊤ : Subgroup (Group.Abelianization G)) (pnil_of_comm p _)).comap
      Group.Abelianization.of
    have hNmem : ∀ g : G, p.Coprime (orderOf g) → g ∈ N := fun g hg ↦
      ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_map_dvd _ g) hg⟩
    have hxN : x ∉ N := by
      rintro ⟨-, h1⟩
      obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
      have h2 : x ^ p ^ k = 1 := congrArg Subtype.val hk
      have h3 : (Group.Abelianization.of x) ^ p ^ k = 1 := by rw [← map_pow, h2, map_one]
      have h4 := eq_one_of_coprime_of_pow h1 h3
      apply hx
      rw [← Group.Abelianization.ker_of]
      exact MonoidHom.mem_ker.mpr h4
    have hNcard : Nat.card N < Nat.card G := by
      refine lt_of_le_of_ne (Subgroup.card_le_card_group N) fun h ↦ hxN ?_
      rw [Subgroup.eq_top_of_card_eq N h]
      exact mem_top x
    have h1 : PNil p (⊤ : Subgroup N) := by
      refine ih N (by omega) fun H hH hHp ↦ pnil_nz_subtype (hloc _ ?_ (hHp.map _))
      intro h
      exact hH ((Subgroup.map_eq_bot_iff_of_injective H N.subtype_injective).mp h)
    have h2 := pnil_top_subtype.mp h1
    intro a _ b _ ha hb
    exact h2 a (hNmem a ha) b (hNmem b hb) ha hb

end PNilp

/-! ## The center and the Thompson subgroup -/

namespace PNilp

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type*} [Group G]

/-- Membership in `ZZ P` means lying in `P` and commuting with every element of `P`. -/
public lemma mem_ZZ {P : Subgroup G} {g : G} : g ∈ ZZ P ↔ g ∈ P ∧ ∀ h ∈ P, h * g = g * h := by
  unfold ZZ
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  rfl

/-- The center lies in the subgroup. -/
public lemma ZZ_le (P : Subgroup G) : ZZ P ≤ P := inf_le_left

/-- Elements of an abelian subgroup of largest order in `P` commute pairwise. -/
public lemma maxAb_comm {P A : Subgroup G} (h : IsMaxAbelian P A) :
    ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
  fun a ha _ hb ↦ Subgroup.mem_centralizer_iff.mp (h.le_centralizer hb) a ha

/-- For `A` abelian of largest order in `P`, any abelian `B ≤ P` has order at most `|A|`. -/
public lemma maxAb_card_le {P A : Subgroup G} (h : IsMaxAbelian P A) (B : Subgroup G) (hB : B ≤ P)
    (hc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) : Nat.card B ≤ Nat.card A :=
  h.card_le B hB fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun a ha ↦ hc a ha b hb

/-- In a finite group, each subgroup contains an abelian subgroup of largest order. -/
public lemma exists_isMaxAb [Finite G] (P : Subgroup G) : ∃ A, IsMaxAbelian P A := by
  let S := {A : Subgroup G | A ≤ P ∧ A ≤ Subgroup.centralizer (A : Set G)}
  obtain ⟨A, hA, hmax⟩ := Set.exists_max_image S (fun B ↦ Nat.card B) (Set.toFinite _)
    ⟨⊥, bot_le, bot_le⟩
  exact ⟨A, hA.1, hA.2, fun B hB hB' ↦ hmax B ⟨hB, hB'⟩⟩

/-- A nontrivial finite p-group has nontrivial center. -/
public lemma ZZ_ne_bot [Finite G] {p : ℕ} [Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P)
    (hne : P ≠ ⊥) : ZZ P ≠ ⊥ := by
  have hnt : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  have hc : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center P)
  intro h
  have h1 : (z : G) ∈ ZZ P := by
    rw [mem_ZZ]
    refine ⟨z.2, fun g hg ↦ ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨g, hg⟩)
  rw [h, Subgroup.mem_bot] at h1
  exact hz1 (Subtype.ext (Subtype.ext h1))

/-- The Thompson subgroup of a nontrivial finite group is nontrivial. -/
public lemma JJ_ne_bot [Finite G] {P : Subgroup G} (hne : P ≠ ⊥) : JJ P ≠ ⊥ := by
  obtain ⟨⟨x, hx⟩, hx'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hx1 : x ≠ 1 := fun h ↦ hx' (Subtype.ext h)
  obtain ⟨A, hA⟩ := exists_isMaxAb P
  intro h
  have h1 : A = ⊥ := le_bot_iff.mp (h ▸ hA.le_thompson)
  have h2 := maxAb_card_le hA (Subgroup.zpowers x) (Subgroup.zpowers_le.mpr hx) (by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [← zpow_add, ← zpow_add, add_comm])
  rw [h1, Subgroup.card_bot, Nat.card_zpowers] at h2
  have h3 := orderOf_pos x
  exact hx1 (orderOf_eq_one_iff.mp (by omega))

section Map

variable {G' : Type*} [Group G'] (f : G →* G') (hf : Function.Injective f)

include hf

lemma isMaxAb_map {P A : Subgroup G} : IsMaxAbelian (P.map f) (A.map f) ↔ IsMaxAbelian P A := by
  have hcomm : ∀ B : Subgroup G, B.map f ≤ Subgroup.centralizer (B.map f : Set G') ↔
      B ≤ Subgroup.centralizer (B : Set G) := by
    intro B
    constructor
    · intro h b hb
      refine Subgroup.mem_centralizer_iff.mpr fun a ha ↦ hf ?_
      rw [map_mul, map_mul]
      exact Subgroup.mem_centralizer_iff.mp (h ⟨b, hb, rfl⟩) _ ⟨a, ha, rfl⟩
    · rintro h _ ⟨b, hb, rfl⟩
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp (h hb) a ha]
  constructor
  · intro h
    refine ⟨(Subgroup.map_le_map_iff_of_injective hf).mp h.le, (hcomm A).mp h.le_centralizer, ?_⟩
    intro B hB hB'
    have h1 := h.card_le (B.map f) (Subgroup.map_mono hB) ((hcomm B).mpr hB')
    rwa [Subgroup.card_map_of_injective hf, Subgroup.card_map_of_injective hf] at h1
  · intro h
    refine ⟨Subgroup.map_mono h.le, (hcomm A).mpr h.le_centralizer, ?_⟩
    intro B hB hB'
    have h1 : B = (B.comap f).map f := by
      rw [Subgroup.map_comap_eq, inf_eq_right.mpr]
      exact hB.trans (Subgroup.map_le_range f P)
    rw [h1] at hB hB' ⊢
    have h2 := h.card_le (B.comap f) ((Subgroup.map_le_map_iff_of_injective hf).mp hB)
      ((hcomm _).mp hB')
    rwa [Subgroup.card_map_of_injective hf, Subgroup.card_map_of_injective hf]

/-- An injective homomorphism preserves Thompson subgroups in its image. -/
public lemma map_JJ (P : Subgroup G) : (JJ P).map f = JJ (P.map f) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun A hA ↦ ?_
    exact Subgroup.map_le_iff_le_comap.mp ((isMaxAb_map f hf).mpr hA).le_thompson
  · refine sSup_le fun B (hB : IsMaxAbelian (P.map f) B) ↦ ?_
    have h1 : B = (B.comap f).map f := by
      rw [Subgroup.map_comap_eq, inf_eq_right.mpr]
      exact hB.le.trans (Subgroup.map_le_range f P)
    rw [h1] at hB ⊢
    exact Subgroup.map_mono ((isMaxAb_map f hf).mp hB).le_thompson

end Map

/-- Elements normalizing a subgroup also normalize its center. -/
public lemma nz_le_ZZ (P : Subgroup G) : nz P ≤ nz (ZZ P) := fun g hg ↦
  Subgroup.mem_normalizer_iff_map_conj_eq.mpr (by
    rw [map_ZZ _ (MulAut.conj g).injective, Subgroup.mem_normalizer_iff_map_conj_eq.mp hg])

end PNilp

/-! ## Passage to quotients -/

namespace PNilp

open Subgroup
open scoped commutatorElement

section Quotient

variable {G G' : Type*} [Group G] [Group G'] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- For a homomorphism from a finite group and a prime `p`, if `f x` has order prime to `p`, it
has a lift of order prime to `p` in the subgroup generated by `x`. -/
public lemma exists_lift (f : G →* G') {x : G} (hx : p.Coprime (orderOf (f x))) :
    ∃ y : G, f y = f x ∧ p.Coprime (orderOf y) ∧ y ∈ Subgroup.zpowers x := by
  obtain ⟨k, hk⟩ := exists_pow_coprime (p := p) x
  have h1 : (p ^ k).Coprime (orderOf (f x)) := Nat.Coprime.pow_left k hx
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h1
  refine ⟨(x ^ p ^ k) ^ m, by rw [map_pow, map_pow, hm], ?_, ?_⟩
  · exact Nat.Coprime.coprime_dvd_right (orderOf_pow_dvd m) hk
  · exact pow_mem (pow_mem (Subgroup.mem_zpowers x) _) _

/-- For a prime `p` and a surjection from a finite group, `PNil p` for the preimage of a subgroup
implies `PNil p` for that subgroup. -/
public lemma pnil_of_comap (f : G →* G') (hf : Function.Surjective f) {K : Subgroup G'}
    (h : PNil p (K.comap f)) : PNil p K := by
  intro a ha b hb hap hbp
  obtain ⟨a₀, rfl⟩ := hf a
  obtain ⟨b₀, rfl⟩ := hf b
  obtain ⟨a₁, ha₁, ha₁p, -⟩ := exists_lift f hap
  obtain ⟨b₁, hb₁, hb₁p, -⟩ := exists_lift f hbp
  have h1 := h a₁ (by rw [Subgroup.mem_comap, ha₁]; exact ha) b₁
    (by rw [Subgroup.mem_comap, hb₁]; exact hb) ha₁p hb₁p
  rw [← ha₁, ← hb₁, ← map_mul]
  exact Nat.Coprime.coprime_dvd_right (orderOf_map_dvd f _) h1

end Quotient

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/- If the elements of order prime to `p` centralize a normal subgroup `D` with `p`-nilpotent
quotient, the group is `p`-nilpotent. -/
/-- For a prime `p` and a normal subgroup `D` of a finite group `G`, lift `PNil p` from `G ⧸ D` to
`G` if every element of `G` of order prime to `p` centralizes `D`. -/
public lemma pnil_of_centralize {D : Subgroup G} [D.Normal]
    (hq : PNil p (⊤ : Subgroup (G ⧸ D)))
    (hc : ∀ g : G, p.Coprime (orderOf g) → ∀ d ∈ D, g * d = d * g) : PNil p (⊤ : Subgroup G) := by
  intro a _ b _ ha hb
  let L : Subgroup G := Subgroup.closure {a, b}
  have haL : a ∈ L := Subgroup.subset_closure (by simp)
  have hbL : b ∈ L := Subgroup.subset_closure (by simp)
  have hLc : ∀ g ∈ L, ∀ d ∈ D, g * d = d * g := by
    intro g hg d hd
    have h1 : L ≤ Subgroup.centralizer {d} := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rcases hx with rfl | hx
      · exact (hc _ ha _ hd).symm
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact (hc _ hb _ hd).symm
    exact (Subgroup.mem_centralizer_iff.mp (h1 hg) d rfl).symm
  -- the image of `L` in the quotient has order prime to `p`
  have hLq : ∀ g ∈ L, p.Coprime (orderOf (QuotientGroup.mk' D g)) := by
    intro g hg
    have h1 : L ≤ (core p ⊤ hq).comap (QuotientGroup.mk' D) := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_map_dvd _ _) ha⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨mem_top _, Nat.Coprime.coprime_dvd_right (orderOf_map_dvd _ _) hb⟩
    exact (h1 hg).2
  -- the centre of `L` has index prime to `p`
  have hidx : p.Coprime (Subgroup.center L).index := by
    have h1 : D.subgroupOf L ≤ Subgroup.center L := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext (hLc y y.2 x (Subgroup.mem_subgroupOf.mp hx))
    refine Nat.Coprime.coprime_dvd_right (Subgroup.index_dvd_of_le h1) ?_
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hd
    rw [Subgroup.index_eq_card] at hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have h2 := hLq y y.2
    have h3 : orderOf (QuotientGroup.mk y : L ⧸ D.subgroupOf L) ∣
        orderOf (QuotientGroup.mk' D (y : G)) := by
      rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf, Subgroup.coe_pow, ← QuotientGroup.eq_one_iff,
        QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    rw [hx] at h3
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp h2 h3
  -- the transfer to the centre
  set m := (Subgroup.center L).index with hm
  let φ := MonoidHom.transferCenterPow L
  have hφ : ∀ x : L, ((φ x : Subgroup.center L) : L) = x ^ m := fun x ↦
    MonoidHom.transferCenterPow_apply x
  have h1 : ((⟨a, haL⟩ : L) * ⟨b, hbL⟩) ^ m = (⟨a, haL⟩ : L) ^ m * (⟨b, hbL⟩ : L) ^ m := by
    rw [← hφ, ← hφ, ← hφ, map_mul, Subgroup.coe_mul]
  have h2 : (a * b) ^ m = a ^ m * b ^ m := congrArg Subtype.val h1
  have h3 : Commute (a ^ m) (b ^ m) := by
    have := Subgroup.mem_center_iff.mp (φ ⟨a, haL⟩).2 ((⟨b, hbL⟩ : L) ^ m)
    rw [hφ] at this
    exact (congrArg Subtype.val this).symm
  have h4 : p.Coprime (orderOf ((a * b) ^ m)) := by
    rw [h2]
    exact Nat.Coprime.coprime_dvd_right h3.orderOf_mul_dvd_mul_orderOf
      (Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (orderOf_pow_dvd m) ha)
        (Nat.Coprime.coprime_dvd_right (orderOf_pow_dvd m) hb))
  rw [Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hd
  have h5 : p ∣ orderOf ((a * b) ^ m) := by
    rw [orderOf_pow]
    have h6 : p.Coprime ((orderOf (a * b)).gcd m) :=
      Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hidx
    refine h6.dvd_of_dvd_mul_left ?_
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp h4 h5

end PNilp

end NilpotentMaximal.Internal
