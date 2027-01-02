/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Torsion
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A torsion condition which passes to small cancellation quotients

`Good G` says that every nontrivial element `t` of finite order has odd prime order and that an
element which conjugates a nontrivial power of `t` to a power of `t` is itself a power of `t`.

* `Good.of_finite`: a finite group with this property is cyclic. The Sylow subgroup for the least
  prime divisor of the order is cyclic, and it has a normal complement by Burnside's transfer
  theorem. If the complement is trivial, the group is this Sylow subgroup. Otherwise the complement
  is cyclic by induction, and its generator generates the whole group.
* `Good.infinite`: hence a group with this property which is not commutative is infinite.
* `SCR.good`: the property passes from a hyperbolic group to its small cancellation quotients in
  the two cases that the construction uses, where `E` is cyclic and either `R₀ = E`, or `B = E` and
  `R₀` contains the `P`-th powers of `E` for an odd prime `P`.
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

/-- Nontrivial elements of finite order have odd prime order and generate malnormal subgroups. -/
structure Good (G : Type*) [Group G] : Prop where
  /-- Nontrivial elements of finite order have odd prime order. -/
  prime : ∀ t : G, t ≠ 1 → IsOfFinOrder t → (orderOf t).Prime ∧ orderOf t ≠ 2
  /-- An element which conjugates a nontrivial power of `t` to a power of `t` is a power of `t`. -/
  maln : ∀ t g : G, t ≠ 1 → IsOfFinOrder t → ∀ k l : ℕ, t ^ k ≠ 1 → g * t ^ k * g⁻¹ = t ^ l →
    g ∈ Subgroup.zpowers t

namespace Good

/-- An element which conjugates `t ≠ 1` of finite order to a power of `t` is a power of `t`. -/
theorem maln' {G : Type*} [Group G] (H : Good G) {t g : G} (ht : t ≠ 1) (hf : IsOfFinOrder t)
    (h : g * t * g⁻¹ ∈ Subgroup.zpowers t) : g ∈ Subgroup.zpowers t := by
  rw [← hf.mem_powers_iff_mem_zpowers] at h
  obtain ⟨l, hl⟩ := h
  exact H.maln t g ht hf 1 l (by simpa using ht) (by simpa using hl.symm)

/-- The torsion condition `Good` passes to subgroups. -/
theorem subgroup {G : Type*} [Group G] (H : Good G) (K : Subgroup G) : Good K where
  prime := by
    intro t ht hf
    have h1 : (t : G) ≠ 1 := fun e => ht (Subtype.ext e)
    have h2 : IsOfFinOrder (t : G) := by
      rw [← Submonoid.isOfFinOrder_coe] at hf
      exact hf
    have := H.prime t h1 h2
    rwa [Subgroup.orderOf_coe] at this
  maln := by
    intro t g ht hf k l h1 h2
    have h3 : (t : G) ≠ 1 := fun e => ht (Subtype.ext e)
    have h4 : IsOfFinOrder (t : G) := by
      rw [← Submonoid.isOfFinOrder_coe] at hf
      exact hf
    have := H.maln t g h3 h4 k l (fun e => h1 (Subtype.ext (by simpa using e)))
      (by simpa using congrArg Subtype.val h2)
    obtain ⟨n, hn⟩ := this
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- A finite group with the torsion condition `Good` is cyclic. -/
theorem of_finite : ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → Good G →
    ∃ t : G, ∀ g, g ∈ Subgroup.zpowers t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn H
    classical
    by_cases hG : Subsingleton G
    · exact ⟨1, fun g => by rw [Subsingleton.elim g 1]; exact one_mem _⟩
    rw [not_subsingleton_iff_nontrivial] at hG
    have hcard : Nat.card G ≠ 1 := Finite.one_lt_card.ne'
    set p := (Nat.card G).minFac with hp
    have : Fact p.Prime := ⟨Nat.minFac_prime hcard⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hPn : Nontrivial P := by
      have : p ∣ Nat.card P := P.dvd_card_of_dvd_card (Nat.minFac_dvd _)
      have h2 : Nat.card P ≠ 1 := fun e => by
        rw [e] at this
        exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 this)
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      exact h2 (Nat.card_eq_one_iff_unique.2 ⟨hc, ⟨1⟩⟩)
    have := P.isPGroup.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
    set y : G := ((z : P) : G) with hy
    have hy1 : y ≠ 1 := fun e => hz (Subtype.ext (Subtype.ext e))
    have hyf : IsOfFinOrder y := isOfFinOrder_of_finite y
    have hyP : y ∈ P := (z : P).2
    have hPz : ∀ g : G, g ∈ P ↔ g ∈ Subgroup.zpowers y := by
      intro g
      constructor
      · intro hg
        refine H.maln' hy1 hyf ?_
        have h1 := (Subgroup.mem_center_iff.1 z.2) ⟨g, hg⟩
        have h2 : g * y = y * g := congrArg Subtype.val h1
        rw [h2, mul_inv_cancel_right]
        exact Subgroup.mem_zpowers y
      · intro hg
        exact (Subgroup.zpowers_le.2 hyP) hg
    have hN : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G) := by
      intro g hg
      have h1 : g * y * g⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.1 hg y).1 hyP
      have h2 := H.maln' hy1 hyf ((hPz _).1 h1)
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      obtain ⟨i, rfl⟩ := (hPz x).1 hx
      obtain ⟨j, rfl⟩ := h2
      change y ^ i * y ^ j = y ^ j * y ^ i
      rw [← zpow_add, ← zpow_add, add_comm]
    have hK := MonoidHom.ker_transferSylow_isComplement' P hN
    set K := (MonoidHom.transferSylow P hN).ker with hKdef
    have hKc := hK.card_mul_card
    have hPc : 1 < Nat.card P := Finite.one_lt_card
    have hKpos : 0 < Nat.card K := Nat.card_pos
    obtain ⟨u, hu⟩ := ih (Nat.card K) (by rw [← hn, ← hKc]; exact lt_mul_of_one_lt_right hKpos hPc)
      K rfl (H.subgroup K)
    have hKu : ∀ g : G, g ∈ K → g ∈ Subgroup.zpowers (u : G) := by
      intro g hg
      obtain ⟨i, hi⟩ := hu ⟨g, hg⟩
      exact ⟨i, by simpa using congrArg Subtype.val hi⟩
    by_cases hu1 : (u : G) = 1
    · have hK1 : Nat.card K = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨1⟩⟩
        have h1 := hKu a a.2
        have h2 := hKu b b.2
        rw [hu1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h1 h2
        rw [h1, h2]
      rw [hK1, one_mul] at hKc
      have hPt : (P : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq _ hKc
      refine ⟨y, fun g => (hPz g).1 ?_⟩
      change g ∈ (P : Subgroup G)
      rw [hPt]
      exact Subgroup.mem_top g
    · refine ⟨u, fun g => H.maln' hu1 (isOfFinOrder_of_finite _) (hKu _ ?_)⟩
      have : K.Normal := MonoidHom.normal_ker _
      exact this.conj_mem u u.2 g

/-- A nonabelian group with the torsion condition `Good` is infinite. -/
theorem infinite {G : Type u} [Group G] (H : Good G) {a b : G} (hab : a * b ≠ b * a) :
    Infinite G := by
  by_contra hc
  rw [not_infinite_iff_finite] at hc
  obtain ⟨t, ht⟩ := of_finite _ G rfl H
  obtain ⟨i, rfl⟩ := ht a
  obtain ⟨j, rfl⟩ := ht b
  apply hab
  change t ^ i * t ^ j = t ^ j * t ^ i
  rw [← zpow_add, ← zpow_add, add_comm]

/-- Conjugation invariance of the malnormality condition. -/
private theorem conj_aux {G : Type*} [Group G] {s x : G}
    (hs : ∀ g : G, ∀ k l : ℕ, s ^ k ≠ 1 → g * s ^ k * g⁻¹ = s ^ l → g ∈ Subgroup.zpowers s) :
    ∀ g : G, ∀ k l : ℕ, (x * s * x⁻¹) ^ k ≠ 1 →
      g * (x * s * x⁻¹) ^ k * g⁻¹ = (x * s * x⁻¹) ^ l → g ∈ Subgroup.zpowers (x * s * x⁻¹) := by
  intro g k l h1 h2
  rw [conj_pow] at h1 h2
  rw [conj_pow] at h2
  have h3 : s ^ k ≠ 1 := fun e => h1 (by simp [e])
  have h4 := hs (x⁻¹ * g * x) k l h3 (by
    have := congrArg (fun y => x⁻¹ * y * x) h2
    simpa [mul_assoc] using this)
  obtain ⟨n, hn⟩ := h4
  refine ⟨n, ?_⟩
  change (x * s * x⁻¹) ^ n = g
  rw [conj_zpow]
  have hn' : s ^ n = x⁻¹ * g * x := hn
  rw [hn']
  group

end Good

namespace SCR

open SC

variable {G : Type u} [Group G] {ℓ : Len G} {E R₀ : Subgroup G} {B : Set G} {C L : ℕ}

set_option quotPrecheck false in
local notation "D'" => Len.D (Len.quot ℓ (N R₀))

/-- The torsion condition `Good` passes to the small cancellation quotients used in `step_one`. -/
theorem good {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (hC : 1 ≤ C) (h : SCR ℓ E R₀ B C L)
    (hG : Good G) (htf : ∀ e ∈ E, IsOfFinOrder e → e = 1)
    (mal : ∀ k : G, ∀ e ∈ E, e ≠ 1 → k * e * k⁻¹ ∈ E → k ∈ E)
    (hcomm : ∀ e ∈ E, ∀ e' ∈ E, e * e' = e' * e)
    (hshort : ∀ t : G, IsOfFinOrder t → ∃ x : G, ∀ j : ℕ, ℓ.D 1 (x⁻¹ * t ^ j * x) ≤ C)
    {P : ℕ} (hP : P = 1 ∨ (P.Prime ∧ P ≠ 2 ∧ B = (E : Set G)))
    (hPE : ∀ e ∈ E, e ^ P ∈ R₀) (hcyc : ∃ c ∈ E, ∀ e ∈ E, e ∈ Subgroup.zpowers c) :
    Good (G ⧸ N R₀) := by
  classical
  have hEN : ∀ e ∈ E, ((e : G) : G ⧸ N R₀) ^ P = 1 := by
    intro e he
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (hPE e he)
  -- classification of the torsion elements
  have cls : ∀ q : G ⧸ N R₀, q ≠ 1 → IsOfFinOrder q → ∃ x : G ⧸ N R₀, ∃ t : G,
      q = x * (t : G ⧸ N R₀) * x⁻¹ ∧ (IsOfFinOrder t ∨ t ∈ E) := by
    intro q hq hf
    have hex : ∃ n, ∃ t : G, (∃ x : G ⧸ N R₀, q = x * (t : G ⧸ N R₀) * x⁻¹) ∧ ℓ.D 1 t = n := by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨_, t, ⟨1, by simp⟩, rfl⟩
    obtain ⟨t, ⟨x, hx⟩, htn⟩ := Nat.find_spec hex
    have hminn : ∀ t' : G, (∃ x : G ⧸ N R₀, q = x * (t' : G ⧸ N R₀) * x⁻¹) →
        ℓ.D 1 t ≤ ℓ.D 1 t' := by
      intro t' ht'
      rw [htn]
      exact Nat.find_min' hex ⟨t', ht', rfl⟩
    by_cases htf' : IsOfFinOrder t
    · exact ⟨x, t, hx, Or.inl htf'⟩
    have hmem : t ^ orderOf q ∈ N R₀ := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      have h1 : (t : G ⧸ N R₀) = x⁻¹ * q * x := by rw [hx]; group
      rw [h1]
      have h2 := conj_pow (i := orderOf q) (a := x⁻¹) (b := q)
      rw [inv_inv] at h2
      rw [h2, pow_orderOf_eq_one]
      simp
    have hne : t ^ orderOf q ≠ 1 := by
      intro e
      exact htf' (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hf.orderOf_pos, e⟩)
    obtain ⟨g, hg⟩ := h.stab H hδ hC (t := t) (m := orderOf q) (fun y => by
      obtain ⟨v, hv1, hv2⟩ := exists_lift ℓ (N R₀) 1 ((y⁻¹ * (t * y) : G) : G ⧸ N R₀)
      have h1 := hminn v ⟨x * (y : G ⧸ N R₀), by
        rw [hv1, hx]
        simp [mul_assoc]⟩
      rw [hv2] at h1
      have h2 := quot_mul (ℓ := ℓ) (R₀ := R₀) y 1 (y⁻¹ * (t * y))
      rw [mul_one, mul_inv_cancel_left] at h2
      rw [h2]
      exact h1) hmem hne
    exact ⟨x * (g : G ⧸ N R₀), g⁻¹ * t * g, by rw [hx]; simp [mul_assoc], Or.inr hg⟩
  have hprime : ∀ e ∈ E, (e : G ⧸ N R₀) ≠ 1 →
      (P.Prime ∧ P ≠ 2 ∧ B = (E : Set G)) ∧ orderOf (e : G ⧸ N R₀) = P := by
    intro e he hne
    rcases hP with hP | hP
    · exfalso
      have := hEN e he
      rw [hP, pow_one] at this
      exact hne this
    · refine ⟨hP, ?_⟩
      have := Fact.mk hP.1
      exact orderOf_eq_prime (hEN e he) hne
  constructor
  · intro q hq hf
    obtain ⟨x, t, rfl, ht⟩ := cls q hq hf
    have hne : (t : G ⧸ N R₀) ≠ 1 := fun e => hq (by simp [e])
    have ho : orderOf (x * (t : G ⧸ N R₀) * x⁻¹) = orderOf (t : G ⧸ N R₀) := by
      have := MulEquiv.orderOf_eq (MulAut.conj x) (t : G ⧸ N R₀)
      simpa using this
    rw [ho]
    rcases ht with ht | ht
    · have ht1 : t ≠ 1 := fun e => hne (by rw [e]; rfl)
      obtain ⟨h1, h2⟩ := hG.prime t ht1 ht
      have := Fact.mk h1
      have h3 : orderOf (t : G ⧸ N R₀) = orderOf t := by
        refine orderOf_eq_prime ?_ hne
        rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one]
        rfl
      rw [h3]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hprime t ht hne
      rw [h2]
      exact ⟨h1.1, h1.2.1⟩
  · intro q g hq hf
    obtain ⟨x, t, rfl, ht⟩ := cls q hq hf
    refine Good.conj_aux ?_ g
    have hne : (t : G ⧸ N R₀) ≠ 1 := fun e => hq (by simp [e])
    clear g hf hq
    rcases ht with ht | ht
    · -- torsion elements of `G`
      obtain ⟨y, hy⟩ := hshort t ht
      have ht1 : t ≠ 1 := fun e => hne (by rw [e]; rfl)
      set t₁ := y⁻¹ * t * y with ht₁
      have hy' : ∀ j : ℕ, y⁻¹ * t ^ j * y = t₁ ^ j := by
        intro j
        have := conj_pow (i := j) (a := y⁻¹) (b := t)
        rw [inv_inv] at this
        rw [ht₁, this]
      have e1 : t = y * t₁ * y⁻¹ := by rw [ht₁]; group
      have ht₁f : IsOfFinOrder t₁ := by
        obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
        refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
        rw [← hy', hn']
        simp
      have ht₁1 : t₁ ≠ 1 := fun e => ht1 (by rw [e1, e]; simp)
      have e2 : (t : G ⧸ N R₀) = (y : G ⧸ N R₀) * (t₁ : G ⧸ N R₀) * (y : G ⧸ N R₀)⁻¹ := by
        conv_lhs => rw [e1]
        rfl
      rw [e2]
      refine Good.conj_aux ?_
      intro g k l h1 h2
      obtain ⟨v, rfl, hv⟩ := exists_lift ℓ (N R₀) 1 g
      have hn : v * t₁ ^ k * v⁻¹ * (t₁ ^ l)⁻¹ ∈ N R₀ := by
        rw [← QuotientGroup.eq_one_iff]
        have : ((v * t₁ ^ k * v⁻¹ * (t₁ ^ l)⁻¹ : G) : G ⧸ N R₀) =
          (v : G ⧸ N R₀) * (t₁ : G ⧸ N R₀) ^ k * (v : G ⧸ N R₀)⁻¹ * ((t₁ : G ⧸ N R₀) ^ l)⁻¹ := rfl
        rw [this, h2, mul_inv_cancel]
      by_cases hn1 : v * t₁ ^ k * v⁻¹ * (t₁ ^ l)⁻¹ = 1
      · have h3 := hG.maln t₁ v ht₁1 ht₁f k l
          (fun e => h1 (by rw [← QuotientGroup.mk_pow, e]; rfl)) (mul_inv_eq_one.1 hn1)
        obtain ⟨n, hn⟩ := h3
        exact ⟨n, by rw [← hn]; rfl⟩
      · exfalso
        obtain ⟨z, hz⟩ := h.flip_short (by rw [← hy']; exact hy k) (by rw [← hy']; exact hy l)
          hv.le hn hn1
        have h3 : z⁻¹ * (v * t₁ ^ k * v⁻¹) * z = 1 := by
          refine htf _ hz ?_
          obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 ht₁f
          refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
          have e3 : z⁻¹ * (v * t₁ ^ k * v⁻¹) * z = (z⁻¹ * v) * t₁ ^ k * (z⁻¹ * v)⁻¹ := by group
          rw [e3, conj_pow, ← pow_mul, mul_comm, pow_mul, hn', one_pow]
          simp
        have h4 : t₁ ^ k = 1 := by
          have : t₁ ^ k = v⁻¹ * z * (z⁻¹ * (v * t₁ ^ k * v⁻¹) * z) * z⁻¹ * v := by group
          rw [this, h3]
          group
        exact h1 (by rw [← QuotientGroup.mk_pow, h4]; rfl)
    · -- the new torsion elements
      obtain ⟨⟨hPp, hP2, hB⟩, hord⟩ := hprime t ht hne
      have := Fact.mk hPp
      intro g k l h1 h2
      have h1B : (1 : G) ∈ B := by rw [hB]; exact one_mem E
      obtain ⟨ρ₁, hρ₁, hd₁⟩ := h.half₀ 1 h1B (t ^ k) (by rw [hB]; exact pow_mem ht k)
      obtain ⟨ρ₂, hρ₂, hd₂⟩ := h.half₀ 1 h1B (t ^ l) (by rw [hB]; exact pow_mem ht l)
      have m1 : ((ρ₁ * t ^ k : G) : G ⧸ N R₀) = (t : G ⧸ N R₀) ^ k :=
        mk_mul_of_mem _ (Subgroup.subset_normalClosure hρ₁) _
      have m2 : ((ρ₂ * t ^ l : G) : G ⧸ N R₀) = (t : G ⧸ N R₀) ^ l :=
        mk_mul_of_mem _ (Subgroup.subset_normalClosure hρ₂) _
      have he₁ : ρ₁ * t ^ k ∈ E := mul_mem (h.le hρ₁) (pow_mem ht k)
      have he₂ : ρ₂ * t ^ l ∈ E := mul_mem (h.le hρ₂) (pow_mem ht l)
      -- a shortest element of the double coset
      have hex : ∃ n, ∃ v : G, (∃ a ∈ E, ∃ b ∈ E,
          (v : G ⧸ N R₀) = (a : G ⧸ N R₀) * g * (b : G ⧸ N R₀)) ∧ ℓ.D 1 v = n := by
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective g
        refine ⟨_, v, ⟨1, one_mem _, 1, one_mem _, ?_⟩, rfl⟩
        rw [QuotientGroup.mk_one, one_mul, mul_one]
      obtain ⟨v, ⟨a, ha, b, hb, hv⟩, hvn⟩ := Nat.find_spec hex
      have hmin : ∀ e ∈ E, ∀ e' ∈ E,
          ℓ.D 1 v ≤ D' (e : G ⧸ N R₀) ((v * e' : G) : G ⧸ N R₀) := by
        intro e he e' he'
        obtain ⟨w, hw1, hw2⟩ := exists_lift ℓ (N R₀) 1 ((e⁻¹ * (v * e') : G) : G ⧸ N R₀)
        have h3 := quot_mul (ℓ := ℓ) (R₀ := R₀) e 1 (e⁻¹ * (v * e'))
        rw [mul_one, mul_inv_cancel_left] at h3
        rw [h3, ← hw2, hvn]
        refine Nat.find_min' hex ⟨w, ⟨e⁻¹ * a, mul_mem (inv_mem he) ha, b * e', mul_mem hb he', ?_⟩,
          rfl⟩
        rw [hw1]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hv]
        simp only [mul_assoc]
      have comE : ∀ e ∈ E, ∀ e' ∈ E, (e : G ⧸ N R₀) * (e' : G ⧸ N R₀) = e' * e := by
        intro e he e' he'
        rw [← QuotientGroup.mk_mul, hcomm e he e' he', QuotientGroup.mk_mul]
      have hn : v * (ρ₁ * t ^ k) * v⁻¹ * (ρ₂ * t ^ l)⁻¹ ∈ N R₀ := by
        rw [← QuotientGroup.eq_one_iff]
        have e1 : ((v * (ρ₁ * t ^ k) * v⁻¹ * (ρ₂ * t ^ l)⁻¹ : G) : G ⧸ N R₀) =
          (v : G ⧸ N R₀) * ((ρ₁ * t ^ k : G) : G ⧸ N R₀) * (v : G ⧸ N R₀)⁻¹ *
            ((ρ₂ * t ^ l : G) : G ⧸ N R₀)⁻¹ := rfl
        rw [e1, hv, mul_inv_eq_one]
        have e2 : (a : G ⧸ N R₀) * g * (b : G ⧸ N R₀) * ((ρ₁ * t ^ k : G) : G ⧸ N R₀) *
            ((a : G ⧸ N R₀) * g * (b : G ⧸ N R₀))⁻¹ =
            (a : G ⧸ N R₀) * g * ((b : G ⧸ N R₀) * ((ρ₁ * t ^ k : G) : G ⧸ N R₀) *
              (b : G ⧸ N R₀)⁻¹) * g⁻¹ * (a : G ⧸ N R₀)⁻¹ := by group
        rw [e2, comE b hb _ he₁, mul_inv_cancel_right, m1]
        have e3 : (a : G ⧸ N R₀) * g * (t : G ⧸ N R₀) ^ k * g⁻¹ * (a : G ⧸ N R₀)⁻¹ =
            (a : G ⧸ N R₀) * (g * (t : G ⧸ N R₀) ^ k * g⁻¹) * (a : G ⧸ N R₀)⁻¹ := by group
        rw [e3, h2, ← m2, comE a ha _ he₂, mul_inv_cancel_right]
      have he1 : ρ₁ * t ^ k ≠ 1 := fun e => h1 (by rw [← m1, e]; rfl)
      by_cases hvE : v ∈ E
      · -- then `g` lies in the image of `E`, which `t` generates
        obtain ⟨c, hc, hgen⟩ := hcyc
        have hg : g = ((a⁻¹ * v * b⁻¹ : G) : G ⧸ N R₀) := by
          have : ((a⁻¹ * v * b⁻¹ : G) : G ⧸ N R₀) =
            (a : G ⧸ N R₀)⁻¹ * (v : G ⧸ N R₀) * (b : G ⧸ N R₀)⁻¹ := rfl
          rw [this, hv]
          group
        have hcE : ∀ e ∈ E, (e : G ⧸ N R₀) ∈ Subgroup.zpowers (c : G ⧸ N R₀) := by
          intro e he
          obtain ⟨n, hn⟩ := hgen e he
          exact ⟨n, by rw [← hn]; rfl⟩
        have hc1 : (c : G ⧸ N R₀) ≠ 1 := by
          intro e
          apply hne
          have := hcE t ht
          rwa [e, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
        have hco := (hprime c hc hc1).2
        have hle : Subgroup.zpowers (t : G ⧸ N R₀) ≤ Subgroup.zpowers (c : G ⧸ N R₀) :=
          Subgroup.zpowers_le.2 (hcE t ht)
        have hfc : Finite (Subgroup.zpowers (c : G ⧸ N R₀)) := by
          refine Nat.finite_of_card_ne_zero ?_
          rw [Nat.card_zpowers, hco]
          exact hPp.ne_zero
        have heq : Subgroup.zpowers (t : G ⧸ N R₀) = Subgroup.zpowers (c : G ⧸ N R₀) :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hco, hord])
        rw [heq, hg]
        exact hcE _ (mul_mem (mul_mem (inv_mem ha) hvE) (inv_mem hb))
      · exact (h.flip_axis hB mal he₁ he₂ he1 hvE hd₁ hd₂ hmin hn).elim

end SCR

end PrimeOrderSubgroups
