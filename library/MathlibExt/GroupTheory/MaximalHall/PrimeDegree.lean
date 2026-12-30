/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Subgroups in a faithful action of degree 31

In a group of order 9999360 acting faithfully on 31 points, a Sylow
31-subgroup has normalizer of order 155.
Transfer handles subgroups in which it is self-normalizing and rules out order
9765. This reduces the transitive case to restrictions on point stabilizers.
-/

namespace MaximalHall
open MulAction Subgroup

local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G X : Type*} [Group G] [Finite G]

/-- If a prime divides the order of a finite group but its square does not, every
Sylow subgroup for that prime has order equal to the prime. This is the
multiplicity-one case of `Sylow.card_eq_multiplicity`. -/
public theorem sylow_card_of_not_sq {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (hd : p ∣ Nat.card G) (hs : ¬ p ^ 2 ∣ Nat.card G) : Nat.card P = p := by
  have h₁ := hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hd
  have h₂ := mt (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hs
  rw [P.card_eq_multiplicity, show (Nat.card G).factorization p = 1 by omega, pow_one]

/-- Every group of order 160 has a nontrivial normal 2-subgroup, obtained from
the kernel of its action on the five left cosets of a Sylow 2-subgroup. -/
public theorem normal_two_of_card (hg : Nat.card G = 160) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsPGroup 2 N := by
  let P : Sylow 2 G := default
  have hp : Nat.card P = 32 := by rw [P.card_eq_multiplicity, hg]; decide +kernel
  have hi : P.index = 5 := by
    have he := P.card_mul_index
    rw [hp, hg] at he
    omega
  refine ⟨P.normalCore, inferInstance, ?_, P.isPGroup.to_le (normalCore_le _)⟩
  rw [normalCore_eq_ker]
  intro e
  have h := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp e)
  rw [hg, Nat.card_perm] at h
  change 160 ≤ Nat.factorial P.index at h
  rw [hi] at h
  exact (by decide : ¬ 160 ≤ Nat.factorial 5) h

variable [MulAction G X] [FaithfulSMul G X]

omit [Finite G] in
private theorem regular_action (P : Sylow 31 G) (hp : Nat.card P = 31) (hx : Nat.card X = 31) :
    IsPretransitive P X := by
  have move : ∃ g : P, ∃ x : X, g.val • x ≠ x := by
    by_contra! h
    have ht : (P : Subgroup G) = ⊥ := by
      apply bot_unique
      intro g hg
      rw [mem_bot]
      apply eq_of_smul_eq_smul (α := X)
      intro x
      rw [one_smul]
      exact h ⟨g, hg⟩ x
    rw [ht, card_bot] at hp
    contradiction
  obtain ⟨g, x, hg⟩ := move
  have hd : (stabilizer P x).index ∣ 31 :=
    (stabilizer P x).index_dvd_card.trans (dvd_of_eq hp)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hd with h | h
  · have hm : g ∈ stabilizer P x := by rw [index_eq_one.mp h]; exact mem_top g
    exact (hg hm).elim
  rw [index_stabilizer] at h
  apply (isPretransitive_iff_orbit_eq_univ x).mpr
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, hx, h])

omit [Finite G] in
private theorem self_centralizing (P : Sylow 31 G) (hp : Nat.card P = 31) (hx : Nat.card X = 31) :
    centralizer (P : Set G) = P := by
  have := isCyclic_of_prime_card hp
  have := regular_action P hp hx
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  apply le_antisymm _ (P : Subgroup G).le_centralizer
  intro g hg
  obtain ⟨a, ha⟩ := exists_smul_eq P x (g • x)
  have he : g = a.val := by
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨b, rfl⟩ := exists_smul_eq P x y
    change g • (b.val • x) = a.val • (b.val • x)
    rw [← mul_smul, ← hg b.val b.2, mul_smul, ← ha]
    change b • a • x = a • b • x
    rw [← mul_smul, ← mul_smul, mul_comm']
  exact he.symm ▸ a.2

private theorem conjugation_index {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hp : Nat.card P = p) :
    (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ∣ Nat.totient p := by
  have hcyc := isCyclic_of_prime_card hp
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcyc.card_mulAut, hp] at key
  exact key

private theorem normalizer_order (P : Sylow 31 G) (hg : Nat.card G = 9999360)
    (hx : Nat.card X = 31) : Nat.card (normalizer (P : Set G)) = 155 := by
  have hp := sylow_card_of_not_sq P (by rw [hg]; decide) (by rw [hg]; decide)
  have key := conjugation_index P hp
  rw [self_centralizing P hp hx] at key
  let N := normalizer (P : Set G)
  have hn : N.index % 31 = 1 := by
    have h := card_sylow_modEq_one (p := 31) (G := G)
    rw [Sylow.card_eq_index_normalizer P] at h
    exact h
  have he := relIndex_mul_card (P : Subgroup G) N
  rw [inf_eq_left.mpr (show (P : Subgroup G) ≤ N from le_normalizer), hp] at he
  have hd : P.relIndex N ≤ 30 := Nat.le_of_dvd (by decide : 0 < Nat.totient 31) key
  have eq := N.card_mul_index
  rw [hg, ← he, mul_comm _ 31, mul_assoc] at eq
  have h : P.relIndex N * N.index = 322560 := by omega
  have m := congrArg (fun x : ℕ => x % 31) h
  change P.relIndex N * N.index % 31 = 5 at m
  rw [Nat.mul_mod, hn, mul_one, Nat.mod_mod] at m
  change Nat.card N = 155
  omega

omit [Finite G] in
private theorem normal_transitive [IsPretransitive G X] (hx : Nat.card X = 31)
    {N : Subgroup G} [N.Normal] (hn : N ≠ ⊥) : IsPretransitive N X := by
  have := IsPreprimitive.of_prime_card (G := G) (show Nat.Prime (Nat.card X) by rw [hx]; decide)
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro h
  apply hn
  apply bot_unique
  intro g hg
  rw [mem_bot]
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  have hf : x ∈ fixedPoints N X := by rw [h]; trivial
  exact hf ⟨g, hg⟩

private theorem transfer31 (hx : Nat.card X = 31) (P : Sylow 31 G) (hp : Nat.card P = 31)
    (hn : normalizer (P : Set G) = P) : Nat.card G = 31 := by
  have := regular_action P hp hx
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq P x y
    exact ⟨g.val, hg⟩⟩
  have h : normalizer (P : Set G) ≤ centralizer (P : Set G) :=
    le_of_eq (hn.trans (self_centralizing P hp hx).symm)
  let K := (MonoidHom.transferSylow P h).ker
  have he : K = ⊥ := by
    by_contra hne
    have := normal_transitive hx hne
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
    have hd := (stabilizer K x).index_dvd_card
    rw [index_stabilizer_of_transitive, hx] at hd
    exact MonoidHom.not_dvd_card_ker_transferSylow P h hd
  have hi : K.index = 31 :=
    (MonoidHom.ker_transferSylow_isComplement' P h).symm.index_eq_card.trans hp
  simpa [he] using hi

-- In a subgroup, the normalizer embeds in the corresponding ambient normalizer.
private theorem inside (hg : Nat.card G = 9999360) (hx : Nat.card X = 31)
    (H : Subgroup G) (h : 31 ∣ Nat.card H) (P : Sylow 31 H) :
    Nat.card (normalizer (P : Set H)) = 155 ∨ Nat.card H = 31 := by
  have hp : Nat.card P = 31 := sylow_card_of_not_sq P h fun hd =>
    (by decide : ¬ 31 ^ 2 ∣ 9999360) (hd.trans (H.card_subgroup_dvd_card.trans (dvd_of_eq hg)))
  let Q := (P : Subgroup H).map H.subtype
  have hq : Nat.card Q = 31 := (card_map_of_injective H.subtype_injective).trans hp
  let S := Sylow.ofCard (p := 31) Q (by rw [hq, hg]; decide +kernel)
  have hN : Nat.card (normalizer (Q : Set G)) = 155 := normalizer_order S hg hx
  let N := normalizer (P : Set H)
  have hd : Nat.card N ∣ 155 := by
    rw [← hN, ← card_map_of_injective (K := N) H.subtype_injective]
    exact card_dvd_of_le (le_normalizer_map _)
  have hlo : 31 ∣ Nat.card N := hp ▸ card_dvd_of_le (show (P : Subgroup H) ≤ N from le_normalizer)
  obtain ⟨k, hk⟩ := hlo
  rw [hk, show 155 = 31 * 5 by rfl] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 31) hd) with h1 | h5
  · right
    exact transfer31 hx P hp
      (eq_of_le_of_card_ge le_normalizer (by change Nat.card N ≤ _; omega)).symm
  · left
    exact hk.trans (by rw [h5])

private theorem exclude_odd (hg : Nat.card G = 9999360) (hx : Nat.card X = 31)
    (H : Subgroup G) (hH : Nat.card H = 9765) : False := by
  let P : Sylow 5 H := default
  have hp := sylow_card_of_not_sq P (by rw [hH]; decide) (by rw [hH]; decide)
  have h : normalizer (P : Set H) ≤ centralizer (P : Set H) := by
    have hd : (centralizer (P : Set H)).relIndex (normalizer (P : Set H)) ∣ Nat.card H :=
      (relIndex_dvd_card ..).trans (card_subgroup_dvd_card _)
    rw [hH] at hd
    exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes (by decide) hd (conjugation_index P hp))
  let K := (MonoidHom.transferSylow P h).ker
  have hi : K.index = 5 :=
    (MonoidHom.ker_transferSylow_isComplement' P h).symm.index_eq_card.trans hp
  have he := K.card_mul_index
  rw [hi, hH] at he
  let L := K.map H.subtype
  have hl : Nat.card L = 1953 :=
    (card_map_of_injective H.subtype_injective).trans (by omega)
  let Q : Sylow 31 L := default
  have e := (normalizer (Q : Set L)).card_subgroup_dvd_card
  rcases inside hg hx L (by rw [hl]; decide) Q with hq | hq
  · rw [hl, hq] at e
    exact (by decide : ¬ 155 ∣ 1953) e
  · omega

private theorem possible_indices (n : ℕ) (hd : n ∣ 4032) (h : n % 31 = 1) :
    n = 1 ∨ n = 32 ∨ n = 63 ∨ n = 2016 := by
  have lim : n ≤ 4032 := Nat.le_of_dvd (by decide) hd
  let k := n / 31
  have hk : k < 131 := by unfold k; omega
  have hd' : 31 * k + 1 ∣ 4032 := by rwa [show 31 * k + 1 = n by unfold k; omega]
  have num : ∀ i : Fin 131, (31 * i.val + 1) ∣ 4032 →
      i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 65 := by decide +kernel
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 65 := num ⟨k, hk⟩ hd'
  unfold k at hc
  omega

/-- Let a group of order 9999360 act faithfully and transitively on 31 points.
In every proper transitive subgroup, suppose that each point stabilizer whose
order is divisible by 5 has order dividing 20160 and different from 160 and
10080. Then the group is simple and every transitive maximal subgroup has
order 155. -/
public theorem prime_degree_reduction [IsPretransitive G X] (hg : Nat.card G = 9999360)
    (hx : Nat.card X = 31)
    (stabs : ∀ H : Subgroup G, H ≠ ⊤ → IsPretransitive H X → ∀ x : X,
      5 ∣ Nat.card (stabilizer H x) →
      Nat.card (stabilizer H x) ∣ 20160 ∧ Nat.card (stabilizer H x) ≠ 160 ∧
        Nat.card (stabilizer H x) ≠ 10080) :
    IsSimpleGroup G ∧ ∀ H : Subgroup G, IsCoatom H → IsPretransitive H X → Nat.card H = 155 := by
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card X)).1
  have small (H : Subgroup G) (ht : H ≠ ⊤) (tr : IsPretransitive H X) :
      (Nat.card H = 31 ∨ Nat.card H = 155) ∧
        ∃ P : Sylow 31 H, H ≤ normalizer (P.map H.subtype : Set G) ∧
          Nat.card (normalizer (P.map H.subtype : Set G)) = 155 := by
    let P : Sylow 31 H := default
    let N := normalizer (P : Set H)
    have hK := (stabilizer H x).card_mul_index
    rw [index_stabilizer_of_transitive, hx] at hK
    have hd : 31 ∣ Nat.card H := ⟨_, hK.symm.trans (mul_comm _ _)⟩
    have hP : Nat.card P = 31 := sylow_card_of_not_sq P hd fun hdiv =>
      (by decide : ¬ 31 ^ 2 ∣ 9999360)
        (hdiv.trans (H.card_subgroup_dvd_card.trans (dvd_of_eq hg)))
    have he := N.card_mul_index
    have hm : N.index % 31 = 1 := by
      have h := card_sylow_modEq_one (p := 31) (G := H)
      rw [Sylow.card_eq_index_normalizer P] at h
      exact h
    have hsmall : (Nat.card H = 31 ∨ Nat.card H = 155) ∧ N.index = 1 := by
      rcases inside hg hx H hd P with hn | hn
      · change Nat.card N = 155 at hn
        rw [hn] at he
        obtain ⟨hdiv, h₁, h₂⟩ := stabs H ht tr x (by omega)
        have eq : Nat.card (stabilizer H x) = 5 * N.index := by omega
        rw [eq, show 20160 = 5 * 4032 by rfl] at hdiv
        rcases possible_indices _ (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv) hm with
          h | h | h | h
        · exact ⟨.inr (by omega), h⟩
        · omega
        · exact (exclude_odd hg hx H (by omega)).elim
        · omega
      · have d : 31 ∣ Nat.card N :=
          hP ▸ card_dvd_of_le (show (P : Subgroup H) ≤ N from le_normalizer)
        have l := Nat.le_of_dvd (Nat.card_pos) d
        have ge : Nat.card N * 1 ≤ Nat.card N * N.index :=
          Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero (by omega))
        exact ⟨.inl hn, Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card N from Nat.card_pos)
          (by rw [mul_one]; omega)⟩
    refine ⟨hsmall.1, P, ?_, ?_⟩
    · have e : N = ⊤ := index_eq_one.mp hsmall.2
      have le : N.map H.subtype ≤ normalizer (P.map H.subtype : Set G) := le_normalizer_map _
      rwa [e, Subgroup.map_top, H.range_subtype] at le
    · let Q := Sylow.ofCard (p := 31) (P.map H.subtype) (by
        rw [card_map_of_injective H.subtype_injective, hP, hg]; decide +kernel)
      exact normalizer_order Q hg hx
  constructor
  · have : Nontrivial G := by
      by_contra! hs
      have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩
      omega
    constructor
    intro H n
    by_cases h : H = ⊥
    · exact .inl h
    right
    by_contra ht
    obtain ⟨_, P, hle, hcard⟩ := small H ht (normal_transitive hx h)
    have e := P.normalizer_sup_eq_top
    rw [sup_eq_left.mpr hle] at e
    rw [e, card_top] at hcard
    omega
  · intro H h tr
    obtain ⟨_, P, hle, hcard⟩ := small H h.1 tr
    have ne : normalizer (P.map H.subtype : Set G) ≠ ⊤ := by
      intro he
      rw [he, card_top] at hcard
      omega
    exact (congrArg (fun K : Subgroup G => Nat.card K)
      (hle.eq_or_lt.resolve_right (fun hlt => ne (h.2 _ hlt)))).trans hcard

end MaximalHall
