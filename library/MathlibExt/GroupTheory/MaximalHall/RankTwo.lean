/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MaximalHall.SmallTables
public import MathlibExt.GroupTheory.MaximalHall.PrimeDegree
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.GroupTheory.IndexNormal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Maximal subgroups in the two rank-two examples

A subgroup of prime index contains conjugates of the subgroups of prime power
order for the other primes. For a normal subgroup of a maximal subgroup we
can also test its normalizer, both in the whole simple group and in a conjugate
of the subgroup of prime index. Transfer supplies normal subgroups for the
cases of orders 12 and 30.
-/

namespace MaximalHall
open Subgroup MulAction Matrix

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

-- A fixed coset gives a conjugate containing the given p-group.
omit [Finite G] in
private theorem container (P U : Subgroup G) (hP : IsPGroup p P) (h : ¬ p ∣ U.index) :
    ∃ V : Subgroup G, P ≤ V ∧ Nat.card V = Nat.card U := by
  obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ U) h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨U.map (MulAut.conj g).toMonoidHom, ?_, card_map_of_injective (MulAut.conj g).injective⟩
  intro u hu
  have he : (g : G ⧸ U) = ↑(u * g) := (hx (⟨u, hu⟩ : P)).symm
  exact ⟨g⁻¹ * (u * g), QuotientGroup.eq.mp he, by simp [MulAut.conj_apply, ← mul_assoc]⟩

private theorem avoid_power {M U : Subgroup G} (hm : IsCoatom M) (hu : U ≠ ⊤)
    (lt : Nat.card M < Nat.card U) (nd : ¬ p ∣ U.index) {k : ℕ}
    (h : Nat.card M = p ^ k) : False := by
  obtain ⟨V, le, hc⟩ := container M U (IsPGroup.of_card h) nd
  have hlt : M < V := le.lt_of_ne fun e => by rw [e, hc] at lt; exact lt.false
  exact hu (U.eq_top_of_card_eq (hc.symm.trans (by rw [hm.2 V hlt, card_top])))

/-- For a Sylow subgroup of a finite group, combine `Sylow.card_dvd_index` and
`card_sylow_modEq_one` to bound the Sylow number by divisibility and congruence. -/
private theorem sylow_bound (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ P.index ∧ Nat.card (Sylow p G) % p = 1 := by
  have he := card_sylow_modEq_one (p := p) (G := G)
  exact ⟨P.card_dvd_index, Eq.trans he (Nat.mod_eq_of_lt hp.out.one_lt)⟩

private theorem normal_of_small_index (P : Sylow p G) (h : P.index ≤ p) :
    (P : Subgroup G).Normal := by
  obtain ⟨hd, he⟩ := sylow_bound P
  have hle := (Nat.le_of_dvd Subgroup.index_pos hd).trans h
  have eq : Nat.card (Sylow p G) = 1 := by
    rcases hle.eq_or_lt with e | lt
    · rw [e, Nat.mod_self] at he
      contradiction
    · exact (Nat.mod_eq_of_lt lt).symm.trans he
  have := (Nat.card_eq_one_iff_unique.mp eq).1
  exact Sylow.normal_of_subsingleton P

-- The order-30 case has a normal complement of order 15, with a unique Sylow 5.
private theorem normal_five (h : Nat.card G = 30) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  let T : Sylow 2 G := default
  have ht : Nat.card T = 2 := by rw [T.card_eq_multiplicity, h]; decide +kernel
  have cent := IsCyclic.normalizer_le_centralizer (P := T) (by rw [h]; decide)
    (isCyclic_of_prime_card ht)
  let K := (MonoidHom.transferSylow T cent).ker
  have hk : Nat.card K = 15 := by
    have hi : K.index = 2 :=
      (MonoidHom.ker_transferSylow_isComplement' T cent).symm.index_eq_card.trans ht
    have he := K.card_mul_index
    rw [hi, h] at he
    omega
  let P : Sylow 5 K := default
  have hp : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hk]; decide +kernel
  have : (P : Subgroup K).Normal := normal_of_small_index P (by
    rw [index_eq_card_div, hk, hp]; decide)
  refine ⟨P.map K.subtype, normalizer_eq_top_iff.mp ?_,
    (card_map_of_injective K.subtype_injective).trans hp⟩
  have le := le_normalizer_map (H := (P : Subgroup K)) K.subtype
  rw [normalizer_eq_top, Subgroup.map_top, K.range_subtype] at le
  exact (sup_eq_left.mpr le).symm.trans P.normalizer_sup_eq_top

variable [IsSimpleGroup G] {M : Subgroup G}

omit [Finite G] in
private theorem normalizer_eq (hm : IsCoatom M) (N : Subgroup M) [N.Normal]
    (hne : Nat.card N ≠ 1) : normalizer (N.map M.subtype : Set G) = M := by
  have le := le_normalizer_map (H := N) M.subtype
  rw [normalizer_eq_top, Subgroup.map_top, M.range_subtype] at le
  rcases le.eq_or_lt with he | lt
  · exact he.symm
  have := normalizer_eq_top_iff.mp (hm.2 _ lt)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map M.subtype) with e | e
  · have hc := card_map_of_injective (K := N) M.subtype_injective
    rw [e, card_bot] at hc
    exact (hne hc.symm).elim
  · exact (hm.1 (top_unique (e ▸ map_subtype_le N))).elim

private theorem index_congruence (hm : IsCoatom M) (N : Subgroup M) [N.Normal]
    (hn : Nat.card N = p) (hs : ¬ p ^ 2 ∣ Nat.card G) : M.index % p = 1 := by
  have hc : Nat.card (N.map M.subtype) = p := (card_map_of_injective M.subtype_injective).trans hn
  have hd : p ∣ Nat.card G := hc ▸ card_subgroup_dvd_card (N.map M.subtype)
  let P := Sylow.ofCard (p := p) (N.map M.subtype)
    (hc.trans ((sylow_card_of_not_sq default hd hs).symm.trans (Sylow.card_eq_multiplicity _)))
  have e := (sylow_bound P).2
  rw [Sylow.card_eq_index_normalizer P] at e
  change (normalizer (N.map M.subtype : Set G)).index % p = 1 at e
  rwa [normalizer_eq hm N (by rw [hn]; exact hp.out.ne_one)] at e

private theorem size_bound (hm : IsCoatom M) (hd : p ∣ Nat.card G) :
    Nat.card M ≤ Nat.card G / p := by
  have e : M.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore with h | h
    · exact h
    · exact (hm.1 (top_unique (h ▸ M.normalCore_le))).elim
  have h := M.index_normalCore_dvd_factorial_index
  rw [e, index_bot] at h
  exact (Nat.le_div_iff_mul_le hp.out.pos).mpr
    ((Nat.mul_le_mul_left _ (hp.out.dvd_factorial.mp (hd.trans h))).trans_eq M.card_mul_index)

private theorem small_normal (hm : IsCoatom M) (hd : p ∣ Nat.card M)
    (hs : ¬ p ^ 2 ∣ Nat.card G) (lt : Nat.card M ≤ p * p) : M.index % p = 1 := by
  let P : Sylow p M := default
  have hc := sylow_card_of_not_sq P hd (fun he => hs (he.trans M.card_subgroup_dvd_card))
  have : (P : Subgroup M).Normal := normal_of_small_index P (by
    have h := P.card_mul_index
    rw [hc] at h
    exact Nat.le_of_mul_le_mul_left (h.trans_le lt) hp.out.pos)
  exact index_congruence hm P hc hs

-- The normalizer inside a conjugate of U is a proper subgroup of M, since M
-- cannot be contained in that conjugate. Its index there is a Sylow number.
private theorem smaller_normalizer (hm : IsCoatom M) (U : Subgroup G) (hu : U ≠ ⊤)
    (lt : Nat.card M < Nat.card U) (nd : ¬ p ∣ U.index)
    (hd : p ∣ Nat.card M) (hs : ¬ p ^ 2 ∣ Nat.card G) (le : Nat.card M ≤ p * p) :
    ∃ n : ℕ, n ∣ Nat.card U / p ∧ n % p = 1 ∧ Nat.card U < Nat.card M * n := by
  let P : Sylow p M := default
  have hc := sylow_card_of_not_sq P hd (fun he => hs (he.trans M.card_subgroup_dvd_card))
  have : (P : Subgroup M).Normal := normal_of_small_index P (by
    have h := P.card_mul_index
    rw [hc] at h
    exact Nat.le_of_mul_le_mul_left (h.trans_le le) hp.out.pos)
  let L := P.map M.subtype
  have hl : Nat.card L = p := (card_map_of_injective M.subtype_injective).trans hc
  obtain ⟨V, hle, hv⟩ := container L U (P.isPGroup.map _) nd
  have hq : Nat.card (L.subgroupOf V) = p :=
    (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hl
  have hdv : p ∣ Nat.card V := hq ▸ card_subgroup_dvd_card (L.subgroupOf V)
  have hs' : ¬ p ^ 2 ∣ Nat.card V := fun he => hs (he.trans V.card_subgroup_dvd_card)
  let Q := Sylow.ofCard (p := p) (L.subgroupOf V)
    (hq.trans ((sylow_card_of_not_sq default hdv hs').symm.trans (Sylow.card_eq_multiplicity _)))
  have eq : (normalizer (Q : Set V)).map V.subtype = M ⊓ V := by
    change (normalizer (L.subgroupOf V : Set V)).map V.subtype = _
    rw [← subgroupOf_normalizer_eq hle, subgroupOf_map_subtype,
      normalizer_eq hm P (by rw [hc]; exact hp.out.ne_one)]
  have hlt : M ⊓ V < M := by
    apply lt_of_le_of_ne inf_le_left
    intro e
    rcases (inf_eq_left.mp e).eq_or_lt with h | h
    · rw [h, hv] at lt
      exact lt.false
    · exact hu (U.eq_top_of_card_eq (hv.symm.trans (by rw [hm.2 _ h, card_top])))
  obtain ⟨dvd, mod⟩ := sylow_bound Q
  refine ⟨Nat.card (Sylow p V), ?_, mod, ?_⟩
  · rw [index_eq_card_div, hv, show Nat.card Q = p from hq] at dvd
    exact dvd
  · rw [Q.card_eq_index_normalizer, ← hv]
    have hi := card_lt_of_lt hlt
    rw [← eq, card_map_of_injective V.subtype_injective] at hi
    exact (normalizer (Q : Set V)).card_mul_index.symm.trans_lt
      (Nat.mul_lt_mul_of_pos_right hi Subgroup.index_pos)

private theorem exclude_twelve (hm : IsCoatom M) (hg : Nat.card G = 168)
    (h : Nat.card M = 12) : False := by
  let P : Sylow 3 M := default
  have hp : Nat.card P = 3 := by rw [P.card_eq_multiplicity, h]; decide +kernel
  have hidx : P.index = 4 := by rw [index_eq_card_div, hp, h]
  obtain ⟨d, he⟩ := sylow_bound P
  rw [hidx] at d
  have l := Nat.le_of_dvd (by decide : 0 < 4) d
  have count : Nat.card (Sylow 3 M) = 4 := by
    by_contra ne
    have u : Nat.card (Sylow 3 M) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.mp u).1
    have := Sylow.normal_of_subsingleton P
    have hc := index_congruence hm P hp (by rw [hg]; decide)
    rw [index_eq_card_div, hg, h] at hc
    exact (by decide : ¬ 168 / 12 % 3 = 1) hc
  rw [P.card_eq_index_normalizer] at count
  have eq : normalizer (P : Set M) = P := by
    have c := (normalizer (P : Set M)).card_mul_index
    rw [count, h] at c
    exact (eq_of_le_of_card_ge le_normalizer (by
      change Nat.card (normalizer (P : Set M)) ≤ Nat.card P
      omega)).symm
  have cyc := isCyclic_of_prime_card hp
  have cent : normalizer (P : Set M) ≤ centralizer (P : Set M) := by
    rw [eq]
    exact (P : Subgroup M).le_centralizer
  let N := (MonoidHom.transferSylow P cent).ker
  have hi : N.index = 3 :=
    (MonoidHom.ker_transferSylow_isComplement' P cent).symm.index_eq_card.trans hp
  have hn := N.card_mul_index
  rw [h, hi] at hn
  let L := N.map M.subtype
  have hl : Nat.card L = 4 := (card_map_of_injective M.subtype_injective).trans (by omega)
  obtain ⟨T, le⟩ := (IsPGroup.of_card (p := 2) (n := 2) hl).exists_le_sylow
  have ht : Nat.card T = 8 := by rw [T.card_eq_multiplicity, hg]; decide +kernel
  have norm : (L.subgroupOf T).Normal := normal_of_index_eq_two (by
    rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, hl, ht])
  have hle := (normal_subgroupOf_iff_le_normalizer le).mp norm
  rw [normalizer_eq hm N (by omega)] at hle
  have bad := card_dvd_of_le hle
  rw [ht, h] at bad
  exact (by decide : ¬ 8 ∣ 12) bad

private theorem hall_168 (hg : Nat.card G = 168) (U : Subgroup G) (hu : Nat.card U = 24)
    (hm : IsCoatom M) : Nat.Coprime (Nat.card M) M.index := by
  have ui : U.index = 7 := by rw [index_eq_card_div, hg, hu]
  have ut : U ≠ ⊤ := fun e => by rw [e, index_top] at ui; contradiction
  have hd := M.card_subgroup_dvd_card
  have size := size_bound (p := 7) hm (by rw [hg]; decide)
  rw [hg] at hd size
  change Nat.card M ≤ 24 at size
  have mod (h : 7 ∣ Nat.card M) : 168 / Nat.card M % 7 = 1 := by
    have e := small_normal hm h (by rw [hg]; decide) (by omega)
    rwa [index_eq_card_div, hg] at e
  have cases : ∀ m : Fin 25, m.val ∣ 168 → (7 ∣ m.val → 168 / m.val % 7 = 1) →
      Nat.Coprime m.val (168 / m.val) ∨ m.val = 2 ∨ m.val = 3 ∨ m.val = 4 ∨
        m.val = 6 ∨ m.val = 8 ∨ m.val = 12 := by decide +kernel
  rw [index_eq_card_div, hg]
  rcases cases ⟨Nat.card M, by omega⟩ hd mod with ok | h | h | h | h | h | h
  · exact ok
  all_goals change Nat.card M = _ at h
  all_goals have lt : Nat.card M < Nat.card U := by omega
  all_goals exfalso
  · exact avoid_power (p := 2) (k := 1) hm ut lt (by rw [ui]; decide) h
  · exact avoid_power (p := 3) (k := 1) hm ut lt (by rw [ui]; decide) h
  · exact avoid_power (p := 2) (k := 2) hm ut lt (by rw [ui]; decide) h
  · obtain ⟨n, d, e, l⟩ := smaller_normalizer (p := 3) hm U ut lt (by rw [ui]; decide)
      (by rw [h]; decide) (by rw [hg]; decide) (by omega)
    rw [hu] at d l
    rw [h] at l
    have hn := Nat.le_of_dvd (by decide : 0 < 24 / 3) d
    exact (show ∀ k : Fin 9, k.val ∣ 24 / 3 → k.val % 3 = 1 → ¬ 24 < 6 * k.val by decide)
      ⟨n, by omega⟩ d e l
  · exact avoid_power (p := 2) (k := 3) hm ut lt (by rw [ui]; decide) h
  · exact exclude_twelve hm hg h

private theorem hall_660 (hg : Nat.card G = 660) (U : Subgroup G) (hu : Nat.card U = 60)
    (hm : IsCoatom M) : Nat.Coprime (Nat.card M) M.index := by
  have ui : U.index = 11 := by rw [index_eq_card_div, hg, hu]
  have ut : U ≠ ⊤ := fun e => by rw [e, index_top] at ui; contradiction
  have hd := M.card_subgroup_dvd_card
  have size := size_bound (p := 11) hm (by rw [hg]; decide)
  rw [hg] at hd size
  change Nat.card M ≤ 60 at size
  have mod (h : 11 ∣ Nat.card M) : 660 / Nat.card M % 11 = 1 := by
    have e := small_normal hm h (by rw [hg]; decide) (by omega)
    rwa [index_eq_card_div, hg] at e
  have cases : ∀ m : Fin 61, m.val ∣ 660 → (11 ∣ m.val → 660 / m.val % 11 = 1) →
      Nat.Coprime m.val (660 / m.val) ∨ m.val = 2 ∨ m.val = 6 ∨ m.val = 10 ∨
        m.val = 15 ∨ m.val = 20 ∨ m.val = 30 := by decide +kernel
  rw [index_eq_card_div, hg]
  rcases cases ⟨Nat.card M, by omega⟩ hd mod with ok | h | h | h | h | h | h
  · exact ok
  all_goals change Nat.card M = _ at h
  all_goals have lt : Nat.card M < Nat.card U := by omega
  all_goals exfalso
  · exact avoid_power (p := 2) (k := 1) hm ut lt (by rw [ui]; decide) h
  · have e := small_normal (p := 3) hm (by rw [h]; decide) (by rw [hg]; decide) (by omega)
    rw [index_eq_card_div, hg, h] at e
    exact (by decide : ¬ 660 / 6 % 3 = 1) e
  · obtain ⟨n, d, e, l⟩ := smaller_normalizer (p := 5) hm U ut lt (by rw [ui]; decide)
      (by rw [h]; decide) (by rw [hg]; decide) (by omega)
    rw [hu] at d l
    rw [h] at l
    have hn := Nat.le_of_dvd (by decide : 0 < 60 / 5) d
    exact (show ∀ k : Fin 13, k.val ∣ 60 / 5 → k.val % 5 = 1 → ¬ 60 < 10 * k.val by decide)
      ⟨n, by omega⟩ d e l
  · have e := small_normal (p := 5) hm (by rw [h]; decide) (by rw [hg]; decide) (by omega)
    rw [index_eq_card_div, hg, h] at e
    exact (by decide : ¬ 660 / 15 % 5 = 1) e
  · have e := small_normal (p := 5) hm (by rw [h]; decide) (by rw [hg]; decide) (by omega)
    rw [index_eq_card_div, hg, h] at e
    exact (by decide : ¬ 660 / 20 % 5 = 1) e
  · obtain ⟨P, norm, hp⟩ := normal_five h
    have e := index_congruence hm P hp (by rw [hg]; decide)
    rw [index_eq_card_div, hg, h] at e
    exact (by decide : ¬ 660 / 30 % 5 = 1) e

/-- Every maximal subgroup of the projective special linear group of degree
two over the field of order seven has order coprime to its index. -/
public theorem seven_hall (H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)))
    (h : IsCoatom H) : Nat.Coprime (Nat.card H) H.index := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 7) (by rw [Nat.card_zmod]; decide)
  obtain ⟨hg, U, hu⟩ := seven_table
  exact hall_168 hg U hu h

/-- Every maximal subgroup of the projective special linear group of degree
two over the field of order eleven has order coprime to its index. -/
public theorem eleven_hall (H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)))
    (h : IsCoatom H) : Nat.Coprime (Nat.card H) H.index := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 11)
    (by rw [Nat.card_zmod]; decide)
  obtain ⟨hg, U, hu⟩ := eleven_table
  exact hall_660 hg U hu h

end MaximalHall
