/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import MathlibExt.GroupTheory.MinimalNormal
import MathlibExt.GroupTheory.SchurZassenhaus

/-!
# Complements of normal subgroups with cyclic Sylow subgroups (Kourovka Notebook Problem 3.59)

Let `H` be a normal subgroup of a finite group `G` such that, for each prime divisor `p` of the
order of `G / H`, all Sylow `p`-subgroups of `H` are cyclic. Under either of the following
conditions `H` has a complement in `G` (`Subgroup.IsComplement'`).

* `Subgroup.exists_right_complement'_of_isCyclic_sylow`: the index in `H` of the derived subgroup
  of `H` is coprime to the order of `G / H`.
* `insolubleMinimalNormalComplemented_holds`: `H` is a minimal normal subgroup of `G`
  (`IsMinimalNormal`) and is not soluble (`Group.IsSolvable`). This is the statement of Kourovka
  Notebook Problem 3.59.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.59 (L. A. Shemetkov)
(not read; unverified).

UnsolvedMath record UM-00700207 (`KOU-3.59`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

open Subgroup
open MathlibExt.GroupTheory.SchurZassenhausWanted (schur_zassenhaus_conjugate_complements)

section Complement

variable {G : Type*} [Group G] [Finite G]

/-- Let `P ≤ B` be normal subgroups of `G`, with `P` commutative of order coprime to `|B : P|`. If
only the identity of `P` commutes with every element of `B`, then `P` has a complement in `G`. -/
private lemma exists_isComplement'_of_forall_commute_eq_one {P B : Subgroup G} [hP : P.Normal]
    [B.Normal] [IsMulCommutative P] (hPB : P ≤ B) (hcop : (Nat.card P).Coprime (P.relIndex B))
    (hfix : ∀ u ∈ P, (∀ b ∈ B, Commute b u) → u = 1) : ∃ M : Subgroup G, P.IsComplement' M := by
  have hcop' : (Nat.card (P.subgroupOf B)).Coprime (P.subgroupOf B).index := by
    rwa [Nat.card_congr (subgroupOfEquivOfLe hPB).toEquiv]
  have : Group.IsSolvable (P.subgroupOf B) := Group.isSolvable_of_comm mul_comm'
  obtain ⟨X, hX⟩ := exists_right_complement'_of_coprime hcop'
  refine ⟨normalizer (X.map B.subtype : Subgroup G),
    isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun g => ?_)⟩
  · refine disjoint_def.mpr fun {u} huP huX => hfix u huP fun b hb => ?_
    obtain ⟨⟨⟨v, hv⟩, ⟨x, hx⟩⟩, hvx⟩ := hX.2 ⟨b, hb⟩
    obtain rfl : (v : G) * x = b := congr(($hvx : G))
    refine .mul_left congr(($(mul_comm' (⟨v, hv⟩ : P) ⟨u, huP⟩) : G)) (Commute.symm ?_)
    obtain ⟨y, hy, hyx⟩ := (mem_normalizer_iff.mp huX x).mp (mem_map_of_mem B.subtype hx)
    have hyP : y * x⁻¹ ∈ P.subgroupOf B := by
      have h : u * ((x : G) * u⁻¹ * (x : G)⁻¹) ∈ P :=
        P.mul_mem huP (hP.conj_mem _ (P.inv_mem huP) _)
      simpa [mem_subgroupOf, show (y : G) = u * x * u⁻¹ from hyx, mul_assoc] using h
    have hyx' := disjoint_def.mp hX.disjoint hyP (X.mul_mem hy (X.inv_mem hx))
    rw [mul_inv_eq_one.mp hyx'] at hyx
    exact (eq_mul_inv_iff_mul_eq.mp hyx).symm
  · have hcard : Nat.card (X.map (MulAut.conjNormal g : MulAut B).toMonoidHom) = Nat.card X :=
      card_map_of_injective (MulAut.conjNormal g : MulAut B).injective
    obtain ⟨u, hu, huX⟩ := schur_zassenhaus_conjugate_complements (P.subgroupOf B) hcop' X
      (X.map (MulAut.conjNormal g : MulAut B).toMonoidHom) hX
      (isComplement'_of_coprime (hcard ▸ hX.card_mul_card)
        (hcard ▸ hX.symm.index_eq_card ▸ hcop'))
    refine ⟨u, hu, (u : G)⁻¹ * g, mem_normalizer_fintype ?_, mul_inv_cancel_left _ _⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := huX.ge (mem_map_of_mem (MulAut.conjNormal g : MulAut B).toMonoidHom hx)
    refine ⟨y, hy, ?_⟩
    have hyx' : (u : G) * y * (u : G)⁻¹ = g * x * g⁻¹ := congr(($hyx : G))
    rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at hyx'
    simp [hyx', mul_assoc]

/-- For primes `p < q`, an element of order `q ^ k` that normalizes a cyclic `p`-subgroup `Q`
centralizes `Q`. -/
private lemma mem_centralizer_of_mem_normalizer_of_lt {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) {Q : Subgroup G} [IsCyclic Q] (hQ : IsPGroup p Q) {x : G}
    (hx : x ∈ normalizer (Q : Set G)) (hxk : orderOf x = q ^ k) :
    x ∈ centralizer (Q : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  have hcop : (q ^ k).Coprime (Nat.card (MulAut Q)) := by
    rw [IsCyclic.card_mulAut, hn]
    refine .pow_left _ ?_
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp
    rw [Nat.totient_prime_pow hp hn0]
    exact .mul_right (.pow_right _ ((Nat.coprime_primes hq hp).mpr hpq.ne'))
      (Nat.coprime_of_lt_prime (Nat.sub_pos_of_lt hp.one_lt).ne' ((Nat.sub_le _ _).trans_lt hpq) hq)
  have h1 : Q.normalizerMonoidHom ⟨x, hx⟩ = 1 := by
    refine orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop ?_ (orderOf_dvd_natCard _))
    exact (orderOf_map_dvd _ _).trans (by rw [orderOf_mk, hxk])
  rwa [← MonoidHom.mem_ker, normalizerMonoidHom_ker, mem_subgroupOf] at h1

/-- Every nontrivial element `x` of `H` whose order is a power of `q` is conjugate in `H` to a power
of `x` other than `x`. -/
private def ConjToOtherPower (H : Subgroup G) (q : ℕ) : Prop :=
  ∀ x ∈ H, x ≠ 1 → (∃ k, orderOf x = q ^ k) → ∃ h ∈ H, h⁻¹ * x * h ∈ zpowers x ∧ h⁻¹ * x * h ≠ x

/-- Suppose that `x ∈ H` centralizes a Sylow `p`-subgroup `P` of `H`. If some element of `H`
conjugates `x` to a power of `x` other than `x`, then so does some element of `H` that normalizes
`P`. -/
private lemma exists_mem_normalizer_conj_ne {H : Subgroup G} {p : ℕ} [Fact p.Prime] (P : Sylow p H)
    {x : G} (hxH : x ∈ H) (hxP : x ∈ centralizer (P.map H.subtype : Set G))
    (hx : ∃ h ∈ H, h⁻¹ * x * h ∈ zpowers x ∧ h⁻¹ * x * h ≠ x) :
    ∃ n ∈ normalizer (P.map H.subtype : Set G) ⊓ H,
      n⁻¹ * x * n ∈ zpowers x ∧ n⁻¹ * x * n ≠ x := by
  obtain ⟨h, hhH, hhx, hne⟩ := hx
  have hcent (y : H) (hy : (y : G) ∈ centralizer (P.map H.subtype : Set G)) :
      y ∈ centralizer (P : Set H) :=
    mem_centralizer_iff.mpr fun g hg =>
      Subtype.ext (mem_centralizer_iff.mp hy g (mem_map_of_mem H.subtype hg))
  obtain ⟨n, hn, hhn⟩ := P.conj_eq_normalizer_conj_of_mem_centralizer ⟨x, hxH⟩ ⟨h, hhH⟩
    (hcent _ hxP) (hcent _ (zpowers_le.mpr hxP hhx))
  replace hhn : h⁻¹ * x * h = (n : G)⁻¹ * x * n := congr(($hhn : G))
  exact ⟨n, ⟨le_normalizer_map H.subtype (mem_map_of_mem H.subtype hn), n.2⟩,
    hhn ▸ hhx, hhn ▸ hne⟩

/-- Let `H` be normal in `G`, with `|H|` not coprime to `|G : H|`. Suppose that, for each prime `q`
dividing `|G : H|`, the `q`-subgroups of `H` are cyclic and `ConjToOtherPower H q` holds. Then there
is a subgroup `M` of `G` such that `MH = G`, `M ∩ H < H` and `ConjToOtherPower (M ⊓ H) q` holds for
each of these `q`. -/
private lemma exists_sup_eq_top_inf_lt {H : Subgroup G} [H.Normal]
    (hcyc : ∀ q : ℕ, q.Prime → q ∣ H.index → ∀ Q ≤ H, IsPGroup q Q → IsCyclic Q)
    (hconj : ∀ q : ℕ, q.Prime → q ∣ H.index → ConjToOtherPower H q)
    (hH : ¬ (Nat.card H).Coprime H.index) :
    ∃ M : Subgroup G, M ⊔ H = ⊤ ∧ M ⊓ H < H ∧
      ∀ q : ℕ, q.Prime → q ∣ H.index → ConjToOtherPower (M ⊓ H) q := by
  -- `p` is the least prime that divides both `|H|` and `|G : H|`.
  obtain ⟨p, hp, hpH, hpi, hmin⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card H ∧ p ∣ H.index ∧
      ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ∣ H.index → p ≤ q :=
    ⟨_, Nat.minFac_prime hH, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),
      fun q hq hqH hqi => Nat.minFac_le_of_dvd hq.two_le (Nat.dvd_gcd hqH hqi)⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  set Q : Subgroup G := P.map H.subtype
  set N : Subgroup G := normalizer (Q : Set G)
  have hQH : Q ≤ H := map_subtype_le _
  have hQN : Q ≤ N := le_normalizer
  have hQP : Q.subgroupOf H = P := comap_map_eq_self_of_injective H.subtype_injective _
  have hQp : IsPGroup p Q := P.isPGroup.map _
  have : IsCyclic Q := hcyc p hp hpi Q hQH hQp
  have : IsMulCommutative Q := IsCyclic.isMulCommutative
  -- The Sylow subgroup `Q` of `H` has a complement `M` in its normalizer `N`.
  obtain ⟨M, hM⟩ : ∃ M : Subgroup N, (Q.subgroupOf N).IsComplement' M := by
    refine exists_isComplement'_of_forall_commute_eq_one (B := H.subgroupOf N)
      (fun x hx => hQH hx) ?_ fun u hu hcomm => ?_
    · have h : (Q.subgroupOf N).relIndex (H.subgroupOf N) ∣ (P : Subgroup H).index := by
        rw [subgroupOf, relIndex_comap, ← hQP, subgroupOf_map_subtype]
        exact Dvd.intro _ (relIndex_mul_relIndex Q (H ⊓ N) H (le_inf hQH hQN) inf_le_left)
      rw [Nat.card_congr (subgroupOfEquivOfLe hQN).toEquiv,
        card_map_of_injective H.subtype_injective]
      exact P.card_coprime_index.coprime_dvd_right h
    · by_contra hu1
      obtain ⟨n, hn, -, hne⟩ := exists_mem_normalizer_conj_ne P (hQH hu) (le_centralizer Q hu)
        (hconj p hp hpi u (hQH hu) (by simpa using hu1) <|
          (IsPGroup.iff_orderOf.mp hQp ⟨u, hu⟩).imp fun k hk => (orderOf_mk _ _).symm.trans hk)
      have hnu : (n : G) * u = u * n := congr(($(hcomm ⟨n, hn.1⟩ hn.2) : G))
      exact hne (by rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact hnu.symm)
  have hdisj : Disjoint Q (M.map N.subtype) := by
    refine disjoint_def.mpr ?_
    rintro _ hxQ ⟨x, hx, rfl⟩
    exact congr(($(disjoint_def.mp hM.disjoint hxQ hx) : G))
  have hsplit (n : G) (hn : n ∈ N) : ∃ u ∈ Q, ∃ m ∈ M.map N.subtype, u * m = n := by
    obtain ⟨⟨u, m⟩, hum⟩ := hM.2 ⟨n, hn⟩
    exact ⟨u, u.2, m, mem_map_of_mem _ m.2, congr(($hum : G))⟩
  refine ⟨M.map N.subtype, ?_, inf_le_right.lt_of_ne fun h => ?_, ?_⟩
  · refine top_le_iff.mp (P.normalizer_sup_eq_top ▸ sup_le (fun n hn => ?_) le_sup_right)
    obtain ⟨u, hu, m, hm, rfl⟩ := hsplit n hn
    exact mul_mem (mem_sup_right (hQH hu)) (mem_sup_left hm)
  · refine P.ne_bot_of_dvd_card hpH ((map_eq_bot_iff_of_injective _ H.subtype_injective).mp ?_)
    exact disjoint_self.mp (hdisj.mono_right (hQH.trans (inf_eq_right.mp h)))
  · rintro q hq hqi x ⟨hxM, hxH⟩ hx1 ⟨k, hxk⟩
    have hxN : x ∈ N := map_subtype_le _ hxM
    -- `x` centralizes `Q`: it lies in `Q` if `q = p`, and otherwise `p < q`.
    have hxQ : x ∈ centralizer (Q : Set G) := by
      have hqH : q ∣ Nat.card H := by
        refine .trans (dvd_pow_self q fun hk => hx1 ?_) (hxk ▸ H.orderOf_dvd_natCard hxH)
        rw [← orderOf_eq_one_iff, hxk, hk, pow_zero]
      rcases (hmin q hq hqH hqi).eq_or_lt with rfl | hpq
      · have hx' : (⟨x, hxH⟩ : H) ∈ normalizer ((P : Subgroup H) : Set H) := by
          rw [← hQP, ← subgroupOf_normalizer_eq hQH]
          exact hxN
        have hxp : IsPGroup p (zpowers (⟨x, hxH⟩ : H)) :=
          .of_card (n := k) (by rw [Nat.card_zpowers, orderOf_mk, hxk])
        exact le_centralizer Q (mem_map_of_mem H.subtype
          ((hxp.inf_normalizer_sylow P).le ⟨mem_zpowers _, hx'⟩).2)
      · exact mem_centralizer_of_mem_normalizer_of_lt hp hq hpq hQp hxN hxk
    -- An element `n = u * m` of `N`, with `u ∈ Q` and `m ∈ M`, conjugates `x` as `m` does.
    obtain ⟨n, hn, hnx, hne⟩ := exists_mem_normalizer_conj_ne P hxH hxQ
      (hconj q hq hqi x hxH hx1 ⟨k, hxk⟩)
    obtain ⟨u, hu, m, hm, rfl⟩ := hsplit n hn.1
    have hux : (u * m)⁻¹ * x * (u * m) = m⁻¹ * x * m := by
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc x, ← mem_centralizer_iff.mp hxQ u hu,
        mul_assoc, inv_mul_cancel_left, mul_assoc]
    exact ⟨m, ⟨hm, (H.mul_mem_cancel_left (hQH hu)).mp hn.2⟩, hux ▸ hnx, hux ▸ hne⟩

open scoped IsMulCommutative in
/-- Let `x ≠ 1` lie in a cyclic Sylow `q`-subgroup of `G`, where `q` does not divide the index of
the derived subgroup of `G`. Then `x` is conjugate in `G` to a power of `x` other than `x`. -/
private lemma exists_conj_mem_zpowers_ne {q : ℕ} [Fact q.Prime] (S : Sylow q G) [IsCyclic S]
    (hq : ¬ q ∣ (commutator G).index) {x : G} (hxS : x ∈ S) (hx : x ≠ 1) :
    ∃ h : G, h⁻¹ * x * h ∈ zpowers x ∧ h⁻¹ * x * h ≠ x := by
  by_contra! hcon
  have : IsMulCommutative S := IsCyclic.isMulCommutative
  have key (k : ℕ) (g : G) (hg : g⁻¹ * x ^ k * g ∈ (S : Subgroup G)) :
      g⁻¹ * x ^ k * g = x ^ k := by
    obtain ⟨n, hn, hgn⟩ := S.conj_eq_normalizer_conj_of_mem (x ^ k) g (S.pow_mem hxS k) hg
    have hy : n⁻¹ * x * n ∈ S := (mem_set_normalizer_iff''.mp hn x).mp hxS
    have hzp : zpowers (⟨n⁻¹ * x * n, hy⟩ : S) = zpowers (⟨x, hxS⟩ : S) := by
      rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, orderOf_mk,
        orderOf_mk]
      simpa using (MulAut.conj n⁻¹).orderOf_eq x
    obtain ⟨j, hj⟩ := hzp.le (mem_zpowers _)
    have hpow := conj_pow (a := n⁻¹) (b := x) (i := k)
    rw [inv_inv, hcon n ⟨j, congr(($hj : G))⟩] at hpow
    rw [hgn, ← hpow]
  have h1 : (MonoidHom.id S).transfer x = 1 := by
    refine (S.isPGroup.powEquiv' hq).injective ?_
    change (MonoidHom.id S).transfer x ^ (commutator G).index = 1 ^ (commutator G).index
    rw [one_pow, ← map_pow]
    exact Group.Abelianization.commutator_le_ker _ ((commutator G).pow_index_mem x)
  have h2 : (⟨x, hxS⟩ : S) = 1 := by
    refine (S.isPGroup.powEquiv' S.not_dvd_index).injective ?_
    change (⟨x, hxS⟩ : S) ^ (S : Subgroup G).index = 1 ^ (S : Subgroup G).index
    rw [one_pow, ← h1, MonoidHom.transfer_eq_pow (MonoidHom.id S) x key]
    rfl
  exact hx congr(($h2 : G))

end Complement

/-- Let `H` be a normal subgroup of order `n` of a finite group `G`. If, for each prime `q` dividing
`|G : H|`, the `q`-subgroups of `H` are cyclic and `ConjToOtherPower H q` holds, then `H` has a
complement in `G`. -/
private lemma exists_isComplement'_of_conjToOtherPower (n : ℕ) :
    ∀ {G : Type*} [Group G] [Finite G] {H : Subgroup G} [H.Normal], Nat.card H = n →
      (∀ q : ℕ, q.Prime → q ∣ H.index → ∀ Q ≤ H, IsPGroup q Q → IsCyclic Q) →
      (∀ q : ℕ, q.Prime → q ∣ H.index → ConjToOtherPower H q) →
      ∃ K : Subgroup G, H.IsComplement' K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ H _ hn hcyc hconj
  by_cases hH : (Nat.card H).Coprime H.index
  · exact exists_right_complement'_of_coprime hH
  obtain ⟨M, hMH, hlt, hconj'⟩ := exists_sup_eq_top_inf_lt hcyc hconj hH
  have hidx : (H.subgroupOf M).index = H.index := by
    rw [← H.relIndex_top_right, ← hMH, relIndex_sup_right]
    rfl
  have hcard : Nat.card (H.subgroupOf M) < n := by
    rw [← card_map_of_injective M.subtype_injective, subgroupOf_map_subtype, inf_comm, ← hn]
    exact card_lt_of_lt hlt
  obtain ⟨K, hK⟩ := ih _ hcard (H := H.subgroupOf M) rfl
    (fun q hq hqi Q hQ hQq => by
      have := hcyc q hq (hidx ▸ hqi) (Q.map M.subtype) (map_le_iff_le_comap.mpr hQ) (hQq.map _)
      exact isCyclic_of_surjective _
        (Q.equivMapOfInjective M.subtype M.subtype_injective).symm.surjective)
    (fun q hq hqi x hxH hx1 hxk => by
      obtain ⟨h, ⟨hhM, hhH⟩, ⟨k, hk⟩, hne⟩ := hconj' q hq (hidx ▸ hqi) x ⟨x.2, hxH⟩
        (by simpa using hx1) (by simpa using hxk)
      exact ⟨⟨h, hhM⟩, hhH, ⟨k, Subtype.ext hk⟩, fun h' => hne congr(($h' : G))⟩)
  refine ⟨K.map M.subtype, isComplement'_of_disjoint_and_mul_eq_univ ?_
    (Set.eq_univ_of_forall fun g => ?_)⟩
  · refine disjoint_def.mpr ?_
    rintro _ hxH ⟨x, hx, rfl⟩
    exact congr(($(disjoint_def.mp hK.disjoint hxH hx) : G))
  · have hg : g ∈ H ⊔ M := by rw [sup_comm, hMH]; exact mem_top g
    obtain ⟨h, hh, m, hm, rfl⟩ := mem_sup_of_normal_left.mp hg
    obtain ⟨⟨d, k⟩, hdk⟩ := hK.2 ⟨m, hm⟩
    exact ⟨h * d, H.mul_mem hh d.2, k, mem_map_of_mem _ k.2,
      (mul_assoc _ _ _).trans congr(h * ($hdk : G))⟩

/-- **Complements of normal subgroups with cyclic Sylow subgroups.**
Let $H$ be a normal subgroup of a finite group $G$ and let $H'$ be the derived subgroup of $H$.
Suppose that $|H : H'|$ is coprime to $|G : H|$ and that, for each prime divisor $p$ of $|G : H|$,
all Sylow $p$-subgroups of $H$ are cyclic. Then $H$ has a complement in $G$: a subgroup $K$ with
$H \cap K = 1$ and $HK = G$. -/
public theorem Subgroup.exists_right_complement'_of_isCyclic_sylow {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] (hcop : (_root_.commutator H).index.Coprime H.index)
    (hcyc : ∀ p : ℕ, p.Prime → p ∣ H.index → ∀ P : Sylow p H, IsCyclic P) :
    ∃ K : Subgroup G, H.IsComplement' K := by
  refine exists_isComplement'_of_conjToOtherPower _ rfl (fun q hq hqi Q hQH hQ => ?_)
    fun q hq hqi x hxH hx ⟨k, hxk⟩ => ?_
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨S, hS⟩ := (hQ.comap_of_injective H.subtype H.subtype_injective).exists_le_sylow
    have : IsCyclic S := hcyc q hq hqi S
    have : IsCyclic (Q.subgroupOf H) := isCyclic_of_le hS
    exact isCyclic_of_surjective _ (subgroupOfEquivOfLe hQH).surjective
  · have : Fact q.Prime := ⟨hq⟩
    have hxp : IsPGroup q (zpowers (⟨x, hxH⟩ : H)) :=
      .of_card (n := k) (by rw [Nat.card_zpowers, orderOf_mk, hxk])
    obtain ⟨S, hS⟩ := hxp.exists_le_sylow
    have : IsCyclic S := hcyc q hq hqi S
    obtain ⟨h, ⟨j, hj⟩, hne⟩ := exists_conj_mem_zpowers_ne S
      (fun hd => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hd hqi)) (hS (mem_zpowers _))
      (fun h1 => hx congr(($h1 : G)))
    exact ⟨h, h.2, ⟨j, congr(($hj : G))⟩, fun h' => hne (Subtype.ext h')⟩

namespace MathlibExt.GroupTheory.InsolubleMinimalNormalComplementKourovka3Problem59Wanted

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

/-- **Kourovka Problem 3.59 (complements of insoluble minimal normal subgroups).**
The proposition that a finite group $G$ splits over a minimal normal subgroup $H$, meaning that some
subgroup $K$ of $G$ satisfies $H \cap K = 1$ and $HK = G$, whenever $H$ is not soluble and, for each
prime divisor $p$ of the order of $G/H$, all Sylow $p$-subgroups of $H$ are cyclic. Here $H$ is
minimal normal if it is a nontrivial normal subgroup of $G$ and the only normal subgroups of $G$
contained in $H$ are $H$ and the trivial subgroup.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.59 (L. A. Shemetkov)
(not read; unverified). -/
@[expose] public def insolubleMinimalNormalComplemented : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), IsMinimalNormal H →
    ¬ Group.IsSolvable H → (∀ p : ℕ, p.Prime → p ∣ H.index → ∀ P : Sylow p H, IsCyclic P) →
    ∃ K : Subgroup G, H.IsComplement' K

/-- **Insoluble minimal normal subgroups with cyclic Sylow subgroups are complemented.**
Let $G$ be a finite group with a minimal normal subgroup $H$ that is not soluble, and suppose that,
for each prime divisor $p$ of the order of $G/H$, all Sylow $p$-subgroups of $H$ are cyclic. Then
$G$ splits over $H$: some subgroup $K$ of $G$ satisfies $H \cap K = 1$ and $HK = G$. This is the
statement of Kourovka Problem 3.59.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 3.59 (L. A. Shemetkov)
(not read; unverified); resolution: S. A. Syskin, Complementarity in finite groups, Siberian Math.
J. 12 (1971), 342-344, https://doi.org/10.1007/BF00969061; L. A. Shemetkov, On the existence of
π-complements for normal subgroups of finite groups, Soviet Math. Dokl. 11 (1970), 1436-1438. -/
public theorem insolubleMinimalNormalComplemented_holds : insolubleMinimalNormalComplemented := by
  intro G _ _ H ⟨hnormal, _, hmin⟩ hsol hcyc
  refine exists_right_complement'_of_isCyclic_sylow ?_ hcyc
  suffices commutator H = ⊤ by simp [this]
  rcases hmin ((commutator H).map H.subtype) inferInstance (map_subtype_le _) with h | h
  · rw [map_eq_bot_iff_of_injective _ H.subtype_injective, commutator_eq_bot_iff] at h
    exact absurd (Group.isSolvable_of_comm mul_comm') hsol
  · exact map_injective H.subtype_injective (by rw [h, ← MonoidHom.range_eq_map, range_subtype])

end MathlibExt.GroupTheory.InsolubleMinimalNormalComplementKourovka3Problem59Wanted
