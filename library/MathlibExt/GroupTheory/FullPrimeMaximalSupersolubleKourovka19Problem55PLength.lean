/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55

import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.SchurZassenhaus

/-!
# The `p`-length under Monakhov's condition

A finite group satisfies Monakhov's condition (`MaximalFullPrimeSupersoluble`) when each of its
maximal subgroups whose order involves all the prime divisors of the group order is supersoluble.
`pLengthAtMostOne_holds` shows that a finite soluble group with this property has `p`-length at
most one for every prime `p`.

UnsolvedMath record UM-00701603 (`KOU-19.55`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted

@[expose] public section

/-- **Groups of p-length at most one.** For a natural number $p$, a group $G$ has $p$-length at
most $1$ when there are normal subgroups $N \le M$ of $G$ such that $N$ is finite of order not
divisible by $p$, the index $[M : N]$ equals $p^k$ for some natural number $k$ (an infinite index
counting as $0$), and the index $[G : M]$ is finite and not divisible by $p$.

For finite $G$ and prime $p$ this says that $N$ is a $p'$-group, $M / N$ is a $p$-group and $G / M$
is a $p'$-group. -/
def PLengthLEOne (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ N M : Subgroup G, N.Normal ∧ M.Normal ∧ N ≤ M ∧ ¬ p ∣ Nat.card N ∧
    (∃ k : ℕ, N.relIndex M = p ^ k) ∧ ¬ p ∣ M.index

/-- **Kourovka 19.55(b) (Monakhov): p-length at most one.** The proposition that for every finite
soluble group $G$ in which every maximal subgroup $H$ with $\pi(H) = \pi(G)$ is supersoluble,
where $\pi(X)$ is the set of primes dividing the order of $X$, and for every prime $p$, the group
$G$ has $p$-length at most $1$: there are normal subgroups $N \le M$ of $G$ such that $p$ does not
divide $|N|$, the index $[M : N]$ is a power of $p$, and $p$ does not divide $[G : M]$. -/
def pLengthAtMostOne : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → MaximalFullPrimeSupersoluble G →
    ∀ p : ℕ, p.Prime → PLengthLEOne G p

end

open Subgroup
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

/-! ### Supersoluble groups -/

/-- A homomorphic image of a supersoluble group is supersoluble. -/
private lemma isSupersoluble_of_surjective {H : Type*} [Group H] {f : G →* H}
    (hf : Function.Surjective f) (hG : IsSupersoluble G) : IsSupersoluble H := by
  obtain ⟨n, g, hn, hg⟩ := hG
  have hmap (s : Set (Fin n)) : closure ((f ∘ g) '' s) = (closure (g '' s)).map f := by
    rw [MonoidHom.map_closure, Set.image_comp]
  refine ⟨n, f ∘ g, fun i hi ↦ hmap _ ▸ (hn i hi).map f hf, ?_⟩
  rw [← Set.image_univ, hmap, Set.image_univ, hg, map_top_of_surjective f hf]

/-- A nontrivial finite supersoluble group has a normal subgroup of prime order. -/
private lemma exists_normal_card_prime [Finite G] [Nontrivial G] (hG : IsSupersoluble G) :
    ∃ Q : Subgroup G, Q.Normal ∧ (Nat.card Q).Prime := by
  classical
  obtain ⟨n, g, hn, hg⟩ := hG
  -- The first nontrivial generator `x` spans a normal cyclic subgroup.
  have hex : ∃ i, ∃ hi : i < n, g ⟨i, hi⟩ ≠ 1 := by
    by_contra! h
    refine bot_ne_top (α := Subgroup G) (le_antisymm bot_le ?_)
    rw [← hg, closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i i.2
  obtain ⟨hi, hx⟩ := Nat.find_spec hex
  set x := g ⟨Nat.find hex, hi⟩
  have hnormal : (zpowers x).Normal := by
    convert hn _ hi
    rw [zpowers_eq_closure]
    refine le_antisymm (closure_mono ?_) ((closure_le _).mpr ?_)
    · rintro _ rfl
      exact ⟨_, Nat.lt_succ_self _, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h | h
      · exact subset_closure (congrArg g (Fin.ext h))
      · by_contra hgj
        exact Nat.find_min hex h ⟨j.2, fun h1 ↦ hgj (h1 ▸ one_mem _)⟩
  obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
  refine ⟨zpowers (x ^ (orderOf x / q)), ⟨?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩ y
    obtain ⟨l, hl⟩ := hnormal.conj_mem x (mem_zpowers x) y
    refine ⟨l * k, ?_⟩
    dsimp only at hl ⊢
    rw [← conj_zpow, ← conj_pow, ← hl, zpow_mul, ← zpow_natCast, ← zpow_natCast, zpow_comm x]
  · rwa [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos x).ne' hqx]

/-- If a subgroup `H` and a normal subgroup `Q` generate a finite group, then the index of `H`
divides the order of `Q`. -/
private lemma index_dvd_card_of_sup_eq_top [Finite G] {H Q : Subgroup G} [Q.Normal]
    (h : H ⊔ Q = ⊤) : H.index ∣ Nat.card Q := by
  have hQ : Q.index ∣ Nat.card H := by
    rw [← relIndex_top_right, ← h, relIndex_sup_right]
    exact relIndex_dvd_card Q H
  refine Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := H)) ?_
  rw [H.index_mul_card, ← Q.card_mul_index]
  exact mul_dvd_mul_left _ hQ

/-- If no prime divisor of the order of a finite supersoluble group exceeds the prime `r`, then
the Sylow `r`-subgroups of the group are normal. -/
private lemma sylow_normal_of_isSupersoluble [Finite G] {r : ℕ} [Fact r.Prime]
    (hG : IsSupersoluble G) (hr : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ r) (S : Sylow r G) :
    (S : Subgroup G).Normal := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with _ | _
    · rw [eq_bot_of_subsingleton (S : Subgroup G)]
      infer_instance
    obtain ⟨Q, _, hq⟩ := exists_normal_card_prime hG
    have hπ := QuotientGroup.mk'_surjective Q
    have hmul : Nat.card G = Nat.card (G ⧸ Q) * Nat.card Q :=
      card_eq_card_quotient_mul_card_subgroup Q
    have hSQ : ((S : Subgroup G) ⊔ Q).Normal := by
      rw [← QuotientGroup.ker_mk' Q, ← comap_map_eq]
      refine Normal.comap (ih _ ?_ (isSupersoluble_of_surjective hπ hG)
        (fun q hq hqd ↦ hr q hq (hqd.trans (hmul ▸ dvd_mul_right _ _))) (S.mapSurjective hπ) rfl) _
      rw [← hn, hmul]
      exact lt_mul_of_one_lt_right Nat.card_pos hq.one_lt
    have htop : normalizer (S : Set G) ⊔ Q = ⊤ := by
      have hle : (S : Subgroup G) ≤ normalizer (S : Set G) := le_normalizer
      rw [← S.normalizer_sup_eq_top' (le_sup_left : (S : Subgroup G) ≤ (S : Subgroup G) ⊔ Q),
        ← sup_assoc, sup_eq_left.mpr hle]
    -- The number of Sylow `r`-subgroups divides the prime `|Q| ≤ r` and is `1` modulo `r`.
    have hdvd := index_dvd_card_of_sup_eq_top htop
    rw [← S.card_eq_index_normalizer] at hdvd
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · rw [← normalizer_eq_top_iff, ← index_eq_one]
      exact S.card_eq_index_normalizer.symm.trans h
    · have hlt : Nat.card Q < r := (hr _ hq (hmul ▸ dvd_mul_left _ _)).lt_of_ne fun hQr ↦
        not_dvd_card_sylow r G (h.trans hQr).symm.dvd
      exact absurd ((h ▸ card_sylow_modEq_one r G).eq_of_lt_of_lt hlt (Fact.out : r.Prime).one_lt)
        hq.ne_one

/-! ### Groups of `p`-length at most one -/

/-- For a normal subgroup `H` and subgroups `K ≤ L`, the index of `H ⊓ K` in `K` divides the index
of `H ⊓ L` in `L`. -/
private lemma relIndex_dvd_relIndex {H K L : Subgroup G} [H.Normal] (hKL : K ≤ L) :
    H.relIndex K ∣ H.relIndex L := by
  rw [← relIndex_subgroupOf hKL]
  exact relIndex_dvd_index_of_normal _ _

/-- If `G ⧸ T` has `p`-length at most one, then this is witnessed by normal subgroups of `G`
containing `T`. -/
private lemma exists_series_of_quotient {p : ℕ} (T : Subgroup G) [T.Normal]
    (h : PLengthLEOne (G ⧸ T) p) :
    ∃ N M : Subgroup G, N.Normal ∧ M.Normal ∧ T ≤ N ∧ N ≤ M ∧ ¬ p ∣ T.relIndex N ∧
      (∃ k : ℕ, N.relIndex M = p ^ k) ∧ ¬ p ∣ M.index := by
  obtain ⟨N, M, hN, hM, hNM, hcard, ⟨k, hk⟩, hidx⟩ := h
  have hπ := QuotientGroup.mk'_surjective T
  refine ⟨N.comap (QuotientGroup.mk' T), M.comap (QuotientGroup.mk' T), hN.comap _, hM.comap _,
    QuotientGroup.le_comap_mk' T N, comap_mono hNM, ?_, ⟨k, ?_⟩, ?_⟩
  · have h := relIndex_ker (K := N.comap (QuotientGroup.mk' T)) (QuotientGroup.mk' T)
    rw [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective hπ] at h
    rwa [h]
  · rw [relIndex_comap, map_comap_eq_self_of_surjective hπ, hk]
  · rwa [index_comap_of_surjective _ hπ]

/-- An extension of a group of order prime to `p` by a group of `p`-length at most one has
`p`-length at most one. -/
private lemma pLengthLEOne_of_quotient {p : ℕ} (hp : p.Prime) (T : Subgroup G) [T.Normal]
    (hT : ¬ p ∣ Nat.card T) (h : PLengthLEOne (G ⧸ T) p) : PLengthLEOne G p := by
  obtain ⟨N, M, hN, hM, hTN, hNM, hcard, hk, hidx⟩ := exists_series_of_quotient T h
  refine ⟨N, M, hN, hM, hNM, ?_, hk, hidx⟩
  rw [← relIndex_mul_card T N, inf_of_le_left hTN]
  exact hp.not_dvd_mul hcard hT

/-- If the normal subgroups `A` and `B` of `G` meet trivially and both `G ⧸ A` and `G ⧸ B` have
`p`-length at most one, then so does `G`. -/
private lemma pLengthLEOne_of_inf_eq_bot {p : ℕ} (hp : p.Prime) {A B : Subgroup G} [A.Normal]
    [B.Normal] (hAB : A ⊓ B = ⊥) (hA : PLengthLEOne (G ⧸ A) p) (hB : PLengthLEOne (G ⧸ B) p) :
    PLengthLEOne G p := by
  obtain ⟨N₁, M₁, _, _, -, hNM₁, hN₁, ⟨k₁, hk₁⟩, hM₁⟩ := exists_series_of_quotient A hA
  obtain ⟨N₂, M₂, _, _, -, hNM₂, hN₂, ⟨k₂, hk₂⟩, hM₂⟩ := exists_series_of_quotient B hB
  refine ⟨N₁ ⊓ N₂, M₁ ⊓ M₂, inferInstance, inferInstance, inf_le_inf hNM₁ hNM₂, ?_, ?_, ?_⟩
  · rw [← relIndex_bot_left, ← hAB, ← relIndex_inf_mul_relIndex]
    exact hp.not_dvd_mul
      (fun h ↦ hN₁ (h.trans (relIndex_dvd_relIndex (inf_le_right.trans inf_le_left))))
      (fun h ↦ hN₂ (h.trans (relIndex_dvd_relIndex inf_le_right)))
  · have h : (N₁ ⊓ N₂).relIndex (M₁ ⊓ M₂) ∣ p ^ (k₁ + k₂) := by
      rw [← relIndex_inf_mul_relIndex, pow_add, ← hk₁, ← hk₂]
      exact mul_dvd_mul (relIndex_dvd_relIndex (inf_le_right.trans inf_le_left))
        (relIndex_dvd_relIndex inf_le_right)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨k, hk⟩
  · rw [index_inf]
    exact hp.not_dvd_mul (fun h ↦ hM₁ (h.trans (relIndex_dvd_index_of_normal _ _))) hM₂

/-- A finite group with a normal `p`-subgroup of index prime to `p` has `p`-length at most one. -/
private lemma pLengthLEOne_of_isPGroup [Finite G] {p : ℕ} [Fact p.Prime] {T : Subgroup G}
    [T.Normal] (hT : IsPGroup p T) (hidx : ¬ p ∣ T.index) : PLengthLEOne G p := by
  refine ⟨⊥, T, inferInstance, inferInstance, bot_le, ?_, ?_, hidx⟩
  · rw [card_bot]
    exact (Fact.out : p.Prime).not_dvd_one
  · rw [relIndex_bot_left]
    exact IsPGroup.iff_card.mp hT

/-- If a finite group is generated by a normal `p`-subgroup `N` and a subgroup `M` with a normal
Sylow `p`-subgroup, then it has `p`-length at most one. -/
private lemma pLengthLEOne_of_sylow_normal [Finite G] {p : ℕ} [Fact p.Prime] {N M : Subgroup G}
    [N.Normal] (hN : IsPGroup p N) (hsup : M ⊔ N = ⊤) (S : Sylow p M)
    (hS : (S : Subgroup M).Normal) : PLengthLEOne G p := by
  set T : Subgroup G := (S : Subgroup M).map M.subtype ⊔ N
  have hMT : M ⊔ T = ⊤ := top_le_iff.mp (hsup ▸ sup_le_sup_left le_sup_right M)
  have hT : T.Normal := by
    rw [← normalizer_eq_top_iff, ← top_le_iff, ← hsup]
    refine sup_le ?_ (le_sup_right.trans le_normalizer)
    refine le_trans (le_inf ?_ le_normalizer_of_normal) (inf_normalizer_le_normalizer_sup _ _)
    refine (normal_subgroupOf_iff_le_normalizer (map_subtype_le _)).mp ?_
    rwa [subgroupOf, comap_map_eq_self_of_injective M.subtype_injective]
  refine pLengthLEOne_of_isPGroup ((S.isPGroup.map M.subtype).to_sup_of_normal_right hN)
    fun h ↦ S.not_dvd_index (h.trans ?_)
  rw [← relIndex_top_right, ← hMT, relIndex_sup_right]
  refine (relIndex_dvd_of_le_left M le_sup_left).trans (dvd_of_eq ?_)
  rw [relIndex, subgroupOf, comap_map_eq_self_of_injective M.subtype_injective]

/-! ### Minimal normal subgroups and their complements -/

/-- A nontrivial finite soluble group has a minimal normal subgroup, and it is abelian. -/
private lemma exists_minimal_normal [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≤ centralizer N ∧
      ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N := by
  obtain ⟨N, ⟨_, hN⟩, hmin⟩ := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}.toFinite.exists_minimal
    ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨N, inferInstance, hN, commutator_eq_bot_iff_le_centralizer.mp ?_, fun L hL hLN ↦ ?_⟩
  · by_contra h
    exact (Group.IsSolvable.commutator_lt_of_ne_bot hN).not_ge
      (hmin ⟨commutator_normal N N, h⟩ (commutator_le_left N N))
  · exact or_iff_not_imp_left.mpr fun h ↦ hLN.antisymm (hmin ⟨hL, h⟩ hLN)

/-- An abelian minimal normal subgroup of a finite group is a `p`-group for every prime `p`
dividing its order. -/
private lemma isPGroup_of_minimal_normal [Finite G] {p : ℕ} [Fact p.Prime] {N : Subgroup G}
    [N.Normal] (hab : N ≤ centralizer N)
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) (hp : p ∣ Nat.card N) :
    IsPGroup p N := by
  obtain ⟨S⟩ : Nonempty (Sylow p N) := inferInstance
  have : IsMulCommutative N := le_centralizer_iff_isMulCommutative.mp hab
  have : (S : Subgroup N).Characteristic := S.characteristic_of_normal inferInstance
  have hS : (S : Subgroup N).map N.subtype = N :=
    (hmin _ inferInstance (map_subtype_le _)).resolve_left fun h ↦
      S.ne_bot_of_dvd_card hp ((map_eq_bot_iff_of_injective _ N.subtype_injective).mp h)
  exact hS ▸ S.isPGroup.map N.subtype

/-- If `N ≤ K` are normal subgroups of a finite group and `N` is soluble of order prime to
`[K : N]`, then `N` has a complement in `K` whose normalizer generates the group together with
`N`. -/
private lemma exists_complement_normalizer_sup_eq_top [Finite G] {N K : Subgroup G} [N.Normal]
    [K.Normal] [Group.IsSolvable N] (hNK : N ≤ K) (hcop : (Nat.card N).Coprime (N.relIndex K)) :
    ∃ H : Subgroup G, H ⊓ N = ⊥ ∧ H ⊔ N = K ∧ normalizer (H : Set G) ⊔ N = ⊤ := by
  have hcop' : (Nat.card (N.subgroupOf K)).Coprime (N.subgroupOf K).index := by
    rwa [Nat.card_congr (subgroupOfEquivOfLe hNK).toEquiv]
  have : Group.IsSolvable (N.subgroupOf K) :=
    Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hNK).toMonoidHom)
      (subgroupOfEquivOfLe hNK).injective
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hcop'
  refine ⟨H.map K.subtype, ?_, ?_, top_le_iff.mp fun g _ ↦ ?_⟩
  · refine (eq_bot_iff_forall _).mpr ?_
    rintro _ ⟨⟨h, hh, rfl⟩, hN⟩
    exact congrArg K.subtype (mem_bot.mp (hH.disjoint.le_bot ⟨hN, hh⟩))
  · rw [← map_subgroupOf_eq_of_le hNK, ← Subgroup.map_sup, sup_comm, hH.sup_eq_top,
      ← MonoidHom.range_eq_map, range_subtype]
  · -- The conjugate of `H` by `g` is another complement, so some `n` in `N` gives the same one.
    have hcard : Nat.card (H.map (MulAut.conjNormal g : MulAut K).toMonoidHom) = Nat.card H :=
      card_map_of_injective (MulAut.conjNormal g : MulAut K).injective
    have hg := isComplement'_of_coprime (hcard ▸ hH.card_mul_card)
      (hcard ▸ hH.symm.index_eq_card ▸ hcop')
    obtain ⟨n, hn, hng⟩ :=
      SchurZassenhausWanted.schur_zassenhaus_conjugate_complements _ hcop' _ _ hH hg
    have h : MulAut.conj (n : G) • H.map K.subtype = MulAut.conj g • H.map K.subtype := by
      have h := congrArg (map K.subtype) hng
      rw [map_map, map_map] at h
      exact (map_map H (MulAut.conj (n : G)).toMonoidHom K.subtype).trans
        (h.trans (map_map H (MulAut.conj g).toMonoidHom K.subtype).symm)
    rw [sup_comm, ← mul_inv_cancel_left (n : G) g]
    refine mul_mem_sup hn (mem_normalizer_iff_map_conj_eq.mpr ?_)
    change MulAut.conj ((n : G)⁻¹ * g) • H.map K.subtype = _
    rw [map_mul, mul_smul, ← h, map_inv, inv_smul_smul]

/-- A proper subgroup that generates the group together with an abelian minimal normal subgroup
`N` meets `N` trivially and is maximal. -/
private lemma inf_eq_bot_and_isCoatom {N M : Subgroup G} [N.Normal] (hab : N ≤ centralizer N)
    (hmin : ∀ L : Subgroup G, L.Normal → L ≤ N → L = ⊥ ∨ L = N) (hsup : M ⊔ N = ⊤)
    (hM : M ≠ ⊤) : M ⊓ N = ⊥ ∧ IsCoatom M := by
  have hinf (X : Subgroup G) (hXN : X ⊔ N = ⊤) (hX : X ≠ ⊤) : X ⊓ N = ⊥ := by
    have hnormal : (X ⊓ N).Normal := by
      rw [← normalizer_eq_top_iff, ← top_le_iff, ← hXN]
      refine sup_le (le_normalizer_iff.mpr fun x hx y hy ↦ ?_)
        (le_normalizer_iff.mpr fun x hx y hy ↦ ?_)
      · exact ⟨X.mul_mem (X.mul_mem hx hy.1) (X.inv_mem hx), ‹N.Normal›.conj_mem y hy.2 x⟩
      · rwa [← mem_centralizer_iff.mp (hab hx) y hy.2, mul_inv_cancel_right]
    refine (hmin _ hnormal inf_le_right).resolve_right fun h ↦ hX ?_
    rwa [sup_eq_left.mpr (inf_eq_right.mp h)] at hXN
  refine ⟨hinf M hsup hM, hM, fun X hMX ↦ by_contra fun hX ↦ hMX.not_ge fun x hx ↦ ?_⟩
  obtain ⟨m, hm, y, hy, rfl⟩ := mem_sup_of_normal_right.mp (hsup ▸ mem_top x)
  have hyX : y ∈ X ⊓ N := ⟨(X.mul_mem_cancel_left (hMX.le hm)).mp hx, hy⟩
  rw [hinf X (top_le_iff.mp (hsup ▸ sup_le_sup_right hMX.le N)) hX, mem_bot] at hyX
  rwa [hyX, mul_one]

/-! ### Maximal subgroups whose order involves every prime divisor of the group order -/

/-- A subgroup of `p`-power index whose order is divisible by `p` has an order with the same prime
divisors as the order of the group. -/
private lemma primeFactors_card_eq [Finite G] {p k : ℕ} (hp : p.Prime) {X : Subgroup G}
    (hX : X.index ∣ p ^ k) (hpX : p ∣ Nat.card X) :
    (Nat.card X).primeFactors = (Nat.card G).primeFactors := by
  rw [← X.card_mul_index, Nat.primeFactors_mul Nat.card_pos.ne' index_ne_zero_of_finite, eq_comm,
    Finset.union_eq_left]
  intro q hq
  have hq' := Nat.prime_of_mem_primeFactors hq
  rw [(Nat.prime_dvd_prime_iff_eq hq' hp).mp
    (hq'.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hq).trans hX))]
  exact hp.mem_primeFactors hpX Nat.card_pos.ne'

/-- Let `K ≤ P` be normal subgroups of a finite group with `[P : K]` a nontrivial power of `p` and
`[G : P]` prime to `p`. Then some maximal subgroup contains `K` and has index dividing
`[P : K]`. -/
private lemma exists_isCoatom_index_dvd [Finite G] {p k : ℕ} (hp : p.Prime) {K P : Subgroup G}
    [K.Normal] [P.Normal] (hKP : K ≤ P) (hk : K.relIndex P = p ^ k) (hk0 : k ≠ 0)
    (hP : ¬ p ∣ P.index) : ∃ X : Subgroup G, IsCoatom X ∧ K ≤ X ∧ X.index ∣ p ^ k := by
  have hπ := QuotientGroup.mk'_surjective K
  have hcard : Nat.card (P.map (QuotientGroup.mk' K)) = p ^ k := by
    rw [← relIndex_ker, QuotientGroup.ker_mk', hk]
  have hcop : (Nat.card (P.map (QuotientGroup.mk' K))).Coprime
      (P.map (QuotientGroup.mk' K)).index := by
    rw [hcard, index_map_eq P hπ (by rwa [QuotientGroup.ker_mk'])]
    exact (hp.coprime_iff_not_dvd.mpr hP).pow_left k
  have : (P.map (QuotientGroup.mk' K)).Normal := ‹P.Normal›.map _ hπ
  obtain ⟨Y, hY⟩ := exists_right_complement'_of_coprime hcop
  have hidx : (Y.comap (QuotientGroup.mk' K)).index = p ^ k := by
    rw [index_comap_of_surjective _ hπ, hY.index_eq_card, hcard]
  have hne : Y.comap (QuotientGroup.mk' K) ≠ ⊤ := by
    rw [Ne, ← index_eq_one, hidx]
    exact (one_lt_pow₀ hp.one_lt hk0).ne'
  obtain ⟨X, hX, hYX⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  exact ⟨X, hX, (QuotientGroup.le_comap_mk' K Y).trans hYX, hidx ▸ index_dvd_of_le hYX⟩

/-- Let `N` be a normal abelian `p`-subgroup of a finite group, and let the subgroup `M` generate
the group together with `N`. If a subgroup containing `N` has a nontrivial normal Sylow
`r`-subgroup for a prime `r ≠ p`, then `M` contains a nontrivial normal subgroup of the group. -/
private lemma exists_normal_ne_bot_le [Finite G] {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hrp : r ≠ p) {N M X : Subgroup G} [N.Normal] (hN : IsPGroup p N) (hab : N ≤ centralizer N)
    (hsup : M ⊔ N = ⊤) (hNX : N ≤ X) (hr : r ∣ Nat.card X) (R : Sylow r X)
    (hR : (R : Subgroup X).Normal) : ∃ C : Subgroup G, C.Normal ∧ C ≠ ⊥ ∧ C ≤ M := by
  obtain ⟨⟨x, hxR⟩, hx⟩ := exists_prime_orderOf_dvd_card' r (R.dvd_card_of_dvd_card hr)
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact (Fact.out : r.Prime).ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr rfl))
  have hdisj : Disjoint (R : Subgroup X) (N.subgroupOf X) :=
    IsPGroup.disjoint_of_ne r p hrp _ _ R.isPGroup hN.comap_subtype
  -- The element `x` centralizes `N`, and so does its component in `M`.
  have hxN : (x : G) ∈ centralizer N := mem_centralizer_iff.mpr fun y hy ↦
    congrArg Subtype.val (commute_of_normal_of_disjoint _ _ hR inferInstance hdisj x
      ⟨y, hNX hy⟩ hxR hy).eq.symm
  obtain ⟨m, hm, y, hy, hmy⟩ := mem_sup_of_normal_right.mp (hsup ▸ mem_top (x : G))
  refine ⟨centralizer N ⊓ M, ?_, fun h ↦ ?_, inf_le_right⟩
  · rw [← normalizer_eq_top_iff, ← top_le_iff, ← hsup]
    refine sup_le (le_normalizer_iff.mpr fun a ha b hb ↦ ?_)
      (le_normalizer_iff.mpr fun a ha b hb ↦ ?_)
    · exact ⟨(inferInstance : (centralizer (N : Set G)).Normal).conj_mem b hb.1 a,
        M.mul_mem (M.mul_mem ha hb.2) (M.inv_mem ha)⟩
    · rwa [mem_centralizer_iff.mp hb.1 a ha, mul_inv_cancel_right]
  · have hmC : m ∈ centralizer N ⊓ M :=
      ⟨((centralizer (N : Set G)).mul_mem_cancel_right (hab hy)).mp (hmy ▸ hxN), hm⟩
    rw [h, mem_bot] at hmC
    rw [hmC, one_mul] at hmy
    exact hx1 (mem_bot.mp (hdisj.le_bot ⟨hxR, show (x : G) ∈ N from hmy ▸ hy⟩))

/-! ### The theorem -/

/-- Monakhov's condition passes to quotients of finite groups. -/
private lemma maximalFullPrimeSupersoluble_quotient [Finite G]
    (hG : MaximalFullPrimeSupersoluble G) (T : Subgroup G) [T.Normal] :
    MaximalFullPrimeSupersoluble (G ⧸ T) := by
  intro M hM hπM
  have hπ := QuotientGroup.mk'_surjective T
  refine isSupersoluble_of_surjective ((QuotientGroup.mk' T).subgroupComap_surjective M hπ)
    (hG _ (isCoatom_comap_of_surjective hπ hM) ?_)
  have hcard : Nat.card (M.comap (QuotientGroup.mk' T)) = Nat.card T * Nat.card M :=
    QuotientGroup.card_preimage_mk T (M : Set (G ⧸ T))
  rw [hcard, card_eq_card_quotient_mul_card_subgroup T, mul_comm (Nat.card T),
    Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne', hπM,
    Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne']

/-- A finite soluble group with Monakhov's condition has `p`-length at most one if all its proper
quotients do. -/
private lemma pLengthLEOne_of_forall_quotient [Finite G] [Group.IsSolvable G] {p : ℕ}
    [Fact p.Prime] (hG : MaximalFullPrimeSupersoluble G)
    (hquot : ∀ (T : Subgroup G) [T.Normal], T ≠ ⊥ → PLengthLEOne (G ⧸ T) p) :
    PLengthLEOne G p := by
  have hp : p.Prime := Fact.out
  by_cases h0 : ∃ T : Subgroup G, T.Normal ∧ T ≠ ⊥ ∧ ¬ p ∣ Nat.card T
  · obtain ⟨T, _, hT, hpT⟩ := h0
    exact pLengthLEOne_of_quotient hp T hpT (hquot T hT)
  push Not at h0
  rcases subsingleton_or_nontrivial G with _ | _
  · exact pLengthLEOne_of_isPGroup (T := ⊤) (IsPGroup.of_subsingleton p _)
      (index_top (G := G) ▸ hp.not_dvd_one)
  -- A minimal normal subgroup `N` is an abelian `p`-group, and `G ⧸ N` gives `N ≤ K ≤ P`.
  obtain ⟨N, _, hN1, hab, hmin⟩ := exists_minimal_normal (G := G)
  have hpN : p ∣ Nat.card N := h0 N inferInstance hN1
  have hN : IsPGroup p N := isPGroup_of_minimal_normal hab hmin hpN
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hN
  obtain ⟨K, P, _, _, hNK, hKP, hpK, ⟨k, hk⟩, hpP⟩ := exists_series_of_quotient N (hquot N hN1)
  -- The complement `H` of `N` in `K` is trivial or has a normalizer `M` that complements `N`.
  obtain ⟨H, hHN, hHK, hsup⟩ := exists_complement_normalizer_sup_eq_top hNK
    (hj ▸ (hp.coprime_iff_not_dvd.mpr hpK).pow_left j)
  by_cases hH : H = ⊥
  · refine pLengthLEOne_of_isPGroup (T := P) (IsPGroup.of_card (n := k + j) ?_) hpP
    have hKN : K = N := by rw [← hHK, hH, bot_sup_eq]
    rw [← relIndex_mul_card K P, inf_of_le_left hKP, hk, hKN, hj, pow_add]
  set M : Subgroup G := normalizer (H : Set G)
  have hM : M ≠ ⊤ := by
    intro h
    apply hpK
    rw [← hHK, relIndex_sup_right, ← mul_one (N.relIndex H), ← card_bot (G := G), ← hHN,
      inf_comm, relIndex_mul_card]
    exact h0 H (normalizer_eq_top_iff.mp h) hH
  obtain ⟨hMN, hMmax⟩ := inf_eq_bot_and_isCoatom hab hmin hsup hM
  obtain ⟨S⟩ : Nonempty (Sylow p M) := inferInstance
  by_cases hS : (S : Subgroup M).Normal
  · exact pLengthLEOne_of_sylow_normal hN hsup S hS
  -- Now `p` divides `|M|`, so `M` is supersoluble, and `p` is not the largest prime divisor `r`.
  have hpM : p ∣ Nat.card M := by
    refine (S.isPGroup.card_eq_or_dvd.resolve_left fun h ↦ hS ?_).trans (card_subgroup_dvd_card _)
    rw [card_eq_one.mp h]
    infer_instance
  have hπM := primeFactors_card_eq hp (hj ▸ index_dvd_card_of_sup_eq_top hsup) hpM
  obtain ⟨r, hr, hmax⟩ := (Nat.card G).primeFactors.exists_max_image id
    ⟨p, hp.mem_primeFactors (hpM.trans (card_subgroup_dvd_card M)) Nat.card_pos.ne'⟩
  have : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  have hle (L : Subgroup G) (q : ℕ) (hq : q.Prime) (hqL : q ∣ Nat.card L) : q ≤ r :=
    hmax q (hq.mem_primeFactors (hqL.trans (card_subgroup_dvd_card L)) Nat.card_pos.ne')
  have hrp : r ≠ p := by
    rintro rfl
    exact hS (sylow_normal_of_isSupersoluble (hG M hMmax hπM) (hle M) S)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hNM : N.index = Nat.card M := by
      rw [← relIndex_top_right, ← hsup, relIndex_sup_right, ← relIndex_mul_card N M, inf_comm,
        hMN, card_bot, mul_one]
    rw [← hNM, ← relIndex_mul_index hNK, ← relIndex_mul_index hKP, hk, pow_zero, one_mul] at hpM
    exact hp.not_dvd_mul hpK hpP hpM
  -- A maximal subgroup `X` above `K` is supersoluble too, with a normal Sylow `r`-subgroup.
  obtain ⟨X, hXmax, hKX, hXidx⟩ := exists_isCoatom_index_dvd hp hKP hk hk0 hpP
  have hπX := primeFactors_card_eq hp hXidx (hpN.trans (card_dvd_of_le (hNK.trans hKX)))
  obtain ⟨R⟩ : Nonempty (Sylow r X) := inferInstance
  obtain ⟨C, _, hC1, hCM⟩ := exists_normal_ne_bot_le hrp hN hab hsup (hNK.trans hKX)
    (Nat.dvd_of_mem_primeFactors (hπX ▸ hr)) R
    (sylow_normal_of_isSupersoluble (hG X hXmax hπX) (hle X) R)
  exact pLengthLEOne_of_inf_eq_bot hp
    (le_bot_iff.mp ((inf_le_inf_right N hCM).trans hMN.le)) (hquot C hC1) (hquot N hN1)

/-- A finite soluble group with Monakhov's condition has `p`-length at most one for every prime
`p`. -/
private theorem pLengthLEOne_of_maximalFullPrimeSupersoluble [Finite G] [Group.IsSolvable G]
    {p : ℕ} [Fact p.Prime] (hG : MaximalFullPrimeSupersoluble G) : PLengthLEOne G p := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    refine pLengthLEOne_of_forall_quotient hG fun T _ hT ↦
      ih _ ?_ (maximalFullPrimeSupersoluble_quotient hG T) rfl
    rw [← hn, card_eq_card_quotient_mul_card_subgroup T]
    exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot T).mpr hT)

/--
**Moretó: soluble groups in Kourovka 19.55 have p-length at most one.** Let $G$ be a finite
soluble group in which every maximal subgroup $H$ with $\pi(H) = \pi(G)$ is supersoluble, where
$\pi(X)$ is the set of primes dividing the order of $X$. Then for every prime $p$ the group $G$ has
$p$-length at most $1$: there are normal subgroups $N \le M$ of $G$ such that $p$ does not divide
$|N|$, the index $[M : N]$ is a power of $p$, and $p$ does not divide $[G : M]$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 19.55 (V. S.
Monakhov); resolution: A. Moretó, Finite groups whose maximal subgroups of order divisible by all
the primes are supersolvable, Monatsh. Math. 195 (2021), no. 3, 497-500 (arXiv:2010.04808),
Theorem A (every nonabelian simple group occurs as a composition factor), Theorem B (solvable
examples of arbitrarily large nilpotency length and rank) and Theorem C (the p-length is 1 for every
prime divisor p of |G|); Kourovka Archive, Problem 19.55, https://arxiv.org/abs/2010.04808.
-/
public theorem pLengthAtMostOne_holds : pLengthAtMostOne := by
  intro G _ _ _ hG p hp
  have : Fact p.Prime := ⟨hp⟩
  exact pLengthLEOne_of_maximalFullPrimeSupersoluble hG

end MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
