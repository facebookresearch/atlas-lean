/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoAutomorphismSquare.Eigenfunction
public import MathlibExt.GroupTheory.TwoAutomorphismSquare.SylowTwo
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Transfer

/-!
# Isolated involutions that are squares

Let `x` be an element of a finite group `H` with `x ^ 4 = 1` that centralizes a Sylow `2`-subgroup
of `H`, and suppose that the product of `x ^ 2` with each of its conjugates has odd order
(`IsIsolated`). Then these products lie in a normal subgroup of odd order
(`IsIsolated.centralModOdd`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoAutomorphismSquare

open Subgroup

universe v

/-- **Central modulo a normal subgroup of odd order.** The predicate on an element $t$ of a group
$H$ that $H$ has a normal subgroup $N$ of odd order with $t \cdot h t h^{-1} \in N$ for every
$h \in H$. Equivalently, the image of $t$ in $H / N$ is central and its square is $1$. -/
def CentralModOdd {H : Type*} [Group H] (t : H) : Prop :=
  ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ h, t * (h * t * h⁻¹) ∈ N

/-- **Elements whose square is an isolated involution.** The predicate on an element $x$ of a group
$H$ that $x^4 = 1$, that $x^2 \cdot h x^2 h^{-1}$ has odd order for every $h \in H$, and that $x$
commutes with every element of some $2$-subgroup of odd index in $H$. If $H$ is finite, such a
subgroup is a Sylow $2$-subgroup of $H$. The case $x^2 = 1$ is allowed. -/
structure IsIsolated {H : Type*} [Group H] (x : H) : Prop where
  /-- The fourth power of $x$ is $1$. -/
  pow_four : x ^ 4 = 1
  /-- The product of $x^2$ with each of its conjugates $h x^2 h^{-1}$ has odd order. -/
  odd_mul_conj : ∀ h, Odd (orderOf (x ^ 2 * (h * x ^ 2 * h⁻¹)))
  /-- Some $2$-subgroup $T$ of odd index in $H$ consists of elements that commute with $x$. -/
  commute_sylow : ∃ T, IsSylowTwo T ⊤ ∧ ∀ s ∈ T, Commute s x

-- The induction hypothesis: the theorem for groups of order less than `n`.
private def CentralBelow (n : ℕ) : Prop :=
  ∀ (K : Type v) [Group K] [Finite K], Nat.card K < n →
    ∀ x : K, IsIsolated x → CentralModOdd (x ^ 2)

section Reductions
variable {H : Type v} [Group H] {x : H}

private theorem IsIsolated.sq_sq (hx : IsIsolated x) : (x ^ 2) ^ 2 = 1 := by
  rw [← pow_mul]; exact hx.pow_four

variable [Finite H]

-- The theorem for a proper subgroup `K` in which `x` centralizes a Sylow `2`-subgroup.
private theorem IsIsolated.exists_of_ne_top (hx : IsIsolated x) (ih : CentralBelow.{v} (Nat.card H))
    {K R : Subgroup H} (hK : K ≠ ⊤) (hxK : x ∈ K) (hR : IsSylowTwo R K)
    (hRx : ∀ s ∈ R, Commute s x) :
    ∃ M ≤ K, Odd (Nat.card M) ∧ (∀ c ∈ K, ∀ m ∈ M, c * m * c⁻¹ ∈ M) ∧
      ∀ c ∈ K, x ^ 2 * (c * x ^ 2 * c⁻¹) ∈ M := by
  have hlt : Nat.card K < Nat.card H := by
    simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr hK)
  obtain ⟨N, hN1, hN2, hN3⟩ := ih K hlt ⟨x, hxK⟩
    { pow_four := Subtype.ext hx.pow_four
      odd_mul_conj := fun h => by rw [← Subgroup.orderOf_coe]; exact hx.odd_mul_conj h
      commute_sylow := ⟨R.subgroupOf K,
        { le := le_top
          isPGroup := hR.isPGroup.comap_subtype
          odd_relIndex := by rw [relIndex_top_right]; exact hR.odd_relIndex },
        fun s hs => Subtype.ext (hRx _ hs)⟩ }
  refine ⟨N.map K.subtype, ?_, ?_, ?_, fun c hc => ⟨_, hN3 ⟨c, hc⟩, rfl⟩⟩
  · rintro _ ⟨a, _, rfl⟩; exact a.2
  · rw [card_map_of_injective K.subtype_injective]; exact hN2
  · rintro c hc _ ⟨a, ha, rfl⟩
    exact ⟨⟨c, hc⟩ * a * ⟨c, hc⟩⁻¹, hN1.conj_mem a ha _, rfl⟩

-- The theorem modulo a nontrivial normal subgroup `N0`, pulled back to `H`.
private theorem IsIsolated.exists_of_normal (hx : IsIsolated x) (ih : CentralBelow.{v} (Nat.card H))
    {N0 : Subgroup H} [N0.Normal] (hN0 : N0 ≠ ⊥) :
    ∃ (N : Subgroup H) (m : ℕ), N.Normal ∧ N0 ≤ N ∧ Odd m ∧ Nat.card N = Nat.card N0 * m ∧
      ∀ h, x ^ 2 * (h * x ^ 2 * h⁻¹) ∈ N := by
  have hf : Function.Surjective (QuotientGroup.mk' N0) := QuotientGroup.mk'_surjective N0
  have hcard : Nat.card H = Nat.card (H ⧸ N0) * Nat.card N0 :=
    card_eq_card_quotient_mul_card_subgroup N0
  have hlt : Nat.card (H ⧸ N0) < Nat.card H := by
    rw [hcard]
    exact lt_mul_of_one_lt_right Nat.card_pos (by rwa [one_lt_card_iff_ne_bot])
  obtain ⟨T, hT, hTx⟩ := hx.commute_sylow
  obtain ⟨N, hN1, hN2, hN3⟩ := ih (H ⧸ N0) hlt (QuotientGroup.mk' N0 x)
    { pow_four := by rw [← map_pow, hx.pow_four, map_one]
      odd_mul_conj := fun h => by
        obtain ⟨h, rfl⟩ := hf h
        have h2 := orderOf_map_dvd (QuotientGroup.mk' N0) (x ^ 2 * (h * x ^ 2 * h⁻¹))
        simp only [map_mul, map_pow, map_inv] at h2
        exact (hx.odd_mul_conj h).of_dvd_nat h2
      commute_sylow := ⟨T.map (QuotientGroup.mk' N0),
        { le := le_top
          isPGroup := hT.isPGroup.map _
          odd_relIndex := by
            have := hT.odd_relIndex
            rw [relIndex_top_right] at this ⊢
            exact this.of_dvd_nat (index_map_dvd T hf) },
        by rintro _ ⟨s, hs, rfl⟩; exact (hTx s hs).map _⟩ }
  refine ⟨N.comap (QuotientGroup.mk' N0), Nat.card N, hN1.comap _, fun a ha => ?_, hN2, ?_,
    fun h => ?_⟩
  · have h : QuotientGroup.mk' N0 a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [mem_comap, h]
    exact N.one_mem
  · have h3 := card_mul_index (N.comap (QuotientGroup.mk' N0))
    rw [index_comap_of_surjective N hf, hcard, ← card_mul_index N] at h3
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) (h3.trans ?_)
    ring
  · simpa only [mem_comap, map_mul, map_pow, map_inv] using hN3 (QuotientGroup.mk' N0 h)

omit [Finite H] in
private theorem centralModOdd_of_forall_eq_one {t : H} (h : ∀ h, t * (h * t * h⁻¹) = 1) :
    CentralModOdd t :=
  ⟨⊥, inferInstance, by simp, fun g => by rw [h g]; exact one_mem _⟩

private theorem IsIsolated.of_odd (hx : IsIsolated x) (ih : CentralBelow.{v} (Nat.card H))
    {N0 : Subgroup H} (hn : N0.Normal) (hN0 : N0 ≠ ⊥) (hodd : Odd (Nat.card N0)) :
    CentralModOdd (x ^ 2) := by
  obtain ⟨N, m, hN1, _, hm, hN3, hN4⟩ := hx.exists_of_normal ih hN0
  exact ⟨N, hN1, by rw [hN3]; exact hodd.mul hm, hN4⟩

-- A central involution `z` settles the theorem: a normal subgroup `N` of order `2 * m` with `m` odd
-- that contains `z` has a complement to `⟨z⟩`, which consists of its elements of odd order.
private theorem IsIsolated.of_central (hx : IsIsolated x) (ih : CentralBelow.{v} (Nat.card H))
    {z : H} (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) (hzc : ∀ g, Commute g z) : CentralModOdd (x ^ 2) := by
  have := normal_of_le_center (zpowers_le.mpr (mem_center_iff.mpr hzc))
  have hzo := orderOf_eq_prime hz2 hz1
  obtain ⟨N, m, hN1, hN2, hm, hN3, hN4⟩ := hx.exists_of_normal ih (N0 := zpowers z)
    (by rwa [Ne, zpowers_eq_bot])
  rw [Nat.card_zpowers, hzo] at hN3
  let z' : N := ⟨z, hN2 (mem_zpowers z)⟩
  have := normal_of_le_center (zpowers_le.mpr
    (mem_center_iff.mpr fun g => Subtype.ext (hzc g) : z' ∈ center N))
  have hz' : Nat.card (zpowers z') = 2 := by
    rw [Nat.card_zpowers, ← hzo, ← Subgroup.orderOf_coe]
  have hidx : (zpowers z').index = m := by
    have := card_mul_index (zpowers z')
    rw [hz', hN3] at this
    omega
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime (N := zpowers z') (by
    rw [hz', hidx]; exact Nat.coprime_two_left.mpr hm)
  have hK1 : K.index = 2 := by rw [hK.index_eq_card, hz']
  have hK2 : Nat.card K = m := by
    have := card_mul_index K
    rw [hK1, hN3] at this
    omega
  have hKodd : ∀ a : N, a ∈ K ↔ Odd (orderOf (a : H)) := by
    intro a
    rw [Subgroup.orderOf_coe]
    refine ⟨fun ha => hm.of_dvd_nat (hK2 ▸ K.orderOf_dvd_natCard ha), ?_⟩
    rintro ⟨l, hl⟩
    have h1 := sq_mem_of_index_two hK1 (a ^ (l + 1))
    rwa [← pow_mul, show (l + 1) * 2 = (2 * l + 1) + 1 by ring, pow_succ, ← hl,
      pow_orderOf_eq_one, one_mul] at h1
  refine ⟨K.map N.subtype, ⟨?_⟩, ?_, fun h => ⟨⟨_, hN4 h⟩, (hKodd _).mpr (hx.odd_mul_conj h), rfl⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ g
    refine ⟨⟨_, hN1.conj_mem _ a.2 g⟩, (hKodd _).mpr ?_, rfl⟩
    rw [orderOf_conj]
    exact (hKodd a).mp ha
  · rw [card_map_of_injective N.subtype_injective, hK2]; exact hm

omit [Finite H] in
-- A subgroup `K` that contains all conjugates of `t`, and in which the theorem holds, settles it.
private theorem centralModOdd_of_subgroup {t : H} (ht : t ^ 2 = 1)
    (hO : ∀ h, Odd (orderOf (t * (h * t * h⁻¹)))) {K M : Subgroup H}
    (hK : ∀ h, h * t * h⁻¹ ∈ K) (hM : Odd (Nat.card M))
    (hMt : ∀ c ∈ K, t * (c * t * c⁻¹) ∈ M) : CentralModOdd t := by
  have hD : ∀ h, t * (h * t * h⁻¹) ∈ M := by
    intro h
    obtain ⟨l, hl⟩ := exists_pow_conj_eq (s := h * t * h⁻¹) ht
      (by rw [conj_pow, ht, mul_one, mul_inv_cancel]) (hO h)
    rw [← hl]
    exact hMt _ (K.pow_mem (K.mul_mem (by simpa using hK 1) (hK h)) l)
  refine ⟨M.normalCore, inferInstance, hM.of_dvd_nat (card_dvd_of_le M.normalCore_le),
    fun h g => ?_⟩
  have h2 : g * (t * (h * t * h⁻¹)) * g⁻¹ =
      (t * (g * t * g⁻¹))⁻¹ * (t * ((g * h) * t * (g * h)⁻¹)) := by
    calc g * (t * (h * t * h⁻¹)) * g⁻¹
        = (g * t * g⁻¹) * ((g * h) * t * (g * h)⁻¹) := by group
      _ = (g * t⁻¹ * g⁻¹) * ((g * h) * t * (g * h)⁻¹) := by rw [inv_eq_self_of_sq_eq_one ht]
      _ = _ := by group
  rw [h2]
  exact M.mul_mem (M.inv_mem (hD g)) (hD (g * h))

end Reductions

section Main
variable {H : Type v} [Group H] [Finite H] {x : H}

-- A minimal counterexample contains an involution `w ≠ x ^ 2` whose centralizer has a Sylow
-- `2`-subgroup `R` that contains `w` and `x`, commutes with `x`, and is also a Sylow `2`-subgroup
-- of the centralizer of `x ^ 2 * w`.
private theorem IsIsolated.exists_involution (hx : IsIsolated x) (hx2 : x ^ 2 ≠ 1)
    (hn : ¬ CentralModOdd (x ^ 2))
    (hO : ∀ N : Subgroup H, N.Normal → Odd (Nat.card N) → N = ⊥) :
    ∃ (w : H) (R : Subgroup H), w ^ 2 = 1 ∧ w ≠ 1 ∧ w ≠ x ^ 2 ∧ (∀ s ∈ R, Commute s x) ∧ x ∈ R ∧
      w ∈ R ∧ IsSylowTwo R (centralizer {w}) ∧ IsSylowTwo R (centralizer {x ^ 2 * w}) := by
  have htt := hx.sq_sq
  obtain ⟨T, hT, hTx⟩ := hx.commute_sylow
  have hxT : x ∈ T := hT.mem_of_commute (mem_top x) hTx (k := 2) hx.pow_four
  by_cases huniq : ∀ y ∈ T, y ^ 2 = 1 → y = 1 ∨ y = x ^ 2
  · -- the Sylow subgroup is cyclic, and has a normal complement by Burnside's transfer theorem
    exfalso
    have hTo := hT.odd_relIndex
    rw [relIndex_top_right] at hTo
    have hTo' : ¬ 2 ∣ T.index := fun h => Nat.not_even_iff_odd.mpr hTo (even_iff_two_dvd.mpr h)
    let P : Sylow 2 H := hT.isPGroup.toSylow hTo'
    have hP : (P : Subgroup H) = T := hT.isPGroup.toSylow_coe hTo'
    have hcyc : IsCyclic (P : Subgroup H) := by
      rw [hP]
      refine isCyclic_of_unique_involution hT.isPGroup (x := ⟨x, hxT⟩)
        (fun g => Subtype.ext (hTx g.1 g.2)) (fun h => hx2 (congrArg Subtype.val h))
        (Subtype.ext hx.pow_four) fun y hy => ?_
      exact (huniq y.1 y.2 (congrArg Subtype.val hy)).imp Subtype.ext Subtype.ext
    have hmin : (Nat.card H).minFac = 2 := by
      rw [Nat.minFac_eq_two_iff, ← orderOf_eq_prime htt hx2]
      exact _root_.orderOf_dvd_natCard _
    have hcomp := IsCyclic.isComplement' hmin (P := P) hcyc
    have hbot := hO _ inferInstance (by rw [← hcomp.index_eq_card, hP]; exact hTo)
    rw [hbot, isComplement'_bot_left, hP] at hcomp
    refine hn (centralModOdd_of_forall_eq_one fun h => ?_)
    rw [((hTx h (hcomp ▸ mem_top h)).pow_right 2).eq, mul_inv_cancel_right, ← pow_two, htt]
  · push Not at huniq
    obtain ⟨y, hyT, hy2, hy1, hyx⟩ := huniq
    obtain ⟨S, hyS, hS⟩ := exists_isSylowTwo (N := centralizer {y}) (P := zpowers y)
      (zpowers_le_centralizer_singleton y) (isPGroup_zpowers (k := 1) (by simpa using hy2))
    -- conjugate `S` into `T`
    obtain ⟨g, -, hg⟩ := hT.exists_conj_mem le_top hS.isPGroup
    let f : H →* H := (MulAut.conj g).toMonoidHom
    have hf : ∀ s, f s = g * s * g⁻¹ := fun s => rfl
    have hfi : Function.Injective f := (MulAut.conj g).injective
    have hR := hS.map hfi
    have hCw : (centralizer {y}).map f = centralizer {f y} := by
      ext s
      rw [mem_centralizer_singleton_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact (mem_centralizer_singleton_iff.mp hs).map f
      · intro hs
        have h1 : f (g⁻¹ * s * g) = s := by rw [hf]; group
        exact ⟨_, mem_centralizer_singleton_iff.mpr ((commute_map_iff hfi).mp (h1.symm ▸ hs)), h1⟩
    rw [hCw] at hR
    obtain ⟨w, hw⟩ : ∃ w, w = f y := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R, R = S.map f := ⟨_, rfl⟩
    rw [← hw, ← hRdef] at hR
    have hRT : R ≤ T := by rw [hRdef]; rintro _ ⟨s, hs, rfl⟩; exact hg s hs
    have hw2 : w ^ 2 = 1 := by rw [hw, ← map_pow, hy2, map_one]
    have hwR : w ∈ R := by rw [hw, hRdef]; exact mem_map_of_mem f (hyS (mem_zpowers y))
    have hRx : ∀ s ∈ R, Commute s x := fun s hs => hTx s (hRT hs)
    have hRt : ∀ s ∈ R, Commute s (x ^ 2) := fun s hs => (hRx s hs).pow_right 2
    have hRw : ∀ s ∈ R, Commute s w := fun s hs => mem_centralizer_singleton_iff.mp (hR.le hs)
    have hxR : x ∈ R := hR.mem_of_commute (mem_centralizer_singleton_iff.mpr (hRx w hwR).symm) hRx
      (k := 2) hx.pow_four
    refine ⟨w, R, hw2, ?_, ?_, hRx, hxR, hwR, hR, ?_⟩
    · rw [hw]; exact fun h => hy1 (hfi (h.trans (map_one f).symm))
    · -- otherwise `y ∈ T` is a conjugate of `x ^ 2`, and their product has odd order
      intro h
      have h1 : y = g⁻¹ * x ^ 2 * g⁻¹⁻¹ := by rw [← h, hw, hf]; group
      have h2 := hx.odd_mul_conj g⁻¹
      rw [← h1] at h2
      have h3 := eq_one_of_odd_of_two_pow h2 (k := 1) (by
        rw [pow_one, ((hTx y hyT).pow_right 2).symm.mul_pow, htt, hy2, one_mul])
      apply hyx
      rw [← inv_eq_self_of_sq_eq_one htt]
      exact eq_inv_of_mul_eq_one_right h3
    · -- a Sylow subgroup of the centralizer of `x ^ 2 * w` that contains `R` commutes with `x ^ 2`,
      -- because `x ^ 2 ∈ R`, and hence with `w`
      obtain ⟨R1, hRR1, hR1⟩ := exists_isSylowTwo (N := centralizer {x ^ 2 * w}) (P := R)
        (fun s hs => mem_centralizer_singleton_iff.mpr ((hRt s hs).mul_right (hRw s hs)))
        hR.isPGroup
      have htR1 : x ^ 2 ∈ R1 := hRR1 (R.pow_mem hxR 2)
      have hR1C : R1 ≤ centralizer {w} := by
        intro r hr
        obtain ⟨k, hk⟩ := hR1.isPGroup ⟨_, R1.mul_mem htR1 (R1.mul_mem (R1.mul_mem hr htR1)
          (R1.inv_mem hr))⟩
        have h2 := eq_one_of_odd_of_two_pow (hx.odd_mul_conj r) (congrArg Subtype.val hk)
        have h3 : Commute r (x ^ 2) := mul_inv_eq_iff_eq_mul.mp (by
          rw [eq_inv_of_mul_eq_one_right h2, inv_eq_self_of_sq_eq_one htt])
        have h4 := h3.mul_right (mem_centralizer_singleton_iff.mp (hR1.le hr))
        rw [← mul_assoc, ← pow_two, htt, one_mul] at h4
        exact mem_centralizer_singleton_iff.mpr h4
      rwa [le_antisymm hRR1 (hR.le_of_isPGroup hR1C hR1.isPGroup hRR1)]

private theorem IsIsolated.centralModOdd_of_centralBelow (hx : IsIsolated x)
    (ih : CentralBelow.{v} (Nat.card H)) : CentralModOdd (x ^ 2) := by
  classical
  have := Fintype.ofFinite H
  by_contra hn
  have htt := hx.sq_sq
  have hx2 : x ^ 2 ≠ 1 := fun h =>
    hn (centralModOdd_of_forall_eq_one fun g => by rw [h]; group)
  obtain ⟨w, R, hw2, hw1, hwx, hRx, hxR, hwR, hR, hR'⟩ := hx.exists_involution hx2 hn
    fun N h1 h2 => by_contra fun h3 => hn (hx.of_odd ih h1 h3 h2)
  have hRw : ∀ s ∈ R, Commute s w := fun s hs => mem_centralizer_singleton_iff.mp (hR.le hs)
  have htw : Commute (x ^ 2) w := (hRw x hxR).pow_left 2
  -- the centralizers of `w` and of `x ^ 2 * w` are proper subgroups
  have hcore : ∀ z : H, z ^ 2 = 1 → z ≠ 1 → Commute x z → IsSylowTwo R (centralizer {z}) →
      CentralModOddAt (x ^ 2) z := by
    intro z hz2 hz1 hzx hRz
    have hz : centralizer ({z} : Set H) ≠ ⊤ := fun h => hn (hx.of_central ih hz2 hz1 fun g =>
      mem_centralizer_singleton_iff.mp (h ▸ mem_top g))
    obtain ⟨M, hM1, hM2, hM3, hM4⟩ :=
      hx.exists_of_ne_top ih hz (mem_centralizer_singleton_iff.mpr hzx) hRz hRx
    exact ⟨M, hM2, fun m hm => (mem_centralizer_singleton_iff.mp (hM1 hm)).symm,
      fun c hc => hM3 c (mem_centralizer_singleton_iff.mpr hc.symm),
      fun c hc => hM4 c (mem_centralizer_singleton_iff.mpr hc.symm)⟩
  obtain ⟨a, ha1, ha2, ⟨ε, hε, ha3⟩, ha4, ha5⟩ := exists_invariant (C := R) htt hw2 hw1 hwx htw
    hx.odd_mul_conj
    (hcore _ (by rw [htw.mul_pow, htt, hw2, one_mul])
      (fun h => hwx (by rw [← inv_eq_self_of_sq_eq_one htt]; exact eq_inv_of_mul_eq_one_right h))
      ((Commute.refl x).pow_right 2 |>.mul_right (hRw x hxR)) hR')
    (hcore w hw2 hw1 (hRw x hxR) hR) (fun s hs => (hRx s hs).pow_right 2) hRw
  -- the elements that leave `a` invariant form a proper normal subgroup
  let N : Subgroup H :=
    { carrier := {g | ∀ y, a (g * y) = a y}
      mul_mem' := fun {g h} hg hh y => by rw [mul_assoc, hg, hh]
      one_mem' := fun y => by rw [one_mul]
      inv_mem' := fun {g} hg y => by rw [← hg (g⁻¹ * y), mul_inv_cancel_left] }
  have hNn : N.Normal := by
    refine ⟨fun g hg h y => ?_⟩
    have h1 : h * g * h⁻¹ * y = h * (g * (h⁻¹ * y * h)) * h⁻¹ := by group
    have h2 : y = h * (h⁻¹ * y * h) * h⁻¹ := by group
    rw [h1, ha1, hg, ← ha1 _ h, ← h2]
  have htN : x ^ 2 ∈ N := ha4
  have ha0 : ∀ g ∈ N, a g = 0 := fun g hg => by
    have : a (g * 1) = a 1 := hg 1
    rwa [mul_one, ha2] at this
  have hsum0 : ∑ g, a g ≠ 0 := by
    rw [ha3]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ?_
    rintro rfl
    simp at hε
  by_cases hK : N ⊔ zpowers x = ⊤
  swap
  · -- the theorem holds for the proper subgroup `N ⊔ ⟨x⟩`, which contains the conjugates of `x ^ 2`
    obtain ⟨T, hT, hTx⟩ := hx.commute_sylow
    have hxT : x ∈ T := hT.mem_of_commute (mem_top x) hTx (k := 2) hx.pow_four
    have hxK : x ∈ N ⊔ zpowers x := mem_sup_right (mem_zpowers x)
    have hTn : ∀ P : Subgroup H, P ≤ normalizer (N : Set H) := fun P => by
      rw [normalizer_eq_top]; exact le_top
    obtain ⟨P, hP⟩ : ∃ P, P = T ⊓ (N ⊔ zpowers x) := ⟨_, rfl⟩
    have hPK : IsSylowTwo P (N ⊔ zpowers x) :=
      { le := hP ▸ inf_le_right
        isPGroup := hT.isPGroup.to_le (hP ▸ inf_le_left)
        odd_relIndex := by
          have h1 : N ⊔ zpowers x = N ⊔ P := le_antisymm
            (sup_le le_sup_left (by rw [zpowers_le, hP]; exact mem_sup_right ⟨hxT, hxK⟩))
            (sup_le le_sup_left (hP ▸ inf_le_right))
          have h2 : P.relIndex N = T.relIndex N := by
            rw [← inf_relIndex_right, hP, inf_assoc,
              inf_eq_right.mpr (le_sup_left : N ≤ N ⊔ zpowers x), inf_relIndex_right]
          have h3 := hT.odd_relIndex
          rw [relIndex_top_right] at h3
          rw [h1, relIndex_sup_right_of_le_normalizer (hTn P), h2,
            ← relIndex_sup_right_of_le_normalizer (hTn T)]
          exact h3.of_dvd_nat (relIndex_dvd_index_of_le le_sup_right) }
    obtain ⟨M, _, hM2, _, hM4⟩ := hx.exists_of_ne_top ih hK hxK hPK fun s hs =>
      hTx s (hP.le.trans inf_le_left hs)
    exact hn (centralModOdd_of_subgroup htt hx.odd_mul_conj
      (fun h => mem_sup_left (hNn.conj_mem _ htN h)) hM2 hM4)
  · -- `N` has index two and `a` is constant outside `N`
    have hdich : ∀ h, h ∈ N ∨ h * x⁻¹ ∈ N := by
      intro h
      obtain ⟨n, hn, z, hz, rfl⟩ := mem_sup_of_normal_left.mp (hK ▸ mem_top h)
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
      have h2 : ∀ i : ℤ, x ^ (2 * i) ∈ N := fun i => by
        rw [zpow_mul]; exact N.zpow_mem (by exact_mod_cast htN) i
      rcases Int.even_or_odd' k with ⟨i, rfl | rfl⟩
      · exact Or.inl (N.mul_mem hn (h2 i))
      · rw [zpow_add_one, ← mul_assoc, mul_inv_cancel_right]
        exact Or.inr (N.mul_mem hn (h2 i))
    have hac : ∀ h, h ∉ N → a h = a x := by
      intro h hh
      have := ((hdich h).resolve_left hh) x
      rwa [inv_mul_cancel_right] at this
    have hxN : x ∉ N := fun h => hsum0 (Finset.sum_eq_zero fun g _ => ha0 g (by
      rw [show N = ⊤ by rw [← hK, eq_comm, sup_eq_left, zpowers_le]; exact h]
      exact mem_top g))
    have hidx : N.index = 2 := by
      refine index_eq_two_iff.mpr ⟨x⁻¹, fun b => ?_⟩
      rcases hdich b with h | h
      · exact Or.inr ⟨h, fun h' => hxN (by simpa using N.mul_mem (N.inv_mem h') h)⟩
      · refine Or.inl ⟨h, fun h' => hxN ?_⟩
        simpa using N.mul_mem (N.inv_mem h) h'
    have hNc : (Finset.univ.filter fun h => h ∈ N).card = Nat.card N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard : Fintype.card H = 2 * Nat.card N := by
      rw [← Nat.card_eq_fintype_card, ← card_mul_index N, hidx, mul_comm]
    have hNc' : (Finset.univ.filter fun h => h ∉ N).card = Nat.card N := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H)) (· ∈ N)
      rw [hNc, Finset.card_univ, hcard] at this
      omega
    have hval : a x = 4 * ε := by
      have hsum : ∑ g, a g = Nat.card N * a x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N),
          Finset.sum_eq_zero fun g hg => ha0 g (Finset.mem_filter.mp hg).2, zero_add,
          Finset.sum_congr rfl fun g hg => hac g (Finset.mem_filter.mp hg).2, Finset.sum_const,
          nsmul_eq_mul, hNc']
      refine mul_left_cancel₀ (a := ((Nat.card N : ℕ) : ℤ_[2]))
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') ?_
      rw [← hsum, ha3, hcard]; push_cast; ring
    -- `R` contains `x`, of order `4`, and `w ∉ ⟨x⟩`, so its order is divisible by `8`
    have h8 : 2 ^ 3 ∣ Nat.card R := by
      have hxo : orderOf x = 4 := by
        simpa using orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using hx2)
          (by simpa using hx.pow_four)
      have hwz : w ∉ zpowers x := by
        intro h
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr h
        have hk : x ^ k = w := hk
        have h1 : 4 ∣ k * 2 := by
          rw [← hxo]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hk, hw2])
        obtain ⟨i, hi | hi⟩ : ∃ i, k = 4 * i ∨ k = 4 * i + 2 := ⟨k / 4, by omega⟩
        · exact hw1 (by rw [← hk, hi, pow_mul, hx.pow_four, one_pow])
        · exact hwx (by rw [← hk, hi, pow_add, pow_mul, hx.pow_four, one_pow, one_mul])
      have hlt : 4 < Nat.card R := by
        rw [← hxo, ← Nat.card_zpowers]
        exact card_lt_of_lt (lt_of_le_of_ne (zpowers_le.mpr hxR) fun h => hwz (h ▸ hwR))
      obtain ⟨k, hk⟩ := hR.isPGroup.exists_card_eq
      rw [hk] at hlt ⊢
      exact pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right (by norm_num)).mp
        (show 2 ^ 2 < 2 ^ k from hlt))
    -- hence `ε` is not a unit
    obtain ⟨d, hd⟩ := (Nat.cast_dvd_cast (α := ℤ_[2]) h8).trans (ha5 x)
    have hd' : ε = 2 * d := by
      refine mul_left_cancel₀ (show (4 : ℤ_[2]) ≠ 0 by norm_num) ?_
      rw [← hval, hd]; push_cast; ring
    have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by simpa using PadicInt.norm_p (p := 2)
    rw [hd', norm_mul, h2] at hε
    linarith [PadicInt.norm_le_one d]

/-- **Isolated involutions that are squares.** Let $H$ be a finite group and let $x \in H$ be an
element with $x^4 = 1$ that commutes with every element of some Sylow $2$-subgroup of $H$, and
suppose that $x^2 \cdot h x^2 h^{-1}$ has odd order for every $h \in H$. Then $H$ has a normal
subgroup of odd order that contains $x^2 \cdot h x^2 h^{-1}$ for every $h \in H$. -/
theorem IsIsolated.centralModOdd (hx : IsIsolated x) : CentralModOdd (x ^ 2) := by
  have key : ∀ n : ℕ, CentralBelow.{v} n := by
    intro n
    induction n with
    | zero => exact fun K _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ihn =>
      intro K _ _ h x hx
      exact hx.centralModOdd_of_centralBelow fun K' _ _ h' => ihn K' (by omega)
  exact hx.centralModOdd_of_centralBelow (key _)

end Main

end MathlibExt.GroupTheory.TwoAutomorphismSquare
