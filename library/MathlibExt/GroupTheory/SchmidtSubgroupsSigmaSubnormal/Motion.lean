/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal.CoprimeAction
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow

/-!
# Minimality among `z`-invariant subgroups on which `z` acts nontrivially

Under the hypotheses of `exists_faithful_minimal_action`, choose `z ∈ Z(T)` of order `q`
and a `p`-subgroup `M` of `D` minimal among the `z`-invariant subgroups on which `z` acts
nontrivially. The σ-subnormal chain of the resulting Schmidt subgroup forces all differences
under `z` into `M`. The same holds for any element of `T` of order `q` with the same
restriction to `M`.
-/

open Subgroup
open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

namespace MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal

variable {G T I : Type} [Group G] [Group T] {σ : I → Set ℕ} {i : I} {q : ℕ}

/-- If an automorphism is killed by an integer coprime to the group order, then the
conjugation difference of a moved element is itself moved. -/
public theorem moves_difference {z : MulAut G} (hz : z ^ q = 1)
    (hc : q.Coprime (Nat.card G)) {a : G} (ha : z a ≠ a) :
    z (a⁻¹ * z a) ≠ a⁻¹ * z a := by
  intro he
  let b := a⁻¹ * z a
  have step (n : ℕ) : (z ^ n) a = a * b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, show z b = b from he,
        pow_succ', ← mul_assoc, show a * b = z a from mul_inv_cancel_left _ _]
  have hp : b ^ q = 1 := by simpa [hz] using (step q).symm
  exact ha (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_natCard b)))).symm

private structure MinimalMotion (z : MulAut G) (M : Subgroup G) : Prop where
  stable : ∀ a ∈ M, z a ∈ M
  moved : ∃ a ∈ M, z a ≠ a
  minimal : ∀ N < M, (∀ a ∈ N, z a ∈ N) → ∀ a ∈ N, z a = a

variable [Fact q.Prime] [Finite G]

open scoped Pointwise in
private theorem exists_minimal_motion {z : MulAut G} (hz : z ^ q = 1) (hne : z ≠ 1)
    (hc : ¬q ∣ Nat.card G) :
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ ∃ M : Subgroup G, IsPGroup p M ∧ MinimalMotion z M := by
  let K := z.toMonoidHom.eqLocus (MonoidHom.id G)
  have hk : K.index ≠ 1 := fun h => hne (MulEquiv.ext fun a =>
    (index_eq_one.mp h).ge (mem_top a))
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hk
  have : Fact p.Prime := ⟨hp⟩
  have hpq : p ≠ q := fun h => hc (h ▸ hd.trans K.index_dvd_card)
  have hZ : IsPGroup q (zpowers z) := IsPGroup.of_card_dvd_pow (n := 1)
    (by rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hz)
  have hn : ¬ q ∣ Nat.card (Sylow p G) := by
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact fun h => hc ((h.trans P.card_dvd_index).trans P.index_dvd_card)
  obtain ⟨P, hP⟩ := hZ.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p G) hn
  have hzp : z • P = P := MulAction.mem_fixedPoints.mp hP ⟨z, mem_zpowers _⟩
  have hstable (a) (ha : a ∈ P) : z a ∈ P := by
    have h := smul_mem_pointwise_smul a z (P : Subgroup G) ha
    rwa [← Sylow.pointwise_smul_def, hzp, MulAut.smul_def] at h
  have hmove : ∃ a ∈ P, z a ≠ a := by
    by_contra! hfix
    exact P.not_dvd_index (hd.trans (index_dvd_of_le (show (P : Subgroup G) ≤ K from
      fun a ha => hfix a ha)))
  obtain ⟨M, hm⟩ := exists_minimal_of_wellFoundedLT (fun M : Subgroup G => M ≤ P ∧
    (∀ a ∈ M, z a ∈ M) ∧ ∃ a ∈ M, z a ≠ a) ⟨_, le_rfl, hstable, hmove⟩
  obtain ⟨hle, hs, hx⟩ := hm.prop
  refine ⟨p, hp, hpq, M, P.isPGroup.to_le hle, hs, hx, ?_⟩
  intro N hN hs' a ha
  by_contra h
  exact hm.not_prop_of_lt hN ⟨hN.le.trans hle, hs', a, ha, h⟩

private theorem all_differences_mem (hσ : IsPrimePartition σ)
    (hG : ∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S)
    {D : Subgroup G} (hd : IsPiSubgroup (σ i)ᶜ D) (hq : q ∈ σ i)
    {p : ℕ} [Fact p.Prime] (hpq : p ≠ q) {M : Subgroup D} (hp : IsPGroup p M)
    {z f : MulAut D} (hm : MinimalMotion z M) (he : ∀ a ∈ M, f a = z a)
    (hf : f ^ q = 1) {y : G} (hy : ∃ k : ℕ, y ^ q ^ k = 1)
    (hl : ∀ a : D, (f a : G) = y * a * y⁻¹) (a : D) : a⁻¹ * f a ∈ M := by
  let B := M.map D.subtype
  have hconj (b : D) (hb : b ∈ M) : (z b : G) = y * b * y⁻¹ := (he b hb).symm ▸ hl b
  have hnorm : ∀ b ∈ B, y * b * y⁻¹ ∈ B := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, hm.stable b hb, hconj b hb⟩
  have hcomm (b : D) : Commute (y ^ q) (b : G) := by
    have iter (k : ℕ) : ((f ^ k) b : G) = y ^ k * b * (y ^ k)⁻¹ := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', MulAut.mul_apply, hl, ih, pow_succ']; group
    exact mul_inv_eq_iff_eq_mul.mp (by simpa [hf] using (iter q).symm)
  have hs : IsSchmidtSubgroup (B ⊔ zpowers y) := by
    refine isSchmidtSubgroup_of_minimal_action hpq (hp.map D.subtype) hy hnorm ?_ ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact hcomm b
    · obtain ⟨b, hb, hne⟩ := hm.moved
      refine ⟨b, ⟨b, hb, rfl⟩, fun h => hne (Subtype.ext ?_)⟩
      exact (hconj b hb).trans (mul_inv_eq_iff_eq_mul.mpr h.eq)
    · intro C hc hcy b hb
      have hcd := hc.le.trans (map_subtype_le M)
      have hlt : C.subgroupOf D < M := by
        rw [← map_subtype_lt_map_subtype, map_subgroupOf_eq_of_le hcd]
        exact hc
      have hstable (c : D) (hc : c ∈ C.subgroupOf D) : z c ∈ C.subgroupOf D := by
        change (z c : G) ∈ C
        rw [hconj c (hlt.le hc)]
        exact hcy c hc
      let c : D := ⟨b, hcd hb⟩
      have hc' : c ∈ C.subgroupOf D := hb
      apply mul_inv_eq_iff_eq_mul.mp
      exact (hconj c (hlt.le hc')).symm.trans (congrArg D.subtype
        (hm.minimal _ hlt hstable c hc'))
  obtain ⟨k, hk⟩ := hy
  have hpow := piNumber_prime_pow hq k
  have hn : zpowers y ≤ normalizer (B : Set G) := zpowers_le.mpr (mem_normalizer_fintype hnorm)
  have hc := (coprime_of_disjoint_support disjoint_compl_left hd hpow).coprime_dvd_right
    (orderOf_dvd_of_pow_eq_one hk)
  have hi := inf_sup_zpowers_of_coprime (map_subtype_le M) hn hc
  have ha : (a : G)⁻¹ * (y * a * y⁻¹) ∈ D := by rw [← hl]; exact D.mul_mem (D.inv_mem a.2) (f a).2
  have hs' := difference_mem_of_sigmaSubnormal hσ (hG _ hs) hpow hd
    (mem_sup_right (mem_zpowers y)) hk ha
  apply (mem_map_iff_mem D.subtype_injective).mp
  change (a : G)⁻¹ * (f a : G) ∈ B
  rw [hl]
  exact hi.le ⟨ha, hs'⟩

omit [Finite G] [Fact q.Prime] in
private theorem MinimalMotion.le_of_differences {M N : Subgroup G} {z : MulAut G}
    (hm : MinimalMotion z M) (hz : z ^ q = 1) (hc : q.Coprime (Nat.card G))
    (hn : ∀ m ∈ M, m⁻¹ * z m ∈ N) : M ≤ N := by
  by_contra h
  have hlt : M ⊓ N < M := lt_of_le_of_ne inf_le_left fun he => h (inf_eq_left.mp he)
  have hstable (m) (h : m ∈ M ⊓ N) : z m ∈ M ⊓ N :=
    ⟨hm.stable m h.1, (N.mul_mem_cancel_left (N.inv_mem h.2)).mp (hn m h.1)⟩
  obtain ⟨a, ha, hmove⟩ := hm.moved
  exact moves_difference hz hc hmove (hm.minimal _ hlt hstable _
    ⟨M.mul_mem (M.inv_mem ha) (hm.stable a ha), hn a ha⟩)

omit [Finite G] in
private theorem exists_prime_element [Finite T] (ht : IsPGroup q T)
    (K : Subgroup T) (hk : K ≠ ⊥) : ∃ x ∈ K, x ^ q = 1 ∧ x ≠ 1 := by
  have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hk
  have hK := ht.of_injective K.subtype K.subtype_injective
  obtain ⟨k, hk, he⟩ := hK.nontrivial_iff_card.mp inferInstance
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) q (he ▸ dvd_pow_self _ hk.ne')
  refine ⟨x, x.2, ?_, ?_⟩
  · rw [← hx, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
  · intro h
    rw [← Subgroup.orderOf_coe, h, orderOf_one] at hx
    exact (Fact.out : q.Prime).ne_one hx.symm

omit [Finite G] [Fact q.Prime] in
private theorem exists_restriction (ρ : T →* MulAut G) (M : Subgroup G)
    (hs : ∀ t, ∀ a ∈ M, ρ t a ∈ M) :
    ∃ τ : T →* MulAut M, ∀ t (a : M), (τ t a : G) = ρ t a := by
  let e (t : T) : MulAut M :=
    { toFun := fun a => ⟨ρ t a, hs t a a.2⟩
      invFun := fun a => ⟨ρ t⁻¹ a, hs t⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (map_mul (ρ t) (a : G) (b : G)) }
  exact ⟨{ toFun := e
           map_one' := MulEquiv.ext fun a => Subtype.ext (by
             change ρ 1 (a : G) = _; rw [map_one]; rfl)
           map_mul' := fun t u => MulEquiv.ext fun a => Subtype.ext (by
             change ρ (t * u) (a : G) = _; rw [map_mul]; rfl) }, fun _ _ => rfl⟩

/-- Let `σ` partition the primes and let `q` be prime. Suppose a nontrivial finite `q`-group
`T` acts faithfully on a subgroup `D` of a finite group `G`, every Schmidt subgroup of
`G` is `σ`-subnormal, `D` has order supported outside the block containing `q`, and each
`t ∈ T` acts on `D` by conjugation by some `q`-element of `G`.
Then there are a central element `z` of order `q` in `T`, a prime `p ≠ q` and a `p`-subgroup
of `D` admitting a faithful action of `T` in which `z` fixes each proper `z`-invariant
subgroup pointwise. -/
public theorem exists_faithful_minimal_action [Finite T] [Nontrivial T] (hσ : IsPrimePartition σ)
    (hG : ∀ S : Subgroup G, IsSchmidtSubgroup S → IsSigmaSubnormal σ S)
    (ht : IsPGroup q T) {D : Subgroup G} (hd : IsPiSubgroup (σ i)ᶜ D) (hq : q ∈ σ i)
    (ρ : T →* MulAut D) (hinj : Function.Injective ρ)
    (hlift : ∀ t, ∃ y : G, (∃ k : ℕ, y ^ q ^ k = 1) ∧ ∀ d : D, (ρ t d : G) = y * d * y⁻¹) :
    ∃ z ∈ center T, z ^ q = 1 ∧ z ≠ 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ ∃ M : Subgroup D, IsPGroup p M ∧
      ∃ τ : T →* MulAut M, Function.Injective τ ∧
        ∀ N : Subgroup M, N < ⊤ → (∀ a ∈ N, τ z a ∈ N) → ∀ a ∈ N, τ z a = a := by
  obtain ⟨z, hzc, hz, hne⟩ := exists_prime_element ht (center T)
    ((center T).nontrivial_iff_ne_bot.mp ht.center_nontrivial)
  refine ⟨z, hzc, hz, hne, ?_⟩
  have hqd : ¬q ∣ Nat.card D := fun h => hd q Fact.out h hq
  have hc := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr hqd
  have hpow (t : T) (h : t ^ q = 1) : ρ t ^ q = 1 := by rw [← map_pow, h, map_one]
  have hz' : ρ z ≠ 1 := fun h => hne (hinj (h.trans (map_one ρ).symm))
  obtain ⟨p, hp, hpq, M, hm, hmin⟩ := exists_minimal_motion (hpow z hz) hz' hqd
  have : Fact p.Prime := ⟨hp⟩
  have diff (t : T) (ht : t ^ q = 1) (he : ∀ a ∈ M, ρ t a = ρ z a) (d : D) :
      d⁻¹ * ρ t d ∈ M := by
    obtain ⟨y, hy, hl⟩ := hlift t
    exact all_differences_mem hσ hG hd hq hpq hm hmin he (hpow t ht) hy hl d
  have dz := diff z hz fun _ _ => rfl
  have hzcomm (t : T) : Commute (ρ t) (ρ z) :=
    (show Commute t z from mem_center_iff.mp hzc t).map ρ
  have hs : ∀ t, ∀ a ∈ M, ρ t a ∈ M := by
    intro t
    change M ≤ M.comap (ρ t).toMonoidHom
    apply hmin.le_of_differences (hpow z hz) hc
    intro a _
    change ρ t (a⁻¹ * ρ z a) ∈ M
    have he : ρ t (ρ z a) = ρ z (ρ t a) := DFunLike.congr_fun (hzcomm t).eq a
    rw [map_mul, map_inv, he]
    exact dz _
  obtain ⟨τ, hτ⟩ := exists_restriction ρ M hs
  refine ⟨p, hp, hpq, M, hm, τ, (MonoidHom.ker_eq_bot_iff _).mp ?_, ?_⟩
  · by_contra hker
    obtain ⟨x, hx, hxq, hx1⟩ := exists_prime_element ht τ.ker hker
    have hfix (a : D) (ha : a ∈ M) : ρ x a = a := by
      have h := hτ x ⟨a, ha⟩
      rw [MonoidHom.mem_ker.mp hx] at h
      exact h.symm
    have hxz : (x * z) ^ q = 1 := by
      rw [(show Commute x z from mem_center_iff.mp hzc x).mul_pow, hxq, hz, mul_one]
    have he (a : D) (ha : a ∈ M) : ρ (x * z) a = ρ z a := by
      rw [map_mul, MulAut.mul_apply, hfix _ (hmin.stable a ha)]
    apply hx1
    apply hinj
    rw [map_one]
    apply MulEquiv.ext
    intro d
    by_contra hne'
    apply moves_difference (hpow x hxq) hc (a := d) hne'
    apply hfix
    have h := diff _ hxz he d
    rw [map_mul, MulAut.mul_apply] at h
    have hd' := M.mul_mem h (M.inv_mem (hs x _ (dz d)))
    rw [map_mul, map_inv] at hd'
    convert hd' using 1
    group
  · intro N hn hstable a ha
    have hlt := map_subtype_lt_map_subtype.mpr hn
    rw [Subgroup.map_top, range_subtype] at hlt
    have hs' : ∀ b ∈ N.map M.subtype, ρ z b ∈ N.map M.subtype := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨_, hstable b hb, hτ z b⟩
    exact Subtype.ext ((hτ z a).trans (hmin.minimal _ hlt hs' _ ⟨a, ha, rfl⟩))

end MathlibExt.GroupTheory.SchmidtSubgroupsSigmaSubnormal
