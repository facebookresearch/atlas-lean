/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.GroupTheory.PrimeOrderSubgroups.Fusion

/-!
# An `F*`-group with the minimal condition for subgroups and no radicable part

`fStarMinimalHasRadicablePart_refuted` answers Kourovka Problem 7.42(b) in the negative. The
counterexample is the noncommutative group of
`PrimeOrderSubgroups.exists_tarskiMonster_isConj_pow`, whose proper subgroups are all finite.

* It has the minimal condition for all subgroups, not only for the abelian ones, since its proper
  subgroups are finite.
* It is an `F*`-group. In a subgroup `H` of it, a nontrivial finite subgroup `K` is its own
  normalizer, by the torsion condition `PrimeOrderSubgroups.Good`, so the quotient `N(K)/K` is
  trivial. For trivial `K`, the condition holds since two elements of `H` of the same prime order
  are conjugate in `H` up to powers. This is a property of the whole group, and a proper subgroup
  is cyclic.
* It has no abelian subgroup of finite index, radicable or not: such a subgroup would be infinite,
  hence the whole group, which is not commutative.

Nothing here makes this group a `p`-group, so part (a) of the problem, on primary groups, is not
answered.

The resolution is due to A. Yu. Ol'shanskiĭ, *An infinite group with subgroups of prime orders*,
Math. USSR-Izv. 16 (1981), 279–289. This formalization makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42Wanted

/-- The quotient `N_U(K)/K` of the normalizer of a subgroup `K` by `K`. -/
abbrev NormalizerQuotient {U : Type*} [Group U] (K : Subgroup U) : Type _ :=
  Subgroup.normalizer (K : Set U) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set U))

/-- `U` is an `F_q`-group: for every finite subgroup `K` and any two elements `a`, `b` of order
`q` in `N_U(K)/K` there is `c` in `N_U(K)/K` with `⟨a, c⁻¹ b c⟩` finite. -/
def IsFq (q : ℕ) (U : Type*) [Group U] : Prop :=
  ∀ K : Subgroup U, (K : Set U).Finite → ∀ a b : NormalizerQuotient K, orderOf a = q →
    orderOf b = q → ∃ c : NormalizerQuotient K,
      (Subgroup.closure {a, c⁻¹ * b * c} : Set (NormalizerQuotient K)).Finite

/-- `U` is an `F*`-group (V. P. Shunkov): every subgroup `H` of `U` is an `F_q`-group for every
prime `q ∈ π(H)`, that is, for every prime `q` that is the order of an element of `H`. -/
def IsFStar (U : Type*) [Group U] : Prop :=
  ∀ H : Subgroup U, ∀ q : ℕ, q.Prime → (∃ h : H, orderOf h = q) → IsFq q H

/-- `U` possesses a radicable part: some abelian subgroup `A` of finite index is radicable, that
is, every element of `A` has an `n`-th root in `A` for every `n ≥ 1`. -/
def HasRadicablePart (U : Type*) [Group U] : Prop :=
  ∃ A : Subgroup U, A.FiniteIndex ∧ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
    ∀ x ∈ A, ∀ n : ℕ, 0 < n → ∃ y ∈ A, y ^ n = x

/-- Kourovka 7.42(b): every `F*`-group with the minimal condition for subgroups possesses a
radicable part. -/
def fStarMinimalHasRadicablePart : Prop :=
  ∀ (U : Type) [Group U], IsFStar U → WellFoundedLT (Subgroup U) → HasRadicablePart U

open PrimeOrderSubgroups

/-- A nontrivial finite subgroup of a group with the torsion condition `Good` contains its
normalizer. -/
private theorem normalizer_le_of_good {U : Type*} [Group U] (hU : Good U) {K : Subgroup U}
    [Finite K] (hK : K ≠ ⊥) : Subgroup.normalizer (K : Set U) ≤ K := by
  obtain ⟨t, ht⟩ := Good.of_finite _ K rfl (hU.subgroup K)
  have ht1 : (t : U) ≠ 1 := by
    intro e
    refine hK ((Subgroup.eq_bot_iff_forall K).2 fun x hx => ?_)
    obtain ⟨i, hi⟩ := ht ⟨x, hx⟩
    simpa [e] using (congrArg Subtype.val hi).symm
  intro g hg
  obtain ⟨i, hi⟩ := ht ⟨g * t * g⁻¹, (Subgroup.mem_normalizer_iff.1 hg t).1 t.2⟩
  exact Subgroup.zpowers_le.2 t.2 (hU.maln' ht1
    (K.subtype.isOfFinOrder (isOfFinOrder_of_finite t)) ⟨i, congrArg Subtype.val hi⟩)

/-- For a prime `q`, a group with the torsion condition `Good` is an `F_q`-group if, for any two
elements `s` and `t` of order `q`, `s` is conjugate to a power of `t`. -/
private theorem isFq_of_good {U : Type*} [Group U] (hU : Good U) {q : ℕ} (hq : q.Prime)
    (h : ∀ s t : U, orderOf s = q → orderOf t = q → ∃ n : ℕ, IsConj s (t ^ n)) : IsFq q U := by
  intro K hK a b ha hb
  have := hK.to_subtype
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  by_cases hK1 : K = ⊥
  · subst hK1
    have hinj : Function.Injective (QuotientGroup.mk' ((⊥ : Subgroup U).subgroupOf
        (Subgroup.normalizer ((⊥ : Subgroup U) : Set U)))) := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', Subgroup.bot_subgroupOf]
    obtain ⟨n, hn⟩ := h b a (by rw [Subgroup.orderOf_coe, ← orderOf_injective _ hinj]; exact hb)
      (by rw [Subgroup.orderOf_coe, ← orderOf_injective _ hinj]; exact ha)
    obtain ⟨c, hc⟩ := isConj_iff.1 hn
    have hc' : c⁻¹ ∈ Subgroup.normalizer ((⊥ : Subgroup U) : Set U) := by
      rw [Subgroup.normalizer_eq_top]
      trivial
    have := (orderOf_pos_iff.1 (ha ▸ hq.pos)).finite_zpowers
    refine ⟨QuotientGroup.mk ⟨c⁻¹, hc'⟩, (Set.toFinite (Subgroup.zpowers
      (QuotientGroup.mk a : NormalizerQuotient (⊥ : Subgroup U)) : Set _)).subset
      ((Subgroup.closure_le _).2 ?_)⟩
    rintro _ (rfl | rfl)
    · exact Subgroup.mem_zpowers _
    · have e : a ^ n = ⟨c⁻¹, hc'⟩⁻¹ * b * ⟨c⁻¹, hc'⟩ := Subtype.ext (by simpa using hc.symm)
      exact ⟨n, (zpow_natCast _ n).trans (congrArg QuotientGroup.mk e)⟩
  · -- the quotient is trivial, so `a` cannot have prime order
    have h1 : (QuotientGroup.mk a : NormalizerQuotient K) = 1 :=
      (QuotientGroup.eq_one_iff a).2 (normalizer_le_of_good hU hK1 a.2)
    exact absurd (ha.symm.trans (h1 ▸ orderOf_one)) hq.ne_one

/--
Resolved false: the Kourovka Archive answers 7.42(b) No with the same group: it is an `F*`-group
with the minimal condition for subgroups and has no abelian subgroup of finite index at all, so no
radicable one. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory:
The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem
7.42 (A. N. Ostylovskiĭ); resolution: A. Yu. Ol'shanskiĭ, An infinite group with subgroups of prime
orders, Izv. Akad. Nauk SSSR Ser. Mat. 44 (1980), 309-321; Math. USSR-Izv. 16 (1981), 279-289, main
theorem; Kourovka Archive, Problem 7.42.
-/
theorem fStarMinimalHasRadicablePart_refuted : ¬ fStarMinimalHasRadicablePart := by
  obtain ⟨T, _, hG, ⟨a, b, hab⟩, hfin, hconj⟩ := exists_tarskiMonster_isConj_pow
  have : Infinite T := hG.infinite hab
  have hF : IsFStar T := by
    intro H q hq _
    refine isFq_of_good (hG.subgroup H) hq fun s t hs ht => ?_
    by_cases hH : H = ⊤
    · subst hH
      obtain ⟨n, hn⟩ := hconj s t (by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hs, ht])
      obtain ⟨c, hc⟩ := isConj_iff.1 hn
      exact ⟨n, isConj_iff.2 ⟨⟨c, trivial⟩, Subtype.ext hc⟩⟩
    · -- a proper subgroup is finite, hence cyclic by `Good`, so `s` is a power of `t`
      have := hfin H hH
      obtain ⟨g, hg⟩ := Good.of_finite _ H rfl (hG.subgroup H)
      obtain ⟨i, hi⟩ := hg s
      obtain ⟨j, hj⟩ := hg t
      have hst : Commute s t := hi ▸ hj ▸ (Commute.refl g).zpow_zpow i j
      have ht1 : t ≠ 1 := fun e => hq.ne_one (ht.symm.trans (e ▸ orderOf_one))
      have hmem := (hG.subgroup H).mem_zpowers_of_commute ht1 (isOfFinOrder_of_finite t) hst
      rw [← mem_powers_iff_mem_zpowers] at hmem
      obtain ⟨n, hn⟩ := hmem
      exact ⟨n, hn ▸ IsConj.refl _⟩
  have hmono : StrictMono fun H : Subgroup T => (H : Set T).encard := fun H K hlt => by
    have := hfin H hlt.ne_top
    exact (Set.toFinite (H : Set T)).encard_lt_encard (SetLike.coe_ssubset_coe.2 hlt)
  intro h
  obtain ⟨A, hA, hcomm, -⟩ := h T hF hmono.wellFoundedLT
  have := hfin A fun e => hab (hcomm a (e ▸ trivial) b (e ▸ trivial))
  have : Finite T := A.finite_iff_finite_and_finiteIndex.2 ⟨inferInstance, hA⟩
  exact not_finite T

end MathlibExt.GroupTheory.FStarGroupMinimalConditionKourovka7Problem42Wanted
