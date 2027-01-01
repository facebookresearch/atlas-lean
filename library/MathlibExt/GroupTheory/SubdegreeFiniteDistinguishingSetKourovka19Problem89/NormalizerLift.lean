/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Finite.Perm
import MathlibExt.GroupTheory.FrattiniArgument
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.PrimeAction

/-!
# Prime order lifts through a Sylow normalizer

We bound the order of the kernel of a surjection from a finite group onto a symmetric
group. Here we require the centralizer of the kernel to be trivial. A prime order
permutation lifts with the same order when the prime does not divide the kernel
order. A fixed point argument on the kernel gives conjugacy of such lifts.
-/

namespace DistinguishingSet

open Subgroup

variable {E F : Type*} [Group E] [Finite E] [Group F] {r : ℕ} [Fact r.Prime]

omit [Finite E] in
private theorem lift_prime (π : E →* F) (hs : Function.Surjective π)
    (hr : ¬r ∣ Nat.card π.ker) {τ : F} (ht : orderOf τ = r) :
    ∃ c : E, π c = τ ∧ c ^ r = 1 := by
  obtain ⟨x, hx⟩ := hs τ
  have hk : x ^ r ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, hx, ← ht, pow_orderOf_eq_one]
  have hz : (x ^ r) ^ Nat.card π.ker = 1 :=
    congrArg π.ker.subtype (pow_card_eq_one' (x := (⟨x ^ r, hk⟩ : π.ker)))
  have hcop : (Nat.card π.ker).Coprime (orderOf τ) := by
    rw [ht, Nat.coprime_comm]
    exact (Fact.out : r.Prime).coprime_iff_not_dvd.mpr hr
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨(x ^ Nat.card π.ker) ^ m, by rw [map_pow, map_pow, hx, hm], ?_⟩
  rw [pow_right_comm, pow_right_comm x, hz, one_pow]

-- A fixed point of t ↦ y t x⁻¹ conjugates x to y.
private theorem conjugate_lifts (π : E →* F) (hr : ¬r ∣ Nat.card π.ker) {x y : E}
    (he : π x = π y) (hx : x ^ r = 1) (hy : y ^ r = 1) :
    ∃ t : π.ker, t.val * x * t.val⁻¹ = y := by
  classical
  let : Fintype π.ker := Fintype.ofFinite _
  let f (t : π.ker) : π.ker :=
    ⟨y * t.val * x⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, he, MonoidHom.mem_ker.mp t.property,
        mul_one, mul_inv_cancel]⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg π.ker.subtype h)))
  let σ : Equiv.Perm π.ker :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have act (t : π.ker) (n : ℕ) : ((σ ^ n) t).val = y ^ n * t.val * (x ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change y * ((σ ^ n) t).val * x⁻¹ = _
      rw [ih, pow_succ' y, pow_succ' x, mul_inv_rev]
      simp only [mul_assoc]
  have hσ : σ ^ r ^ 1 = 1 := by
    rw [pow_one]
    exact Equiv.ext fun t => Subtype.ext (by rw [act, hx, hy]; simp)
  rw [Nat.card_eq_fintype_card] at hr
  obtain ⟨t, ht⟩ := Equiv.Perm.exists_fixed_point_of_prime hr hσ
  have heq : y * t.val * x⁻¹ = t.val := congrArg π.ker.subtype ht
  exact ⟨t, mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp heq).symm⟩

private theorem conjugate_powers (π : E →* F) (hs : Function.Surjective π)
    (hr : ¬r ∣ Nat.card π.ker) {x : E} (hx : x ^ r = 1) (j : ℕ)
    (hj : IsConj (π x) (π x ^ j)) : IsConj x (x ^ j) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hj
  obtain ⟨z, rfl⟩ := hs g
  have he : π (z * x * z⁻¹) = π (x ^ j) := by rw [map_mul, map_mul, map_inv, map_pow, hg]
  obtain ⟨t, ht⟩ := conjugate_lifts π hr he (by rw [conj_pow, hx, mul_one, mul_inv_cancel])
    (by rw [pow_right_comm, hx, one_pow])
  exact (isConj_iff.mpr ⟨z, rfl⟩).trans (isConj_iff.mpr ⟨t.val, ht⟩)

private theorem normalizer_bound (π : E →* F) (hs : Function.Surjective π)
    (hcent : ∀ c : E, (∀ x ∈ π.ker, x * c = c * x) → c = 1)
    (hr : ¬r ∣ Nat.card π.ker) {τ : F} (ht : orderOf τ = r)
    (hc : ∀ j : ℕ, 0 < j → j < r → IsConj τ (τ ^ j)) :
    2 ^ (r - 1) ≤ Nat.card π.ker := by
  obtain ⟨c, he, hcr⟩ := lift_prime π hs hr ht
  let C := (centralizer {c}).subgroupOf π.ker
  have hC : C ≠ ⊤ := by
    intro h
    have heq : c = 1 := hcent c fun x hx => by
      have hm : (⟨x, hx⟩ : π.ker) ∈ C := h.symm ▸ mem_top _
      exact (mem_centralizer_singleton_iff.mp (show x ∈ centralizer {c} from hm)).eq
    exact (orderOf_eq_prime_iff.mp ht).2 (by rw [← he, heq, map_one])
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp hC)
  have : Fact p.Prime := ⟨hp⟩
  have hpr : p ≠ r := fun e => hr (e ▸ hd.trans C.index_dvd_card)
  let P : Sylow p π.ker := Classical.arbitrary _
  let Q := P.map π.ker.subtype
  let N := normalizer (Q : Set E)
  let f := π.domRestrict N
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨g, rfl⟩ := hs t
    obtain ⟨x, hx, z, hz, rfl⟩ := P.frattini_argument g
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [map_mul, MonoidHom.mem_ker.mp hx, one_mul]
    rfl
  have hn : ¬r ∣ Nat.card f.ker := by
    have hle : f.ker.map N.subtype ≤ π.ker := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hdiv := card_dvd_of_le hle
    rw [card_map_of_injective N.subtype_injective] at hdiv
    exact fun h => hr (h.trans hdiv)
  obtain ⟨d, hdτ, hdr⟩ := lift_prime f hf hn ht
  have hmove : Q.normalizerMonoidHom d ≠ 1 := by
    intro heq
    have hval : d.val ^ r = 1 := congrArg N.subtype hdr
    obtain ⟨u, hu⟩ := conjugate_lifts π hr (show π d.val = π c from hdτ.trans he.symm) hval hcr
    have hsub : P.toSubgroup.map (MulAut.conj u).toMonoidHom ≤ C := by
      rintro _ ⟨x, hx, rfl⟩
      have hxQ : x.val ∈ Q := mem_map_of_mem π.ker.subtype hx
      have hd' : d.val ∈ centralizer (Q : Set E) := by
        change d ∈ Q.normalizerMonoidHom.ker at heq
        rw [normalizerMonoidHom_ker] at heq
        exact heq
      change u.val * x.val * u.val⁻¹ ∈ centralizer {c}
      rw [mem_centralizer_singleton_iff, ← hu]
      exact (show Commute x.val d.val from mem_centralizer_iff.mp hd' _ hxQ).map (MulAut.conj u.val)
    have hdvd := index_dvd_of_le hsub
    rw [index_map_of_bijective (MulAut.conj u).bijective] at hdvd
    exact P.not_dvd_index (hd.trans hdvd)
  have ho : orderOf (Q.normalizerMonoidHom d) = r :=
    orderOf_eq_prime (by rw [← map_pow, hdr, map_one]) hmove
  have bound := prime_action_bound (P.isPGroup.map π.ker.subtype) hpr _ ho fun j hj hjr => by
    rw [← map_pow]
    apply Q.normalizerMonoidHom.map_isConj
    exact conjugate_powers f hf hn hdr j (by rw [hdτ]; exact hc j hj hjr)
  have hle : Nat.card Q ≤ Nat.card π.ker := by
    unfold Q
    rw [card_map_of_injective π.ker.subtype_injective]
    exact P.toSubgroup.card_le_card_group
  exact (Nat.pow_le_pow_left hp.two_le _).trans (bound.trans hle)

/-- Suppose a finite group surjects onto the symmetric group of a finite set, and
the kernel has trivial centralizer in the group. Each prime `r` at most the size of
the set divides the kernel order or the kernel has order at least `2 ^ (r - 1)`. -/
public theorem symmetric_kernel_bound {α : Type*} [Finite α]
    (π : E →* Equiv.Perm α) (hs : Function.Surjective π)
    (hcent : ∀ c : E, (∀ x ∈ π.ker, x * c = c * x) → c = 1)
    (hr : r ≤ Nat.card α) :
    r ∣ Nat.card π.ker ∨ 2 ^ (r - 1) ≤ Nat.card π.ker := by
  classical
  let : Fintype α := Fintype.ofFinite _
  have hp : r.Prime := Fact.out
  have hd : r ∣ Nat.card (Equiv.Perm α) := by
    rw [Nat.card_perm]
    exact Nat.dvd_factorial hp.pos hr
  obtain ⟨τ, ht⟩ := exists_prime_orderOf_dvd_card' r hd
  refine or_iff_not_imp_left.mpr fun hn => normalizer_bound π hs hcent hn ht ?_
  intro j hj hjr
  have hcop : j.Coprime (orderOf τ) := by
    rw [ht, Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hjr)
  have pow := (orderOf_eq_prime_iff.mp ht).1
  have pow' : (τ ^ j) ^ r = 1 := by rw [pow_right_comm, pow, one_pow]
  have card (σ : Equiv.Perm α) (hσ : σ ^ r = 1) :
      σ.support.card = σ.cycleType.card * r := by
    rw [← σ.sum_cycleType, Equiv.Perm.cycleType_of_pow_prime_eq_one hσ]
    simp
  have he := (card (τ ^ j) pow').symm.trans
    ((congrArg Finset.card (Equiv.Perm.support_pow_coprime hcop)).trans (card τ pow))
  rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_of_pow_prime_eq_one pow,
    Equiv.Perm.cycleType_of_pow_prime_eq_one pow', Nat.eq_of_mul_eq_mul_right hp.pos he]

end DistinguishingSet
