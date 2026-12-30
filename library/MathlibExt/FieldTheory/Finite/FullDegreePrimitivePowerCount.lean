/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting full-degree elements with a primitive power

Let `K` be a finite field with `q` elements, `L` an extension of `K` of degree `m`, and `k` the
order of an element of `Kˣ`. This file counts the elements `α` of `Lˣ` that generate `L` over `K`
and whose power `α ^ ((q ^ m - 1) / k)` has order `k`: `k` times their number is
`φ k * ∑ μ d * (q ^ (m / d) - 1)`, the sum running over the divisors `d` of `m` coprime to `k`.

## References

* [L. Reis, *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited* (§3.1,
  Theorem 4 and the paragraph before it, p. 6)][reis2018action] (not read; unverified); read in
  arXiv:1608.03915v2, titled there *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*,
  whose numbering is used. Theorem 4 counts the irreducible polynomials fixed by a homothety with
  the same divisor sum; the element count here is derived in this file.
-/

public section

namespace FiniteField

open Finset ArithmeticFunction IntermediateField

open scoped ArithmeticFunction.Moebius

section Cyclic

/-- In a group, the fiber of a homomorphism over the image of `x₀` has as many elements as the
kernel. -/
private theorem card_filter_eq_natCard_ker {G H : Type*} [Group G] [Fintype G] [Group H]
    (f : G →* H) (x₀ : G) [DecidablePred fun x => f x = f x₀] :
    #{x | f x = f x₀} = Nat.card f.ker := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (f.fiberEquivKer x₀)

/-- In a finite cyclic group of order `N`, with `h ∣ N`, every `y` with `y ^ (N / h) = 1` is an
`h`-th power. -/
private theorem mem_range_powMonoidHom {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {h : ℕ} (hh : h ∣ Nat.card G) {y : G} (hy : y ^ (Nat.card G / h) = 1) :
    y ∈ (powMonoidHom h : G →* G).range := by
  have hle : (powMonoidHom h : G →* G).range ≤ (powMonoidHom (Nat.card G / h) : G →* G).ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul,
      Nat.mul_div_cancel' hh, pow_card_eq_one']
  have hcard : Nat.card ((powMonoidHom (Nat.card G / h) : G →* G).ker) ≤
      Nat.card ((powMonoidHom h : G →* G).range) := by
    rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hh), Nat.gcd_eq_right hh]
  rw [Subgroup.eq_of_le_of_card_ge hle hcard, MonoidHom.mem_ker, powMonoidHom_apply]
  exact hy

/-- In a finite cyclic group of order `N`, with `h ∣ N` and `k ∣ N / h`, exactly `h * φ k`
elements `x` have `x ^ h` of order `k`. -/
private theorem card_filter_orderOf_pow_eq {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {h k : ℕ} (hh : h ∣ Nat.card G) (hk : k ∣ Nat.card G / h) :
    #{x : G | orderOf (x ^ h) = k} = h * Nat.totient k := by
  classical
  have hkN : k ∣ Fintype.card G :=
    Nat.card_eq_fintype_card (α := G) ▸ hk.trans (Nat.div_dvd_of_dvd hh)
  rw [card_eq_sum_card_fiberwise (s := ({x : G | orderOf (x ^ h) = k} : Finset G))
    (t := ({y : G | orderOf y = k} : Finset G)) (f := fun x => x ^ h)
    (fun x hx => by simpa using hx)]
  have hfib : ∀ y ∈ ({y : G | orderOf y = k} : Finset G),
      #{x ∈ ({x : G | orderOf (x ^ h) = k} : Finset G) | x ^ h = y} = h := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    have hy1 : y ^ (Nat.card G / h) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hy]
      exact hk
    obtain ⟨x₀, rfl⟩ := mem_range_powMonoidHom hh hy1
    have hset : ({x ∈ ({x : G | orderOf (x ^ h) = k} : Finset G) |
        x ^ h = (powMonoidHom h : G →* G) x₀}) =
        ({x : G | (powMonoidHom h : G →* G) x = (powMonoidHom h : G →* G) x₀} : Finset G) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, powMonoidHom_apply]
      constructor
      · exact fun hx => hx.2
      · intro hx
        refine ⟨?_, hx⟩
        rw [hx]
        simpa [powMonoidHom_apply] using hy
    rw [hset, card_filter_eq_natCard_ker, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hh]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, IsCyclic.card_orderOf_eq_totient hkN, mul_comm]

/-- In a finite cyclic group of order `N`, with `0 < k`, `k ∣ n` and `n ∣ N`, the number of `x`
with `x ^ n = 1` and `x ^ (N / k)` of order `k` is `(n / k) * φ k` when `N / n` is coprime to `k`,
and `0` otherwise. -/
private theorem card_filter_pow_eq_one_orderOf_pow_eq {G : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] [DecidableEq G] {n k : ℕ} (hk0 : 0 < k) (hkn : k ∣ n) (hnN : n ∣ Nat.card G) :
    #{x : G | x ^ n = 1 ∧ orderOf (x ^ (Nat.card G / k)) = k} =
      if (Nat.card G / n).Coprime k then n / k * Nat.totient k else 0 := by
  obtain ⟨h, rfl⟩ := hkn
  obtain ⟨D, hD⟩ := hnN
  have hNpos : 0 < Nat.card G := Nat.card_pos
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [hD, h0, mul_zero, zero_mul] at hNpos
      exact absurd hNpos (lt_irrefl 0)
    · exact h0
  have hN : Nat.card G / (k * h) = D := by
    rw [hD, Nat.mul_div_cancel_left _ (Nat.mul_pos hk0 hh0)]
  have hNk : Nat.card G / k = h * D := by
    rw [hD, mul_assoc, Nat.mul_div_cancel_left _ hk0]
  have hhk : k * h / k = h := Nat.mul_div_cancel_left _ hk0
  rw [hN, hhk, hNk]
  have hkey : ∀ x : G, (x ^ (k * h) = 1 ∧ orderOf (x ^ (h * D)) = k) ↔
      (D.Coprime k ∧ orderOf (x ^ h) = k) := by
    intro x
    have hxD : x ^ (h * D) = (x ^ h) ^ D := pow_mul x h D
    have hxk : x ^ (k * h) = (x ^ h) ^ k := by rw [← pow_mul, mul_comm]
    rw [hxD, hxk, orderOf_pow]
    constructor
    · rintro ⟨hz1, hz⟩
      have hdvd : orderOf (x ^ h) ∣ k := orderOf_dvd_of_pow_eq_one hz1
      have hle : k ≤ orderOf (x ^ h) := by
        calc k = orderOf (x ^ h) / (orderOf (x ^ h)).gcd D := hz.symm
          _ ≤ orderOf (x ^ h) := Nat.div_le_self _ _
      have hzk : orderOf (x ^ h) = k := le_antisymm (Nat.le_of_dvd hk0 hdvd) hle
      refine ⟨?_, hzk⟩
      rw [hzk] at hz
      have h1 : k / k.gcd D * k.gcd D = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k D)
      rw [hz] at h1
      have hg : k.gcd D = 1 := Nat.eq_of_mul_eq_mul_left hk0 (h1.trans (mul_one k).symm)
      exact (show Nat.Coprime k D from hg).symm
    · rintro ⟨hcop, hz⟩
      refine ⟨?_, ?_⟩
      · rw [← hz]
        exact pow_orderOf_eq_one _
      · rw [hz, Nat.Coprime.gcd_eq_one hcop.symm, Nat.div_one]
  have hset : ({x : G | x ^ (k * h) = 1 ∧ orderOf (x ^ (h * D)) = k} : Finset G) =
      if D.Coprime k then ({x : G | orderOf (x ^ h) = k} : Finset G) else ∅ := by
    split_ifs with hc
    · ext x
      simp only [mem_filter, mem_univ, true_and]
      rw [hkey x]
      exact ⟨fun hx => hx.2, fun hx => ⟨hc, hx⟩⟩
    · ext x
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hkey x]
      exact fun hx => hc hx.1
  rw [hset]
  split_ifs with hc
  · refine card_filter_orderOf_pow_eq ⟨k * D, by rw [hD]; ring⟩ ⟨D, ?_⟩
    rw [hD, show k * h * D = h * (k * D) by ring, Nat.mul_div_cancel_left _ hh0]
  · rfl

end Cyclic

section Field

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- For `α` in a finite extension of a finite field `K` and every `e`, the degree of `α` over `K`
divides `e` exactly when `α ^ (#K ^ e) = α`. -/
private theorem finrank_adjoin_dvd_iff (α : L) (e : ℕ) :
    Module.finrank K K⟮α⟯ ∣ e ↔ α ^ Fintype.card K ^ e = α := by
  have hint : IsIntegral K α := .of_finite K α
  rw [adjoin.finrank hint, (minpoly.irreducible hint).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    minpoly.dvd_iff, Nat.card_eq_fintype_card]
  simp [sub_eq_zero]

omit [Finite L] [Algebra K L] in
/-- A unit `α` of `L` satisfies `α ^ (#K ^ e) = α` exactly when `α ^ (#K ^ e - 1) = 1`. -/
private theorem val_pow_card_pow_eq_iff (α : Lˣ) (e : ℕ) :
    (α : L) ^ Fintype.card K ^ e = α ↔ α ^ (Fintype.card K ^ e - 1) = 1 := by
  have hpos : 1 ≤ Fintype.card K ^ e := Nat.one_le_pow _ _ Fintype.card_pos
  rw [← Units.val_pow_eq_pow_val, Units.val_inj]
  constructor
  · intro h
    have h' : α ^ (Fintype.card K ^ e - 1) * α = 1 * α := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]
      exact h
    exact mul_right_cancel h'
  · intro h
    rw [← Nat.sub_add_cancel hpos, pow_succ, h, one_mul]

/-- **Counting full-degree elements with a primitive power.** Let $K$ be a finite field with $q$
elements, $L$ an extension of $K$ of degree $m$, and $k$ the multiplicative order of an element
$a$ of $K^\times$. Let $C$ be the number of elements $\alpha$ of $L^\times$ with
$[K(\alpha) : K] = m$ such that $\alpha^{(q^m - 1)/k}$ has multiplicative order $k$. Then
$$k \, C = \varphi(k) \sum_{d \mid m,\ \gcd(d, k) = 1} \mu(d) \, (q^{m/d} - 1)$$
in the integers, the sum running over the positive divisors $d$ of $m$ coprime to $k$, with
$\varphi$ Euler's totient function and $\mu$ the Möbius function. The source's setting has
$a \ne 1$; the identity also holds for $a = 1$.

Source: derived here, in the setting of [L. Reis, *The action of GL₂(𝔽q) on irreducible
polynomials over 𝔽q, revisited* (§3.1, Theorem 4 and the paragraph before it, p. 6)][reis2018action]
(not read; unverified); read in arXiv:1608.03915v2, titled there *The action of GL₂(𝔽q) on
irreducible polynomials over 𝔽q*, whose numbering is used. -/
theorem mul_natCard_finrank_adjoin_eq_orderOf_pow_eq (q m k : ℕ) (hq : Fintype.card K = q)
    (hm : Module.finrank K L = m) (a : Kˣ) (hk : orderOf a = k) :
    (k : ℤ) * Nat.card {α : Lˣ // Module.finrank K K⟮(α : L)⟯ = m ∧
        orderOf (α ^ ((q ^ m - 1) / k)) = k} =
      Nat.totient k * ∑ d ∈ m.divisors with d.Coprime k,
        (ArithmeticFunction.moebius d : ℤ) * ((q : ℤ) ^ (m / d) - 1) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hq1 : 1 < q := hq ▸ Fintype.one_lt_card
  have hm0 : 0 < m := hm ▸ Module.finrank_pos
  have hcardL : Fintype.card L = q ^ m := by rw [Module.card_eq_pow_finrank (K := K), hq, hm]
  have hN : Nat.card Lˣ = q ^ m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardL]
  have hk0 : 0 < k := hk ▸ orderOf_pos a
  have hkq : k ∣ q - 1 := by
    rw [← hk, ← hq, ← Fintype.card_units]
    exact orderOf_dvd_card
  let F : ℕ → ℤ := fun r => #{α : Lˣ | Module.finrank K K⟮(α : L)⟯ = r ∧
    orderOf (α ^ ((q ^ m - 1) / k)) = k}
  let Gf : ℕ → ℤ := fun e => #{α : Lˣ | Module.finrank K K⟮(α : L)⟯ ∣ e ∧
    orderOf (α ^ ((q ^ m - 1) / k)) = k}
  have hfg : ∀ e > 0, ∑ r ∈ e.divisors, F r = Gf e := by
    intro e he
    simp only [F, Gf]
    rw [card_eq_sum_card_fiberwise (s := ({α : Lˣ | Module.finrank K K⟮(α : L)⟯ ∣ e ∧
        orderOf (α ^ ((q ^ m - 1) / k)) = k} : Finset Lˣ))
      (f := fun α : Lˣ => Module.finrank K K⟮(α : L)⟯) (t := e.divisors)
      (fun α hα => Nat.mem_divisors.2 ⟨(mem_filter.1 hα).2.1, he.ne'⟩), Nat.cast_sum]
    refine sum_congr rfl fun r hr => ?_
    congr 2
    ext α
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      rw [h1]
      exact Nat.dvd_of_mem_divisors hr
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  have hinv := (sum_eq_iff_sum_mul_moebius_eq.1 hfg) m hm0
  simp only [Int.cast_id] at hinv
  have hq1k : q ≡ 1 [MOD k] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).2 hkq).symm
  have hG : ∀ e, e ∣ m → (k : ℤ) * Gf e =
      if (m / e).Coprime k then (Nat.totient k : ℤ) * ((q : ℤ) ^ e - 1) else 0 := by
    intro e he
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hm0
    have hqe : 1 ≤ q ^ e := Nat.one_le_pow _ _ (by omega)
    have hpred : ({α : Lˣ | Module.finrank K K⟮(α : L)⟯ ∣ e ∧
        orderOf (α ^ ((q ^ m - 1) / k)) = k} : Finset Lˣ) =
        ({α : Lˣ | α ^ (q ^ e - 1) = 1 ∧ orderOf (α ^ (Nat.card Lˣ / k)) = k} : Finset Lˣ) := by
      ext α
      simp only [mem_filter, mem_univ, true_and]
      rw [finrank_adjoin_dvd_iff, val_pow_card_pow_eq_iff, hq, hN]
    have hkn : k ∣ q ^ e - 1 :=
      hkq.trans (by simpa using (Nat.pow_sub_one_dvd_pow_sub_one_iff hq1).2 (one_dvd e))
    have hnN : q ^ e - 1 ∣ Nat.card Lˣ := hN ▸ (Nat.pow_sub_one_dvd_pow_sub_one_iff hq1).2 he
    simp only [Gf]
    rw [hpred, card_filter_pow_eq_one_orderOf_pow_eq hk0 hkn hnN]
    have hsum : ∀ d : ℕ, ∑ i ∈ range d, (q ^ e) ^ i ≡ d [MOD k] := by
      intro d
      induction d with
      | zero => simp [Nat.ModEq]
      | succ d ih =>
        rw [sum_range_succ]
        have hp : (q ^ e) ^ d ≡ 1 [MOD k] := by
          have := hq1k.pow (e * d)
          rwa [one_pow, pow_mul] at this
        exact ih.add hp
    have hm_eq : m = e * (m / e) := (Nat.mul_div_cancel' he).symm
    have hgeom : Nat.card Lˣ / (q ^ e - 1) = ∑ i ∈ range (m / e), (q ^ e) ^ i := by
      rw [Nat.geomSum_eq (le_trans (show 2 ≤ q from hq1) (Nat.le_self_pow he0.ne' q)), ← pow_mul,
        ← hm_eq, hN]
    have hcop : (Nat.card Lˣ / (q ^ e - 1)).Coprime k ↔ (m / e).Coprime k := by
      rw [hgeom, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, (hsum (m / e)).gcd_eq]
    simp only [hcop]
    split_ifs
    · have hmul : k * ((q ^ e - 1) / k * Nat.totient k) = Nat.totient k * (q ^ e - 1) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hkn, mul_comm]
      rw [← Nat.cast_mul, hmul, Nat.cast_mul, Nat.cast_sub hqe, Nat.cast_pow, Nat.cast_one]
    · simp
  have hC : ((Nat.card {α : Lˣ // Module.finrank K K⟮(α : L)⟯ = m ∧
      orderOf (α ^ ((q ^ m - 1) / k)) = k} : ℕ) : ℤ) = F m := by
    simp only [F]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hC, ← hinv, mul_sum, Nat.sum_divisorsAntidiagonal (fun i j => (k : ℤ) * (μ i * Gf j)),
    sum_filter, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  rw [mul_left_comm, hG (m / d) (Nat.div_dvd_of_dvd hdm), Nat.div_div_self hdm hm0.ne']
  split_ifs <;> ring

end Field

end FiniteField
