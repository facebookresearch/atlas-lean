/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesExpansion
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard
public import MathlibExt.NumberTheory.QuadraticForms.SquareRootsOfDiscriminantCount
public import MathlibExt.NumberTheory.QuadraticForms.PrimitiveRepresentationsRoots

/-!
# The coefficients of the series of reduced forms

For a fundamental discriminant `D < -4`, the coefficients `b_n` of
`B(s) = Σ_q (a(q)^{-s} + Σ_{(m, k), k ≥ 1, gcd(m, k) = 1} q(m, k)^{-s})`, summed over the reduced
forms `q = (a, b, c)` of discriminant `D` (`MetaMathlibExt.reducedFormsCoeffs`), are the Dirichlet
coefficients `ν_D(n)` of `ζ_K(s)/ζ(2s)`, `K = ℚ(√D)` (`MetaMathlibExt.AbsMoebiusKronecker.nu`).

## Proof

For each `q`, the primitive representations `(m, k)` of `n` with `k = 0` are `(±1, 0)` when
`a = n`, and the others pair off under `(m, k) ↦ (-m, -k)`, one of each pair having `k > 0`. So
`2 b_n` is the number of primitive representations of `n` by the reduced forms, which is twice the
number of `β` modulo `2n` with `β² ≡ D (mod 4n)`
(`MetaMathlibExt.sum_natCard_primitiveRepresentations`). That number is `ν_D(n)`
(`MetaMathlibExt.card_filter_sq_sub_dvd_eq_nu`).

## Main results

* `MetaMathlibExt.reducedFormsCoeffs_eq_nu`.
* `MetaMathlibExt.reducedFormsCoeffs_zero`: the constant coefficient `b_0` is `0`.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset

namespace ReducedFormsCoeffs

-- `x² ≤ B` bounds the integer `x` by `B`.
private lemma mem_Icc_of_sq_le {x B : ℤ} (h : x ^ 2 ≤ B) : x ∈ Icc (-B) B := by
  have := Int.natAbs_le_self_sq x
  rw [Int.natCast_natAbs] at this
  exact mem_Icc.2 (abs_le.1 (this.trans h))

-- The representations of `n` by a positive definite form lie in a box.
private lemma mem_box {q : ℤ × ℤ × ℤ} (ha : 0 < q.1) (hd : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0)
    {n : ℕ} {p : ℤ × ℤ} (hp : binaryFormValue q p.1 p.2 = n) :
    p ∈ Icc (-(4 * q.1 * n * (1 + |q.2.1|))) (4 * q.1 * n * (1 + |q.2.1|)) ×ˢ
      Icc (-(4 * q.1 * n * (1 + |q.2.1|))) (4 * q.1 * n * (1 + |q.2.1|)) := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨m, k⟩ := p
  simp only [binaryFormValue] at hp ha hd ⊢
  have h4 : 4 * a * n = (2 * a * m + b * k) ^ 2 + (4 * a * c - b ^ 2) * k ^ 2 := by
    rw [← hp]; ring
  have hn : (0 : ℤ) ≤ 4 * a * n := by positivity
  have hk := mem_Icc.1 (mem_Icc_of_sq_le (B := 4 * a * n)
    (by nlinarith [sq_nonneg (2 * a * m + b * k), sq_nonneg k]))
  have hm := mem_Icc.1 (mem_Icc_of_sq_le (B := 4 * a * n) (x := 2 * a * m + b * k)
    (by nlinarith [sq_nonneg k]))
  have hb := abs_nonneg b
  have hbk : |b * k| ≤ |b| * (4 * a * n) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 hk) hb
  have hbk' := abs_le.1 hbk
  simp only [mem_product, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [mul_nonneg hb hn]

-- `Nat.card` of a predicate supported in a finset.
private lemma natCard_eq_card {P : ℤ × ℤ → Prop} [DecidablePred P] (S : Finset (ℤ × ℤ))
    (h : ∀ p, P p → p ∈ S) : Nat.card {p // P p} = (S.filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by
    simp only [mem_filter]; exact ⟨fun hp => ⟨h p hp, hp⟩, fun hp => hp.2⟩)

-- The pairing: the primitive representations of `n` by `q` number twice
-- `[a = n] + #{(m, k) : k > 0}`.
private lemma natCard_rep_eq {q : ℤ × ℤ × ℤ} (ha : 0 < q.1) (hd : q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0)
    {n : ℕ} (hn : 0 < n) :
    (Nat.card {p : ℤ × ℤ // IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ) =
      2 * ((if q.1 = (n : ℤ) then 1 else 0) + (Nat.card {p : ℤ × ℤ //
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ)) := by
  classical
  have hM1 : 1 ≤ 4 * q.1 * n * (1 + |q.2.1|) := by
    have h1 : (1 : ℤ) ≤ q.1 * n :=
      one_le_mul_of_one_le_of_one_le (by omega) (by exact_mod_cast hn)
    nlinarith [abs_nonneg q.2.1]
  have hbox := fun (p : ℤ × ℤ) (hp : binaryFormValue q p.1 p.2 = n) => mem_box ha hd hp
  generalize 4 * q.1 * n * (1 + |q.2.1|) = M at hM1 hbox
  have hmem : ∀ p : ℤ × ℤ, p ∈ Icc (-M) M ×ˢ Icc (-M) M ↔
      (-M ≤ p.1 ∧ p.1 ≤ M) ∧ (-M ≤ p.2 ∧ p.2 ≤ M) := fun p => by simp [mem_product, mem_Icc]
  generalize Icc (-M) M ×ˢ Icc (-M) M = S at hmem hbox
  rw [natCard_eq_card S fun p hp => hbox p hp.2, natCard_eq_card S fun p hp => hbox p hp.2.2]
  -- split by the sign of `k`
  have hsplit := card_filter_add_card_filter_not
    (s := S.filter fun p : ℤ × ℤ => IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n)
    (fun p : ℤ × ℤ => p.2 = 0)
  have hsplit' := card_filter_add_card_filter_not
    (s := (S.filter fun p : ℤ × ℤ => IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n).filter
      fun p => ¬p.2 = 0) (fun p : ℤ × ℤ => 0 < p.2)
  simp only [filter_filter] at hsplit hsplit'
  -- the representations with `k = 0`
  have h0 : (S.filter fun p : ℤ × ℤ =>
      (IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n) ∧ p.2 = 0).card =
      if q.1 = (n : ℤ) then 2 else 0 := by
    split_ifs with hqn
    · rw [← card_pair (show ((1 : ℤ), (0 : ℤ)) ≠ (-1, 0) by decide)]
      congr 1
      ext ⟨m, k⟩
      rw [mem_filter, hmem]
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, binaryFormValue]
      constructor
      · rintro ⟨-, ⟨hc, -⟩, rfl⟩
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hc) with rfl | rfl <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨by omega, ⟨by simp [isCoprime_zero_right], by simp [hqn]⟩, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨m, k⟩ - ⟨⟨hc, hv⟩, rfl⟩
      simp only [binaryFormValue] at hv
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hc) with rfl | rfl <;>
        exact hqn (by simpa using hv)
  -- the representations with `k < 0` and `k > 0` correspond under negation
  have hneg : (S.filter fun p : ℤ × ℤ =>
      ((IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n) ∧ ¬p.2 = 0) ∧ ¬0 < p.2).card =
      (S.filter fun p : ℤ × ℤ =>
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n).card := by
    refine card_nbij' (fun p => -p) (fun p => -p) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => neg_neg p) (fun p _ => neg_neg p)
    · rw [mem_coe, mem_filter, hmem] at hp ⊢
      simp only [Prod.fst_neg, Prod.snd_neg, binaryFormValue] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨hc, hv⟩, hk0⟩, hk⟩ := hp
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, hc.neg_neg,
        by rw [← hv]; ring⟩
    · rw [mem_coe, mem_filter, hmem] at hp ⊢
      simp only [Prod.fst_neg, Prod.snd_neg, binaryFormValue] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hk, hc, hv⟩ := hp
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨hc.neg_neg, by rw [← hv]; ring⟩,
        by omega⟩, by omega⟩
  have hpos : (S.filter fun p : ℤ × ℤ =>
      ((IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n) ∧ ¬p.2 = 0) ∧ 0 < p.2).card =
      (S.filter fun p : ℤ × ℤ =>
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n).card := by
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hS, ⟨hP, -⟩, hk⟩; exact ⟨hS, hk, hP⟩
    · rintro ⟨hS, hk, hP⟩; exact ⟨hS, ⟨hP, hk.ne'⟩, hk⟩
  rw [← hsplit, ← hsplit', h0, hneg, hpos]
  split_ifs <;> push_cast <;> ring

end ReducedFormsCoeffs

open ReducedFormsCoeffs in
/-- **The coefficients of the series of reduced forms.** Let `D < -4` be a fundamental
discriminant and `n ≥ 1`. Let `b_n` be the coefficient of `n^{-s}` in
`B(s) = Σ_q (a(q)^{-s} + Σ_{(m, k), k ≥ 1, gcd(m, k) = 1} q(m, k)^{-s})`, the sum running over the
reduced forms `q = (a, b, c)` of discriminant `D` (`reducedFormsCoeffs`). Then `b_n = ν_D(n)`,
where `ν_D = |μ| ⋆ χ_D` (`AbsMoebiusKronecker.nu`) has Dirichlet series `ζ_K(s)/ζ(2s)` for
`K = ℚ(√D)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (pp. 311–312), the identity (1.3.2)
(p. 312), compared coefficient by coefficient; the count behind it is worked out here. -/
theorem reducedFormsCoeffs_eq_nu {D : ℤ} (hD : IsFundamentalDiscriminant D) (h4 : D < -4)
    {n : ℕ} (hn : 0 < n) :
    reducedFormsCoeffs (reducedFormsOfDiscriminant D) n = (AbsMoebiusKronecker.nu D n : ℝ) := by
  have hS2 := card_filter_sq_sub_dvd_eq_nu hD hn.ne'
  have hpair : ∀ q ∈ reducedFormsOfDiscriminant D,
      (Nat.card {p : ℤ × ℤ // IsCoprime p.1 p.2 ∧
        q.1 * p.1 ^ 2 + q.2.1 * p.1 * p.2 + q.2.2 * p.2 ^ 2 = n} : ℝ) =
      2 * ((if q.1 = (n : ℤ) then 1 else 0) + (Nat.card {p : ℤ × ℤ //
        0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = n} : ℝ)) := fun q hq => by
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    exact natCard_rep_eq hr.1 (by rw [discrim] at hdisc; linarith) hn
  have h := congrArg (fun x : ℕ => (x : ℝ)) (sum_natCard_primitiveRepresentations hD h4 hn)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [sum_congr rfl hpair, ← mul_sum, sum_add_distrib] at h
  rw [reducedFormsCoeffs, reducedFormsFirstCoeffs]
  have h2 : ((((Finset.range (2 * n)).filter fun b : ℕ =>
      (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D).card : ℤ) : ℝ) = (AbsMoebiusKronecker.nu D n : ℝ) := by
    exact_mod_cast hS2
  push_cast at h2
  linarith

/-- **The constant coefficient of the series of reduced forms vanishes.** For every integer `D`,
the coefficient `b_0` of
`B(s) = Σ_q (a(q)^{-s} + Σ_{(m, k), k ≥ 1, gcd(m, k) = 1} q(m, k)^{-s})`, the sum running over the
reduced forms `q = (a, b, c)` of discriminant `D` (`reducedFormsCoeffs`), is `0`: a reduced form
has `a > 0`, and it takes the value `0` at no pair `(m, k)` with `k ≥ 1`. -/
theorem reducedFormsCoeffs_zero (D : ℤ) :
    reducedFormsCoeffs (reducedFormsOfDiscriminant D) 0 = 0 := by
  unfold reducedFormsCoeffs reducedFormsFirstCoeffs
  have h1 : ∀ q ∈ reducedFormsOfDiscriminant D, (if q.1 = ((0 : ℕ) : ℤ) then (1 : ℝ) else 0) = 0 :=
    fun q hq => by
      have := (GaussClassNumberTotient.mem_reducedForms.1 hq).1.1
      have hne : q.1 ≠ ((0 : ℕ) : ℤ) := by push_cast; omega
      simp only [hne, ↓reduceIte]
  have h2 : ∀ q ∈ reducedFormsOfDiscriminant D, (Nat.card {p : ℤ × ℤ //
      0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = ((0 : ℕ) : ℤ)} : ℝ) = 0 := by
    intro q hq
    have hr := (GaussClassNumberTotient.mem_reducedForms.1 hq).1
    rw [Nat.cast_eq_zero, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨p, hp, _, hv⟩ => ?_⟩
    have h := hr.le_eval_of_ne_zero (m := p.1) (n := p.2) hp.ne'
    have ha := hr.1
    have hac := hr.2.2.2.1
    unfold binaryFormValue at hv
    push_cast at hv
    omega
  rw [sum_eq_zero h1, sum_eq_zero h2, add_zero]

end MetaMathlibExt
