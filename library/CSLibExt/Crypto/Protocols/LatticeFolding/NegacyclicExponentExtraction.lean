/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot

import MathlibExt.RingTheory.Polynomial.Negacyclic

/-!
# Constant-term extraction of exponents in the negacyclic ring

Let `d = 2^j` with `0 < j`, let `d' = d/2`, and let `q` be a natural number. In the quotient
`(ZMod q)[X]/(X^d + 1)`, this module defines the set `M = {0, 1, X, …, X^(d-1)}`
(`negacyclicMonomials`), the encodings `exp(a)` and `EXP(a)` of an integer `a` (`negacyclicExp`,
`negacyclicExpSet`), the extraction element `ψ = ∑_{1 ≤ i < d'} i (X^(-i) + X^i)`
(`negacyclicExtractionElement`), and the constant term `ct` (`negacyclicConstantTerm`).

## Main results

* `constantTerm_exp_and_exists_mem_negacyclicExpSet`: for every `q`, if `-d' < a < d'` and
  `b ∈ EXP(a)`, then `ct(b ψ)` is the residue of `a`; and every `b ∈ M` lies in `EXP(t)` for an
  integer `-d' < t < d'` whose residue is `ct(b ψ)`.
* `constantTerm_exp_and_converse`: the statement with `d - 1 ≤ q` assumed in its second part,
  derived from the previous theorem.

## Implementation notes

The constant term is coordinate `0` of the coefficient vector `NegacyclicRing.coeffEquiv`, so it is
`ZMod q`-linear. Since `X^d = -1`, for `m < 2d` the constant term of `X^m` is `1` at `m = 0`, `-1`
at `m = d` and `0` otherwise (`NegacyclicRing.coeffEquiv_root_pow`). Expanding `X^k ψ` over the
terms of `ψ` shows that for `k < d` the constant term of `X^k ψ` is the residue of `k` when
`k < d'`, zero when `k = d'`, and the residue of `k - d` when `d' < k < d`.

## References

* [D. Boneh and B. Chen, *LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for
  Succinct Proof Systems*][boneh2025latticefoldplus]
-/

@[expose] public section

open Polynomial

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- The zero element and the coefficient-one monomials in the negacyclic quotient. -/
noncomputable def negacyclicMonomials (q j : ℕ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  {b | b = 0 ∨ ∃ k : ℕ, k < 2 ^ j ∧
    b = AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k}

/-- For `-2^j < a < 2^j`, the signed power `sgn(a) X^a`, with value zero at zero.
For negative `a`, the relation `X^(2^j) = -1` gives `-X^a = X^(a + 2^j)`. -/
noncomputable def negacyclicExp (q j : ℕ) (a : ℤ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  if a = 0 then 0 else
    AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^
      (if a < 0 then (a + (2 ^ j : ℕ)).toNat else a.toNat)

/-- The exponent encodings: for `d = 2^j`, `EXP(0) = {0, 1, X^(d/2)}` (natural-number division),
and `EXP(a) = {negacyclicExp q j a}` for `a ≠ 0`. -/
noncomputable def negacyclicExpSet (q j : ℕ) (a : ℤ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  if a = 0 then
    {0, 1, AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (2 ^ j / 2)}
  else {negacyclicExp q j a}

/-- The extraction element `∑_{1 ≤ i < 2^j/2} i (X^(-i) + X^i)`.
The polynomial representative uses `X^(-i) = -X^(2^j - i)`. -/
noncomputable def negacyclicExtractionElement (q j : ℕ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  AdjoinRoot.mk _ (∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
    C (i : ZMod q) * (X ^ i - X ^ (2 ^ j - i)))

/-- The constant coefficient of the canonical remainder in the negacyclic quotient. -/
noncomputable def negacyclicConstantTerm (q j : ℕ)
    (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) : ZMod q :=
  (AdjoinRoot.modByMonicHom (show (X ^ (2 ^ j) + 1 : (ZMod q)[X]).Monic from by
    simpa using monic_X_pow_add_C (1 : ZMod q)
      (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))) b).coeff 0

private lemma two_pow_eq_two_mul_half {j : ℕ} (hj : 0 < j) : 2 ^ j = 2 * (2 ^ j / 2) :=
  (Nat.two_mul_div_two_of_even (Nat.even_pow.2 ⟨even_two, hj.ne'⟩)).symm

/-- The constant term is coordinate `0` of the coefficient vector. -/
private lemma negacyclicConstantTerm_eq_coeffEquiv (q j : ℕ)
    (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :
    negacyclicConstantTerm q j b =
      NegacyclicRing.coeffEquiv (ZMod q) (2 ^ j) b ⟨0, Nat.pos_of_neZero _⟩ :=
  rfl

private lemma negacyclicConstantTerm_zero (q j : ℕ) :
    negacyclicConstantTerm q j (0 : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) = 0 := by
  rw [negacyclicConstantTerm_eq_coeffEquiv, map_zero, Pi.zero_apply]

/-- For `m < 2d`, the constant term of `X^m` is `1` at `m = 0`, `-1` at `m = d`, and `0`
otherwise. -/
private lemma negacyclicConstantTerm_root_pow (q j m : ℕ) (hm : m < 2 * 2 ^ j) :
    negacyclicConstantTerm q j (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ m) =
      (if m = 0 then 1 else 0) - if m = 2 ^ j then 1 else 0 := by
  rw [negacyclicConstantTerm_eq_coeffEquiv, NegacyclicRing.coeffEquiv_root_pow (ZMod q) hm,
    Fin.val_mk, zero_add]

/-- The constant term of `X^k ψ`, expanded over the terms `i (X^i - X^(d - i))` of `ψ`. -/
private lemma negacyclicConstantTerm_root_pow_mul (q j k : ℕ) :
    negacyclicConstantTerm q j
        (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k * negacyclicExtractionElement q j) =
      ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2), (i : ZMod q) *
        (negacyclicConstantTerm q j (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + i)) -
          negacyclicConstantTerm q j
            (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + (2 ^ j - i)))) := by
  have h : AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k * negacyclicExtractionElement q j =
      ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2), (i : ZMod q) •
        (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + i) -
          AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + (2 ^ j - i))) := by
    simp only [negacyclicExtractionElement, map_sum, Finset.mul_sum, map_mul, map_sub, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def, AdjoinRoot.algebraMap_eq, pow_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, negacyclicConstantTerm_eq_coeffEquiv, map_sum, Finset.sum_apply, map_smul,
    Pi.smul_apply, map_sub, Pi.sub_apply, smul_eq_mul]

/-- For `k < d`, the constant term of `X^k ψ` is `k` if `1 ≤ k < d'`, minus `d - k` if
`1 ≤ d - k < d'`. -/
private lemma negacyclicConstantTerm_root_pow_mul_eq (q j k : ℕ) (hk : k < 2 ^ j) :
    negacyclicConstantTerm q j
        (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k * negacyclicExtractionElement q j) =
      (if k ∈ Finset.Ico 1 (2 ^ j / 2) then (k : ZMod q) else 0) -
        if 2 ^ j - k ∈ Finset.Ico 1 (2 ^ j / 2) then ((2 ^ j - k : ℕ) : ZMod q) else 0 := by
  have key : ∀ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2), (i : ZMod q) *
      (negacyclicConstantTerm q j (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + i)) -
        negacyclicConstantTerm q j
          (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (k + (2 ^ j - i)))) =
      (if i = k then (i : ZMod q) else 0) - if i = 2 ^ j - k then (i : ZMod q) else 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [negacyclicConstantTerm_root_pow q j _ (by omega),
      negacyclicConstantTerm_root_pow q j _ (by omega)]
    have h₁ : ¬k + i = 0 := by omega
    have h₂ : ¬k + (2 ^ j - i) = 0 := by omega
    have h₃ : k + i = 2 ^ j ↔ i = 2 ^ j - k := by omega
    have h₄ : k + (2 ^ j - i) = 2 ^ j ↔ i = k := by omega
    simp only [h₁, h₂, h₃, h₄, ↓reduceIte]
    split_ifs <;> ring
  rw [negacyclicConstantTerm_root_pow_mul, Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- **Constant-term extraction of exponents for every modulus.** Let `q` be a natural number
(`ZMod 0` is `ℤ`), let `d = 2^j` with `0 < j`, let `d' = d/2`, and work in `(ZMod q)[X]/(X^d + 1)`.
Let `M = {0, 1, X, …, X^(d-1)}` (`negacyclicMonomials q j`). For an integer `-d < a < d`, let
`EXP(0) = {0, 1, X^(d')}` and `EXP(a) = {sgn(a) X^a}` for `a ≠ 0`, where `-X^a = X^(a + d)` for
`a < 0` (`negacyclicExpSet q j a`). Let `ψ = ∑_{1 ≤ i < d'} i (X^(-i) + X^i)`
(`negacyclicExtractionElement q j`), and let `ct(b)` be the constant coefficient of the
representative of `b` of degree less than `d` (`negacyclicConstantTerm q j b`). Then:

1. for every integer `a` with `-d' < a < d'` and every `b ∈ EXP(a)`, `ct(b ψ)` is the residue of
   `a` modulo `q`;
2. for every `b ∈ M` and every residue `a` with `ct(b ψ) = a`, there is an integer `t` with
   `-d' < t < d'` whose residue modulo `q` is `a` and such that `b ∈ EXP(t)`.

This is `constantTerm_exp_and_converse` without the hypothesis `d - 1 ≤ q` of its second part.

Source: derived here. -/
theorem constantTerm_exp_and_exists_mem_negacyclicExpSet (q j : ℕ) (hj : 0 < j) :
    (∀ (a : ℤ) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
      -(↑(2 ^ j / 2) : ℤ) < a → a < (↑(2 ^ j / 2) : ℤ) →
      b ∈ negacyclicExpSet q j a →
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = (a : ZMod q)) ∧
    (∀ (a : ZMod q) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
      b ∈ negacyclicMonomials q j →
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = a →
      ∃ t : ℤ, -(↑(2 ^ j / 2) : ℤ) < t ∧ t < (↑(2 ^ j / 2) : ℤ) ∧
        (t : ZMod q) = a ∧ b ∈ negacyclicExpSet q j t) := by
  have hd := two_pow_eq_two_mul_half hj
  have hd0 := Nat.two_pow_pos j
  have forward (t : ℤ) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]))
      (hl : -((2 ^ j / 2 : ℕ) : ℤ) < t) (hu : t < ((2 ^ j / 2 : ℕ) : ℤ))
      (hb : b ∈ negacyclicExpSet q j t) :
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = (t : ZMod q) := by
    by_cases ht : t = 0
    · subst t
      rw [negacyclicExpSet, ite_eq_left rfl,
        ← pow_zero (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]))] at hb
      rw [Int.cast_zero]
      rcases hb with rfl | rfl | rfl
      · rw [zero_mul, negacyclicConstantTerm_zero]
      all_goals
        rw [negacyclicConstantTerm_root_pow_mul_eq q j _ (by omega)]
        simp (disch := omega) only [Finset.mem_Ico, ite_eq_right, sub_zero]
    rw [negacyclicExpSet, ite_eq_right ht, Set.mem_singleton_iff] at hb
    rw [hb, negacyclicExp, ite_eq_right ht]
    split_ifs with hneg
    all_goals
      rw [negacyclicConstantTerm_root_pow_mul_eq q j _ (by omega)]
      simp (disch := omega) only [Finset.mem_Ico, ite_eq_left, ite_eq_right]
    · rw [zero_sub, ← Int.cast_natCast, ← Int.cast_neg]
      congr 1
      omega
    · rw [sub_zero, ← Int.cast_natCast, Int.toNat_of_nonneg (not_lt.mp hneg)]
  refine ⟨forward, ?_⟩
  intro a b hb hab
  suffices ∃ t : ℤ, -((2 ^ j / 2 : ℕ) : ℤ) < t ∧ t < ((2 ^ j / 2 : ℕ) : ℤ) ∧
      b ∈ negacyclicExpSet q j t by
    obtain ⟨t, hl, hu, hmem⟩ := this
    exact ⟨t, hl, hu, (forward t b hl hu hmem).symm.trans hab, hmem⟩
  rcases hb with rfl | ⟨k, hk, rfl⟩
  · exact ⟨0, by omega, by omega, by simp [negacyclicExpSet]⟩
  rcases lt_trichotomy k (2 ^ j / 2) with h | rfl | h
  · refine ⟨k, by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [negacyclicExpSet]
    · simp [negacyclicExpSet, negacyclicExp, hk0.ne']
  · exact ⟨0, by omega, by omega, by simp [negacyclicExpSet]⟩
  · refine ⟨(k : ℤ) - (2 ^ j : ℕ), by omega, by omega, ?_⟩
    have hneg : (k : ℤ) - (2 ^ j : ℕ) < 0 := by omega
    rw [negacyclicExpSet, ite_eq_right hneg.ne, Set.mem_singleton_iff, negacyclicExp,
      ite_eq_right hneg.ne, ite_eq_left hneg, sub_add_cancel, Int.toNat_natCast]

/-- Constant-term extraction of exponents in the negacyclic ring, from Boneh and Chen,
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247, Section 2, Lemma 2.2 and the definitions of `M`, `exp`,
and `EXP` (https://eprint.iacr.org/2025/247).

With `d = 2^j` and `d' = d/2`, every encoding of an integer in `(-d', d')` extracts that
integer modulo `q`. Conversely, monomiality together with the extraction equality recovers
an integer representative in this range and its encoding. Thus both checks certify a range
claim about the residue; monomiality alone does not bind a separately claimed residue.

The condition `0 < j` excludes `d = 1`, whose range is empty. The converse assumes
`d - 1 ≤ q`, which makes the in-range representative of each residue unique; without it a
residue need not determine which in-range integer was encoded, as `q = 3`, `d = 8`, and
`b = X^3` show. No primality or strong-sampling-set assumption is needed for extraction. -/
theorem constantTerm_exp_and_converse (q j : ℕ) (hj : 0 < j) :
    (∀ (a : ℤ) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
      -(↑(2 ^ j / 2) : ℤ) < a → a < (↑(2 ^ j / 2) : ℤ) →
      b ∈ negacyclicExpSet q j a →
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = (a : ZMod q)) ∧
    (2 ^ j - 1 ≤ q →
      ∀ (a : ZMod q) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
        b ∈ negacyclicMonomials q j →
        negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = a →
        ∃ t : ℤ, -(↑(2 ^ j / 2) : ℤ) < t ∧ t < (↑(2 ^ j / 2) : ℤ) ∧
          (t : ZMod q) = a ∧ b ∈ negacyclicExpSet q j t) :=
  -- The hypothesis `2 ^ j - 1 ≤ q` is not needed: the theorem above omits it.
  (constantTerm_exp_and_exists_mem_negacyclicExpSet q j hj).imp_right fun h _ => h

end Cslib.Crypto.Protocols.LatticeFolding
