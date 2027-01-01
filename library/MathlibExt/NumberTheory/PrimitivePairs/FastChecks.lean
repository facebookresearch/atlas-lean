/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Certificates with natural number witnesses

Checking powers in base 32 keeps the exponents small during kernel reduction. The
coprimality tests are valid even without a primality certificate for the field size.
-/

namespace MetaMathlibExt.PrimitivePairs

/-- Test whether `a` and `b` are coprime divisors of `q` greater than one. -/
@[expose] public def incompatible (q a b : ℕ) : Bool :=
  1 < a && 1 < b && q % a == 0 && q % b == 0 && a.gcd b == 1

/-- Modular power using `k` base-32 digits of the exponent. -/
@[expose] public def window (x e q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | k + 1 => (x ^ (e % 32) * (window x (e / 32) q k) ^ 32) % q

/-- Test coprimality with `q` of `x` and each power residue plus `q - 1`, using six
base-32 digits of each exponent `(q - 1) / p` from the list. -/
@[expose] public def orderTest (q : ℕ) (ps : List ℕ) (x : ℕ) : Bool :=
  x.gcd q == 1 && ps.all fun p => (window x ((q - 1) / p) q 6 + q - 1).gcd q == 1

/-- Check `q < 32 ^ 6`, the congruence `x * y ≡ x * x + 1` modulo `q`, and the
order tests for both candidates on the supplied list. -/
@[expose] public def pairTest (q : ℕ) (ps : List ℕ) (x y : ℕ) : Bool :=
  q < 32 ^ 6 && x * y % q == (x * x + 1) % q && orderTest q ps x && orderTest q ps y

private lemma window_eq (x e q k : ℕ) (he : e < 32 ^ k) : window x e q k = x ^ e % q := by
  induction k generalizing e with
  | zero => simp at he; simp [he, window]
  | succ k ih =>
    have hl : e / 32 < 32 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr (by rwa [pow_succ] at he)
    rw [window, ih _ hl]
    calc
      _ = (x ^ (e % 32) * (x ^ (e / 32)) ^ 32) % q := by
        rw [Nat.mul_mod, Nat.pow_mod (x ^ (e / 32) % q), Nat.mod_mod, ← Nat.pow_mod,
          ← Nat.mul_mod]
      _ = _ := by rw [← pow_mul, mul_comm (e / 32), ← pow_add, Nat.mod_add_div]

variable {F : Type*} [Field F] [Fintype F] {q : ℕ}

/-- A field cannot have a size with two coprime nontrivial divisors. -/
public theorem incompatible_false (hq : Fintype.card F = q) {a b : ℕ}
    (h : incompatible q a b = true) : False := by
  simp only [incompatible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hda⟩, hdb⟩, hg⟩ := h
  obtain ⟨n, hp, he⟩ := FiniteField.card F (ringChar F)
  rw [hq] at he
  have hd (m : ℕ) (hm : 1 < m) (hdiv : q % m = 0) : ringChar F ∣ m := by
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hd' := hrm.trans (Nat.dvd_of_mod_eq_zero hdiv)
    rw [he] at hd'
    rwa [← (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd')]
  exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (hd a ha hda) (hd b hb hdb))

private lemma cast_mod (hq : Fintype.card F = q) (x : ℕ) : ((x % q : ℕ) : F) = x := by
  have hzero : (q : F) = 0 := by rw [← hq, FiniteField.cast_card_eq_zero]
  simpa [hzero] using congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div x q)

private lemma cast_ne (hq : Fintype.card F = q) {x : ℕ} (h : x.gcd q = 1) : (x : F) ≠ 0 := by
  intro hx
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  have hd : ringChar F ∣ q := by rw [← hq, ← ringChar.spec, FiniteField.cast_card_eq_zero]
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd ((ringChar.spec F x).mp hx) hd)

private lemma order_of_test (hq : Fintype.card F = q) (hl : q < 32 ^ 6)
    {ps : List ℕ} (hs : ps.toFinset = (q - 1).primeFactors) {x : ℕ}
    (h : orderTest q ps x = true) : IsPrimitiveRoot (x : F) (q - 1) := by
  simp only [orderTest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hn : 1 < q := hq ▸ Fintype.one_lt_card (α := F)
  have he := FiniteField.pow_card_sub_one_eq_one (x : F) (cast_ne hq h.1)
  rw [hq] at he
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_of_pow_and_pow_div_prime he fun p hp hd hh => ?_
  have hm : p ∈ ps := by
    rw [← List.mem_toFinset, hs]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hc := cast_ne hq (h.2 p hm)
  have hb := (Nat.div_le_self (q - 1) p).trans_lt (by omega : q - 1 < 32 ^ 6)
  rw [window_eq _ _ _ _ hb, Nat.cast_sub (by omega), Nat.cast_add, cast_mod hq, Nat.cast_pow,
    hh, show (q : F) = 0 by rw [← hq, FiniteField.cast_card_eq_zero], add_zero,
    Nat.cast_one, sub_self] at hc
  exact hc rfl

/-- If `pairTest` succeeds for `x,y` and the entries of `ps` form exactly the set of
prime divisors of `q - 1`, then any field of size `q` contains a primitive pair. -/
public theorem pair_of_test (hq : Fintype.card F = q) {ps : List ℕ}
    (hs : ps.toFinset = (q - 1).primeFactors) {x y : ℕ} (h : pairTest q ps x y = true) :
    ∃ z : F, IsPrimitiveRoot z (q - 1) ∧ IsPrimitiveRoot (z + z⁻¹) (q - 1) := by
  simp only [pairTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hl, he⟩, hx⟩, hy⟩ := h
  have hx0 := cast_ne hq (x := x) (by simpa using (Bool.and_eq_true_iff.mp hx).1)
  have hxy := congrArg (Nat.cast : ℕ → F) he
  simp only [cast_mod hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hxy
  refine ⟨x, order_of_test hq hl hs hx, ?_⟩
  have hv : (x : F) + (x : F)⁻¹ = y := by
    apply mul_left_cancel₀ hx0
    rw [mul_add, mul_inv_cancel₀ hx0, hxy]
  rw [hv]
  exact order_of_test hq hl hs hy

end MetaMathlibExt.PrimitivePairs
