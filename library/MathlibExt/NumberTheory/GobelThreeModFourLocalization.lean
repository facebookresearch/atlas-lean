/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelSequence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Göbel sequences for primes congruent to three modulo four

If $p$ is prime, $p \equiv 3 \pmod 4$, and $l$ is a natural number with $l < p$, then
$g_{(p-1)/2,\,l}(p)$ lies in $\mathbb{Z}_{(p)}$. This includes $p = 3$, where the recurrence
has exponent $k = 1$.

The proof combines the residue reduction and diagonal arguments in the paper into a single
induction. Since $k = (p-1)/2$ is odd, negating the terms for even $l$ preserves the recurrence
and lets the same lower bound apply for both parities of $l$.

## References

* Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*,
  Journal of Integer Sequences **29** (2026), Article 26.3.8, pp. 1–25, Theorem 1(a), with the
  recurrence (1), Lemma 6 and Propositions 9 and 10.
-/

namespace MetaMathlibExt

/-- **Göbel sequences at index $p$ for primes $p \equiv 3 \pmod 4$.** Let $g_{k,l}$ denote the
$(k, l)$-Göbel sequence and let $p$ be a prime with $p \equiv 3 \pmod 4$. Then for every natural
number $l < p$, the $p$-adic valuation of $g_{(p-1)/2,\,l}(p)$ is nonnegative (the valuation of
$0$ is taken to be $0$); that is, $g_{(p-1)/2,\,l}(p)$ lies in the localization
$\mathbb{Z}_{(p)}$.

Source: Yuh Kobayashi and
Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*, Journal of Integer
Sequences 29 (2026), Article 26.3.8, Theorem 1(a). -/
public theorem gobelSequence_half_pred_mem_localization_of_three_mod_four
    (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) :
    ∀ l, l < p → 0 ≤ padicValRat p (gobelSequence ((p - 1) / 2) l p) := by
  intro l hl
  let : Fact p.Prime := ⟨hp⟩
  let k := (p - 1) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkOdd : Odd k := ⟨p / 4, by dsimp [k]; omega⟩
  have hdouble : p - 1 = k * 2 := by dsimp [k]; omega
  let f (n : ℕ) : ℚ_[p] := gobelSequence k l n
  let g (n : ℕ) : ℚ_[p] := if l % 2 = 1 then f n else -f n
  have hrec (n : ℕ) (hn : 1 ≤ n) :
      ((n + 1 : ℕ) : ℚ_[p]) * g (n + 1) = (n : ℚ_[p]) * g n + g n ^ k := by
    have h := congrArg (fun q : ℚ => (q : ℚ_[p])) (gobelSequence_succ k l n hn)
    have hf : ((n + 1 : ℕ) : ℚ_[p]) * f (n + 1) = (n : ℚ_[p]) * f n + f n ^ k := by
      simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow,
        Nat.cast_succ, mul_add, ← pow_succ', Nat.sub_add_cancel hk,
        mul_comm (gobelSequence k l n : ℚ_[p]) (n : ℚ_[p])] using h
    by_cases hlodd : l % 2 = 1
    · simpa only [g, ite_eq_left hlodd] using hf
    · simpa only [g, ite_eq_right hlodd, hkOdd.neg_pow, mul_neg, ← neg_add] using
        congrArg Neg.neg hf
  -- A nonzero residue of the scaled signed term has the index's parity and is at least the index.
  have hind (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p) :
      ∃ u : ℤ_[p], (u : ℚ_[p]) = (n : ℚ_[p]) * g n ∧
        (PadicInt.toZMod u = 0 ∨
          ∃ a : ℕ, n ≤ a ∧ a < p ∧ a % 2 = n % 2 ∧ PadicInt.toZMod u = (a : ZMod p)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      by_cases hlodd : l % 2 = 1
      · refine ⟨(l : ℤ_[p]), ?_, Or.inr ⟨l, by omega, hl, by omega, map_natCast _ _⟩⟩
        simp [g, f, hlodd, gobelSequence_one]
      · refine ⟨-(l : ℤ_[p]), by simp [g, f, hlodd, gobelSequence_one], ?_⟩
        rw [map_neg, map_natCast]
        by_cases hlzero : l = 0
        · exact Or.inl (by simp [hlzero])
        · refine Or.inr ⟨p - l, by omega, by omega, by omega, ?_⟩
          rw [Nat.cast_sub hl.le, ZMod.natCast_self, zero_sub]
    | succ n hn ih =>
      have hnlt : n < p := by omega
      obtain ⟨u, hu, hres⟩ := ih hnlt.le
      -- Divide by the unit represented by n to recover the unscaled term in ℤ_[p].
      obtain ⟨v, hv⟩ : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime (by omega) hnlt hp))
      let b : ℤ_[p] := (↑v⁻¹ : ℤ_[p]) * u
      have hb : (n : ℤ_[p]) * b = u := by
        dsimp only [b]
        rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
      have hbg : (b : ℚ_[p]) = g n := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        simpa only [PadicInt.coe_mul, PadicInt.coe_natCast, hu] using
          congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hb
      refine ⟨u + b ^ k, ?_, ?_⟩
      · rw [PadicInt.coe_add, PadicInt.coe_pow, hu, hbg, hrec n hn]
      rw [map_add, map_pow]
      let r := PadicInt.toZMod b
      have hr : (n : ZMod p) * r = PadicInt.toZMod u := by
        simpa only [r, map_mul, map_natCast] using congrArg PadicInt.toZMod hb
      have hnz : (n : ZMod p) ≠ 0 :=
        (ZMod.natCast_eq_zero_iff n p).not.mpr (Nat.not_dvd_of_pos_of_lt hn hnlt)
      change PadicInt.toZMod u + r ^ k = 0 ∨ _
      rcases hres with hz | ⟨a, hna, hap, hpar, ha⟩
      · have hrz : r = 0 := (mul_eq_zero.mp (hr.trans hz)).resolve_left hnz
        exact Or.inl (by rw [hz, hrz, zero_pow (by omega : k ≠ 0), add_zero])
      · rw [ha] at hr ⊢
        have hup (hs : r ^ k = 1) : (a : ZMod p) + r ^ k = 0 ∨
            ∃ c : ℕ, n + 1 ≤ c ∧ c < p ∧ c % 2 = (n + 1) % 2 ∧
              (a : ZMod p) + r ^ k = (c : ZMod p) := by
          rw [hs, ← Nat.cast_succ]
          by_cases hend : a.succ = p
          · exact Or.inl (by rw [hend, ZMod.natCast_self])
          · exact Or.inr ⟨a + 1, by omega, by omega, by omega, rfl⟩
        by_cases heq : a = n
        · have hr1 : r = 1 := mul_left_cancel₀ hnz (by simpa [heq] using hr)
          exact hup (by rw [hr1, one_pow])
        · have haz : (a : ZMod p) ≠ 0 :=
            (ZMod.natCast_eq_zero_iff a p).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hap)
          have hrz : r ≠ 0 := fun h => haz (by simpa [h] using hr.symm)
          have hrsq : (r ^ k) ^ 2 = 1 := by
            rw [← pow_mul, ← hdouble]
            exact ZMod.pow_card_sub_one_eq_one hrz
          rcases sq_eq_one_iff.mp hrsq with hs | hs
          · exact hup hs
          · refine Or.inr ⟨a - 1, by omega, by omega, by omega, ?_⟩
            rw [hs, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, sub_eq_add_neg]
  obtain ⟨u, hu, hres⟩ := hind p hp.pos le_rfl
  have hz : PadicInt.toZMod u = 0 := by
    rcases hres with hz | ⟨a, hpa, hap, _, _⟩
    · exact hz
    · omega
  have hdvd : (p : ℤ_[p]) ∣ u := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact RingHom.mem_ker.mpr hz
  obtain ⟨v, hv⟩ := hdvd
  have hgv : g p = (v : ℚ_[p]) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [← hu, hv, PadicInt.coe_mul, PadicInt.coe_natCast]
  have hnorm : ‖g p‖ ≤ 1 := by
    rw [hgv, PadicInt.norm_coe]
    exact PadicInt.norm_le_one v
  rw [← Padic.valuation_ratCast, ← Padic.norm_le_one_iff_val_nonneg]
  by_cases hlodd : l % 2 = 1 <;> simpa [g, f, hlodd] using hnorm

end MetaMathlibExt
