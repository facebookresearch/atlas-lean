/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Digit tests for central binomial coefficients modulo a prime

## References

* E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers and related sequences*](https://arxiv.org/abs/math/0407326v1),
  §4, Theorems 4.3–4.4, pp. 11–12.
-/

namespace MetaMathlibExt

private lemma one_digit (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom : ZMod p) =
      (if 2 * (n % p) < p then ((n % p).centralBinom : ZMod p) else 0) *
        ((n / p).centralBinom : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*n) (k := n)
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr H
  rw [Nat.cast_mul] at h
  have eqn : 2*n = 2*(n%p)+p*(2*(n/p)) := by
    calc 2*n = 2*(n%p+p*(n/p)) := by rw [Nat.mod_add_div]
         _ = _ := by ring
  rw [show (2*n)%p = (2*(n%p))%p by rw [eqn,Nat.add_mul_mod_self_left]] at h
  rw [Nat.centralBinom_eq_two_mul_choose]
  by_cases hr : 2*(n%p)<p
  · rw [ite_eq_left hr,Nat.mod_eq_of_lt hr] at *
    have eh : (2*n)/p = 2*(n/p) := by
      rw [eqn,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hr,zero_add]
    simpa only [eh,Nat.centralBinom] using h
  · have hlt := Nat.mod_lt n hp.pos
    have hh : (2*(n%p))%p < n%p := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    rw [Nat.choose_eq_zero_of_lt hh,Nat.cast_zero,zero_mul] at h
    simpa only [ite_eq_right hr,zero_mul] using h

/-- **Central binomial coefficients from base-$p$ digits.** For prime $p$, the residue of
$\binom{2n}{n}$ is the product, over the base-$p$ digits $d$ of $n$, of $\binom{2d}{d}$
if $2d<p$ and zero otherwise. The empty product at $n=0$ is one.

Source: E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers and related sequences*](https://arxiv.org/abs/math/0407326v1),
§4, Theorem 4.4 and the carry criterion in Corollary 4.2, pp. 11–12. -/
public theorem central_binom_digit_product (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom : ZMod p) = ((p.digits n).map
      (fun d ↦ if 2*d < p then (d.centralBinom : ZMod p) else 0)).prod := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    rw [Nat.digits_def' hp.one_lt hn,List.map_cons,List.prod_cons,
      ← ih _ (Nat.div_lt_self hn hp.one_lt)]
    exact one_digit p n hp

/-- **When a prime divides a central binomial coefficient.** A prime $p$ divides
$\binom{2n}{n}$ exactly when the base-$p$ expansion of $n$ has a digit $d$ with $2d\ge p$.

Source: E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers and related sequences*](https://arxiv.org/abs/math/0407326v1),
§4, Corollary 4.2 and Theorem 4.4, pp. 11–12. -/
public theorem prime_dvd_central_binom_iff_digit (p n : ℕ) (hp : p.Prime) :
    p ∣ n.centralBinom ↔ ∃ d ∈ p.digits n, p ≤ 2*d := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff,central_binom_digit_product _ _ hp,
    List.prod_eq_zero_iff,List.mem_map]
  apply exists_congr; intro d
  apply and_congr_right; intro _
  by_cases h : 2*d < p
  · simp only [ite_eq_left h,not_le.mpr h,iff_false,ZMod.natCast_eq_zero_iff]
    intro hd
    have hdiv := Nat.choose_mul_factorial_mul_factorial (n := 2*d) (k := d) (by omega)
    exact (hp.dvd_factorial.mp (hdiv ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).not_gt h
  · simp [h,Nat.le_of_not_gt h]

/-- **Ternary residues of the central binomial coefficients.** The residue of $\binom{2n}{n}$
modulo $3$ is zero if the ternary expansion of $n$ contains a two; otherwise it is $(-1)^t$,
where $t$ counts its ones.

Source: E. Deutsch and B. E. Sagan, [*Congruences for Catalan and Motzkin numbers and related sequences*](https://arxiv.org/abs/math/0407326v1),
§4, Theorem 4.3, p. 11. -/
public theorem central_binom_mod_three_digits (n : ℕ) : (n.centralBinom : ZMod 3) =
    if 2 ∈ Nat.digits 3 n then 0 else (-1) ^ (Nat.digits 3 n).count 1 := by
  rw [central_binom_digit_product _ _ Nat.prime_three]
  generalize h : Nat.digits 3 n = L
  have hd : ∀ d ∈ L, d < 3 := h ▸ fun d h ↦ Nat.digits_lt_base (by decide) h
  clear h; induction L with
  | nil => simp
  | cons d L ih =>
    have hlt := hd d (by simp)
    have H := ih (fun j hj ↦ hd j (by simp [hj]))
    simp only [List.map_cons,List.prod_cons,H,List.mem_cons,List.count_cons]
    have h₁ : ((1 : ℕ).centralBinom : ZMod 3) = -1 := by decide
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl <;>
      by_cases ht : 2 ∈ L <;> simp [ht,h₁,pow_succ]

end MetaMathlibExt
