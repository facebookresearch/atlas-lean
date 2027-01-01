/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BalancingRepdigit
import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatThreeRepdigits
import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumConcatTwoRepdigits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balancing numbers that are differences of two repdigits

The signed decimal estimate bounds the index unless a congruence holds modulo $2^{200}$.
We exclude that congruence for the possible differences of two digits. For the remaining
indices, eleven decimal places suffice to rule out every term after $B_3$.
-/

namespace MetaMathlibExt

open balancingNum_concatThreeRepdigits

namespace balancingNum_repdigitDiff

/-- Test all possible digits of the larger repdigit. Its digit and the units digit
of `9 * x` determine the other digit. Both lengths can be capped at eleven. -/
private def excludes (x : ℤ) : Bool :=
  (List.range 10).all fun d =>
    let a := (9 * x + d) % 10
    d == 0 || a == 0 ||
      (List.range 11).all fun j =>
        let y := 9 * x + d + a * (10 ^ (j + 1) - 1)
        y % 10 ^ (j + 1) != 0 ||
          (List.range 11).all fun i => y % 10 ^ 11 != d * (10 : ℤ) ^ (i + 1) % 10 ^ 11

private def check : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => true
  | n + 1, x, y => excludes x && check n y (6 * y - x)

private theorem checked : check 500 204 1189 = true := by decide +kernel

private lemma truncate (m : ℕ) : (10 : ℤ) ^ m ≡ 10 ^ min m 11 [ZMOD 10 ^ 11] := by
  rcases le_total m 11 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (pow_dvd_pow (10 : ℤ) h).modEq_zero_int.trans (dvd_refl _).zero_modEq_int

private theorem excludes_false {x : ℤ} {d a m v : ℕ}
    (hd : 1 ≤ d) (hd' : d ≤ 9) (ha : 1 ≤ a) (ha' : a ≤ 9) (hv : 1 ≤ v) (hvm : v ≤ m)
    (h : 9 * x + d + a * ((10 : ℤ) ^ v - 1) = d * (10 : ℤ) ^ m)
    (hx : excludes x = true) : False := by
  have hten : (10 : ℤ) ^ v ∣ 9 * x + d - a := by
    have hdiv := dvd_mul_of_dvd_right (pow_dvd_pow (10 : ℤ) hvm) (d : ℤ)
    rw [← h] at hdiv
    convert dvd_sub hdiv (dvd_mul_left ((10 : ℤ) ^ v) (a : ℤ)) using 1
    ring
  have hdigit : (9 * x + d) % 10 = a := by
    have hcong := Int.modEq_iff_dvd.mpr ((dvd_pow_self (10 : ℤ) (by omega : v ≠ 0)).trans hten)
    exact hcong.symm.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
  have hcap : 9 * x + d + a * ((10 : ℤ) ^ min v 11 - 1) ≡
      d * (10 : ℤ) ^ min m 11 [ZMOD 10 ^ 11] := by
    calc
      _ ≡ 9 * x + d + a * ((10 : ℤ) ^ v - 1) [ZMOD 10 ^ 11] :=
        (((truncate v).symm.sub_right 1).mul_left a).add_left _
      _ = _ := h
      _ ≡ _ [ZMOD 10 ^ 11] := (truncate m).mul_left d
  have hzero : (9 * x + d + a * ((10 : ℤ) ^ min v 11 - 1)) % 10 ^ min v 11 = 0 := by
    have hdiv : (10 : ℤ) ^ min v 11 ∣ d * (10 : ℤ) ^ min m 11 :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_zero_iff_dvd.mp
      ((hcap.of_dvd (pow_dvd_pow _ (min_le_right _ _))).trans hdiv.modEq_zero_int))
  simp only [excludes, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne] at hx
  have hs := hx d (by omega)
  rw [hdigit] at hs
  have ht := hs.resolve_left (by omega)
  have hj := ht (min v 11 - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ min v 11)] at hj
  have hi := (hj.resolve_left (not_not.mpr hzero)) (min m 11 - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ min m 11)] at hi
  exact hi hcap.eq

private theorem of_check :
    ∀ n k, check n (balancingNum k) (balancingNum (k + 1)) = true →
      ∀ j, k ≤ j → j < k + n → excludes (balancingNum j) = true
  | 0, k, _, j, hj, hj' => by omega
  | n + 1, k, h, j, hj, hj' => by
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact h.1
    · exact of_check n (k + 1) h.2 j hlt (by omega)

/-- Indices solving $9B_r \equiv c$ modulo $2^{200}$ for $1 \le c \le 8$. -/
private def residueIndex : ℕ → ℕ
  | 1 => 302570740092689538474014501821082687390627549768573116550137
  | 2 => 527181731887704300495430305299566282734345092571245053447974
  | 3 => 247935509414868648965036345091490622690143715269521557081547
  | 4 => 868402673684193731468825117426416714329378227875531796309900
  | 5 => 1493021542753492108801773731392399369221567742606570983641405
  | 6 => 1528275119595054635573828994388401089977067111411975875308146
  | 7 => 15097292837890630805093419065461980731513889681696036616719
  | 8 => 1514719382577071757572987787736101788298132300467223347865880
  | _ => 0

private theorem residueIndex_spec : ∀ c : Fin 9, 1 ≤ c.val →
    9 * (bcMod (2 ^ 200) 200 (residueIndex c.val)).1 ≡ (c.val : ℤ) [ZMOD 2 ^ 200] ∧
      2 ^ 160 ≤ residueIndex c.val ∧ residueIndex c.val < 2 ^ 200 := by
  decide +kernel

private theorem not_dvd_pos {k c : ℕ} (hk : k < 2 ^ 160) (hc : 1 ≤ c) (hc' : c ≤ 8)
    (hdiv : (2 : ℤ) ^ 200 ∣ 9 * balancingNum k - c) : False := by
  obtain ⟨hr, hlo, hhi⟩ := residueIndex_spec ⟨c, by omega⟩ hc
  have hb := (bcMod_spec (2 ^ 200) 200 (residueIndex c) hhi).1
  have he : 9 * balancingNum k ≡ 9 * balancingNum (residueIndex c) [ZMOD 2 ^ 200] :=
    (Int.modEq_iff_dvd.mpr hdiv).symm.trans (hr.symm.trans (hb.mul_left 9))
  have he' := Int.ModEq.cancel_left_div_gcd (by positivity) he
  rw [show Int.gcd ((2 : ℤ) ^ 200) 9 = 1 by decide +kernel, Nat.cast_one, Int.ediv_one] at he'
  have hinj := inj_mod 200 k (residueIndex c) he'
  unfold Nat.ModEq at hinj
  have hk' : k < 2 ^ 200 := hk.trans (by norm_num)
  rw [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hhi] at hinj
  exact (hk.trans_le hlo).ne hinj

private theorem index_le {k d a m v : ℕ} (hk : 2 ≤ k)
    (hd : 1 ≤ d) (hd' : d ≤ 9) (ha : 1 ≤ a) (ha' : a ≤ 9) (hv : 1 ≤ v) (hvm : v ≤ m)
    (hB : balancingNum k < (10 : ℤ) ^ m)
    (h : 9 * balancingNum k + d + a * ((10 : ℤ) ^ v - 1) = d * (10 : ℤ) ^ m) :
    k ≤ 503 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hvm
  obtain ⟨hbound, hsmall⟩ := balancingNum_index_bound_of_decimal
    (b := -(a : ℤ)) (c := (a : ℤ) - d) (by omega : 1 ≤ k) hd hd' hv
    (by omega) (by omega) hB (by linear_combination h)
  refine hsmall.resolve_right fun hdiv => ?_
  rcases le_or_gt a d with hle | hlt
  · apply caseA k (d - a) (by omega) (by omega) (hbound.trans (by norm_num))
    rwa [show 9 * balancingNum k + ((d - a : ℕ) : ℤ) =
      9 * balancingNum k - ((a : ℤ) - d) by omega]
  · apply not_dvd_pos (c := a - d) hbound (by omega) (by omega)
    rwa [Nat.cast_sub hlt.le]

end balancingNum_repdigitDiff

open balancingNum_repdigitDiff in
/-- **Balancing numbers that are differences of two repdigits.** Let $k \ge 2$ be a natural
number. If the balancing number $B_k$ is a difference of two repdigits, then $B_k = 6$ or
$B_k = 35$.

The hypothesis $k \ge 2$ excludes $B_0 = 0 = 1 - 1$ and $B_1 = 1 = 2 - 1$, which are also
differences of two repdigits.

Source: Mohapatra, Bhoi and Panda, *Balancing and Lucas-Balancing Numbers as the Difference of Two
Repdigits*, INTEGERS 25 (2025), Article A15, Theorem 2 (`integers-2025-A15-thm-2`). -/
public theorem balancingNum_repdigitDiff (k : ℕ) (hk : 2 ≤ k)
    (h : IsRepdigitDiff (balancingNum k).toNat) :
    balancingNum k = 6 ∨ balancingNum k = 35 := by
  obtain ⟨A, B, ⟨d, m, hd, hd', _, hA⟩, ⟨a, v, ha, ha', hv, hB⟩, hAB⟩ := h
  have hp (i : ℕ) : 1 ≤ (10 : ℕ) ^ i := Nat.one_le_pow _ _ (by decide)
  have hA' := Nat.mul_le_mul_right (10 ^ m - 1) hd'
  have hB' := Nat.mul_le_mul_right (10 ^ v - 1) ha
  have hvm : v ≤ m := by
    by_contra! hlt
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (show m + 1 ≤ v by omega)
    rw [pow_succ] at hpow
    have := hp m
    omega
  have hsize : balancingNum k < (10 : ℤ) ^ m := by
    have hlt : (balancingNum k).toNat < 10 ^ m := by have := hp m; omega
    have hcast : ((balancingNum k).toNat : ℤ) < 10 ^ m := by exact_mod_cast hlt
    exact (Int.self_le_toNat _).trans_lt hcast
  have heq : 9 * balancingNum k + d + a * ((10 : ℤ) ^ v - 1) = d * (10 : ℤ) ^ m := by
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) hA
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) hB
    have h₃ := congrArg (Nat.cast : ℕ → ℤ) hAB
    push_cast [Nat.cast_sub (hp m), Nat.cast_sub (hp v),
      Int.toNat_of_nonneg (balancingNum_nonneg k)] at h₁ h₂ h₃
    linear_combination h₁ - h₂ - 9 * h₃
  have hbound := index_le hk hd hd' ha ha' hv hvm hsize heq
  rcases show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with rfl | rfl | hk'
  · exact Or.inl balancingNum_two
  · exact Or.inr balancingNum_three
  · exact (excludes_false hd hd' ha ha' hv hvm heq
      (of_check 500 4 checked k hk' (by omega))).elim

end MetaMathlibExt
