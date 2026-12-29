/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsSharp
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.IntervalCases

/-!
# Maximal distinct sum-free sets in groups of even order

For a product of an odd-order finite abelian group and $r ≥ 1$ nontrivial cyclic $2$-groups,
if $n/2^r$ exceeds an absolute threshold, the count is $2^{(1/4 + o(1))n}$ as the order $n$ grows.

## References

* [N. Hassler and A. Treglown, *Notes on Sum-Free Sets in Abelian Groups*
  (Theorem 4)][HasslerTreglown2026SumFree].
-/

namespace MetaMathlibExt.MaximalDistinctSumFreeEvenOrder

open Finset

private theorem zmod_two_torsion {a : ℕ} (ha : 1 ≤ a) {y : ZMod (2 ^ a)} (hy : y + y = 0) :
    y = 0 ∨ y = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
  have hpos : 0 < 2 ^ a := by positivity
  have : NeZero (2 ^ a) := ⟨hpos.ne'⟩
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hval : (y.val + y.val) % 2 ^ a = 0 := by
    rw [← ZMod.val_add, hy, ZMod.val_zero]
  have hlt := ZMod.val_lt y
  have hdvd : 2 ^ (a - 1) ∣ y.val := by
    have : 2 ^ a ∣ y.val + y.val := Nat.dvd_of_mod_eq_zero hval
    have h' : 2 * 2 ^ (a - 1) ∣ 2 * y.val := by rw [← h2a, two_mul]; exact this
    exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h'
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : c < 2 := by
    by_contra h
    push Not at h
    have : 2 ^ (a - 1) * 2 ≤ y.val := by rw [hc]; exact Nat.mul_le_mul_left _ h
    omega
  interval_cases c
  · left
    have : y.val = 0 := by rw [hc, mul_zero]
    exact (ZMod.val_eq_zero y).mp this
  · right
    rw [mul_one] at hc
    rw [← hc, ZMod.natCast_zmod_val]

private theorem card_two_torsion_le {r : ℕ} (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i) (K : Type)
    [AddCommGroup K] [Fintype K] [DecidableEq K] (hK : Odd (Fintype.card K)) :
    (univ.filter fun x : ((i : Fin r) → ZMod (2 ^ α i)) × K => x + x = 0).card ≤ 2 ^ r := by
  classical
  have hKz : ∀ k : K, k + k = 0 → k = 0 := by
    intro k hk
    have h1 : addOrderOf k ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact hk)
    have h2 : addOrderOf k ∣ Fintype.card K := addOrderOf_dvd_card
    have h3 : addOrderOf k ∣ Nat.gcd 2 (Fintype.card K) := Nat.dvd_gcd h1 h2
    have h4 : Nat.gcd 2 (Fintype.card K) = 1 := by
      rw [Nat.gcd_comm]; exact Nat.coprime_two_right.mpr hK
    rw [h4, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h3
    exact h3
  have hinj : Set.InjOn (fun x : ((i : Fin r) → ZMod (2 ^ α i)) × K => fun i => decide (x.1 i = 0))
      (univ.filter fun x : ((i : Fin r) → ZMod (2 ^ α i)) × K => x + x = 0 :
        Set (((i : Fin r) → ZMod (2 ^ α i)) × K)) := by
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    refine Prod.ext (funext fun i => ?_) ?_
    · have hxi : x.1 i + x.1 i = 0 := by have := congrArg (fun z => z.1 i) hx; simpa using this
      have hyi : y.1 i + y.1 i = 0 := by have := congrArg (fun z => z.1 i) hy; simpa using this
      have hdec := congrFun hxy i
      simp only [decide_eq_decide] at hdec
      rcases zmod_two_torsion (hα i) hxi with h1 | h1 <;>
        rcases zmod_two_torsion (hα i) hyi with h2 | h2
      · rw [h1, h2]
      · exfalso
        have := hdec.mp h1
        rw [h2] at this
        have hne : ((2 ^ (α i - 1) : ℕ) : ZMod (2 ^ α i)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have : 2 ^ α i ≤ 2 ^ (α i - 1) := Nat.le_of_dvd (by positivity) hd
          have : 2 ^ (α i - 1) < 2 ^ α i :=
            Nat.pow_lt_pow_right (by norm_num) (by have := hα i; omega)
          omega
        exact hne this
      · exfalso
        have := hdec.mpr h2
        rw [h1] at this
        have hne : ((2 ^ (α i - 1) : ℕ) : ZMod (2 ^ α i)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          have : 2 ^ α i ≤ 2 ^ (α i - 1) := Nat.le_of_dvd (by positivity) hd
          have : 2 ^ (α i - 1) < 2 ^ α i :=
            Nat.pow_lt_pow_right (by norm_num) (by have := hα i; omega)
          omega
        exact hne this
      · rw [h1, h2]
    · have hx2 : x.2 + x.2 = 0 := by have := congrArg Prod.snd hx; simpa using this
      have hy2 : y.2 + y.2 = 0 := by have := congrArg Prod.snd hy; simpa using this
      rw [hKz _ hx2, hKz _ hy2]
  calc _ ≤ (univ : Finset (Fin r → Bool)).card := card_le_card_of_injOn _ (fun _ _ => mem_coe.mpr
        (mem_univ _)) hinj
    _ = 2 ^ r := by simp

end MetaMathlibExt.MaximalDistinctSumFreeEvenOrder

namespace MetaMathlibExt

open Finset MaximalDistinctSumFreeEvenOrder

/-- **Maximal distinct sum-free sets in groups of even order.** Write $f^*_{\max}(G)$ for the
number of maximal distinct sum-free subsets of an abelian group $G$. There is a natural number
$C$ such that for every real $\varepsilon > 0$ there is $n_0$ with the following property. Let
$r \ge 1$, let $\alpha_1, \dots, \alpha_r \ge 1$, let $K$ be a finite abelian group of odd order,
and let $G = \mathbb{Z}_{2^{\alpha_1}} \oplus \dots \oplus \mathbb{Z}_{2^{\alpha_r}} \oplus K$
have order $n$. If $n \ge n_0$ and $n / 2^r \ge C$, then
$2^{(1/4 - \varepsilon) n} \le f^*_{\max}(G) \le 2^{(1/4 + \varepsilon) n}$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Theorem 4 (`integers-2026-A97-thm-4`). -/
public theorem maxDistinctSumFreeCount_even_order :
    ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (r : ℕ) (α : Fin r → ℕ) (K : Type)
      [AddCommGroup K] [Fintype K], 1 ≤ r → (∀ i, 1 ≤ α i) → Odd (Fintype.card K) →
      n₀ ≤ Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) →
      (C : ℝ) ≤ (Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) : ℝ) / 2 ^ r →
      (2 : ℝ) ^ ((1 / 4 - ε) * Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K)) ≤
          maxDistinctSumFreeCount (((i : Fin r) → ZMod (2 ^ α i)) × K) ∧
        (maxDistinctSumFreeCount (((i : Fin r) → ZMod (2 ^ α i)) × K) : ℝ) ≤
          (2 : ℝ) ^ ((1 / 4 + ε) * Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K)) := by
  refine ⟨4 * 10 ^ 18, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := upper_bound hε
  refine ⟨n₀ + ⌈1 / ε⌉₊, fun r α K _ _ hr hα hK hn hC => ?_⟩
  classical
  set n := Fintype.card (((i : Fin r) → ZMod (2 ^ α i)) × K) with hn_def
  let i₀ : Fin r := ⟨0, hr⟩
  have hdvd : 2 ∣ 2 ^ α i₀ := dvd_pow_self 2 (by have := hα i₀; omega)
  let ψ : (((i : Fin r) → ZMod (2 ^ α i)) × K) →+ ZMod 2 :=
    ((ZMod.castHom hdvd (ZMod 2)).toAddMonoidHom).comp
      ((Pi.evalAddMonoidHom (fun i => ZMod (2 ^ α i)) i₀).comp (AddMonoidHom.fst _ _))
  have hψ1 : ψ (Pi.single i₀ 1, 0) = 1 := by
    change (ZMod.castHom hdvd (ZMod 2)) ((Pi.single i₀ (1 : ZMod (2 ^ α i₀)) :
      (i : Fin r) → ZMod (2 ^ α i)) i₀) = 1
    rw [Pi.single_eq_same, map_one]
  have hψ : Function.Surjective ψ := by
    intro z
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl
    · exact ⟨0, map_zero ψ⟩
    · exact ⟨_, hψ1⟩
  have hnR : (1 : ℝ) / ε ≤ n := by
    have := Nat.le_ceil (1 / ε)
    have : ((n₀ + ⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  constructor
  · have hlow := two_rpow_le_of_index_two ψ hψ
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlow
    rw [div_le_iff₀ hε] at hnR
    nlinarith
  · have h2 : 2 ∣ n := by
      have hc := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv
      have hd := AddSubgroup.card_quotient_dvd_card ψ.ker
      rwa [hc, Nat.card_zmod, Nat.card_eq_fintype_card] at hd
    have htor := card_two_torsion_le α hα K hK
    have hCn : 4 * 10 ^ 18 * 2 ^ r ≤ n := by
      have h2r : (0 : ℝ) < 2 ^ r := by positivity
      rw [le_div_iff₀ h2r] at hC
      exact_mod_cast hC
    refine hn₀ _ (by omega) h2 ?_
    calc _ ≤ 4 * 10 ^ 18 * 2 ^ r := Nat.mul_le_mul_left _ (by convert htor using 2)
      _ ≤ n := hCn

end MetaMathlibExt
