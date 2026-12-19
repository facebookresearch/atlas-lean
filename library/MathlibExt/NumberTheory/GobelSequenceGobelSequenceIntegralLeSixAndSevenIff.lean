/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelSequence
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrality of the early terms of $(k, l)$-Göbel sequences

For natural numbers $k, l \ge 2$, the values $g_{k,l}(n)$ of the $(k, l)$-Göbel
sequence are integers for $1 \le n \le 6$, and $g_{k,l}(7)$ is not an integer if
and only if $k \equiv 2 \pmod 6$ and $l \equiv 3 \pmod 7$.

Each step clears the recurrence denominators into exact integer equations, then
reduces the required divisibility to a finite residue check: congruences
propagate through division by units and through guarded lifts, powers use a
uniform periodicity lemma, and the remaining cases are closed by `decide`.

## Main statements

* `MetaMathlibExt.gobelSequence_integral_le_six_and_seven_iff`: integrality for
  $1 \le n \le 6$ and the characterization at $n = 7$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 2 (`jis-2024-24.8.1-thm-2`).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem pow_period_generic (m T thr : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop)
    (hvan : ∀ c : ℕ, c < m → P c → ∀ e : ℕ, thr ≤ e → c ^ e ≡ 0 [MOD m])
    (hper : ∀ c : ℕ, c < m → ¬ P c → c ^ T ≡ 1 [MOD m])
    (a a' e e' : ℕ) (hbase : a ≡ a' [MOD m])
    (he : thr ≤ e) (he' : thr ≤ e') (hexp : e ≡ e' [MOD T]) :
    a ^ e ≡ a' ^ e' [MOD m] := by
  have hm0 : 0 < m := hm
  have hcm : a % m = a' % m := hbase
  have hbase' : a ≡ a % m [MOD m] := (Nat.mod_modEq a m).symm
  have hbase'' : a % m ≡ a' [MOD m] := by
    have h1 : a % m ≡ a' % m [MOD m] := by rw [hcm]
    exact h1.trans (Nat.mod_modEq a' m)
  have hpow1 : a ^ e ≡ (a % m) ^ e [MOD m] := hbase'.pow e
  have hpow2 : (a % m) ^ e' ≡ a' ^ e' [MOD m] := hbase''.pow e'
  have hcmid : (a % m) ^ e ≡ (a % m) ^ e' [MOD m] := by
    rcases Classical.em (P (a % m)) with hc | hc
    · exact (hvan _ (Nat.mod_lt _ hm0) hc _ he).trans
        ((hvan _ (Nat.mod_lt _ hm0) hc _ he').symm)
    · have hlt : a % m < m := Nat.mod_lt _ hm0
      have hper' := hper _ hlt hc
      have hexp' : e % T = e' % T := hexp
      have step : ∀ f : ℕ, (a % m) ^ f ≡ (a % m) ^ (f % T) [MOD m] := by
        intro f
        have heq : f = T * (f / T) + f % T := (Nat.div_add_mod f T).symm
        conv_lhs => rw [heq]
        rw [pow_add, pow_mul]
        have h1 : ((a % m) ^ T) ^ (f / T) ≡ 1 ^ (f / T) [MOD m] := hper'.pow (f / T)
        rw [one_pow] at h1
        have h2 := h1.mul_right ((a % m) ^ (f % T))
        rwa [one_mul] at h2
      refine (step e).trans ?_
      rw [hexp']
      exact (step e').symm
  exact hpow1.trans (hcmid.trans hpow2)

private theorem vanish_zero (m c e : ℕ) (hc : c = 0) (he : 1 ≤ e) :
    c ^ e ≡ 0 [MOD m] := by
  subst hc
  rw [Nat.zero_pow he]

private theorem vanish_prime_pow (p s c e : ℕ) (hdiv : p ∣ c) (he : s ≤ e) :
    c ^ e ≡ 0 [MOD p ^ s] := by
  obtain ⟨d, rfl⟩ := hdiv
  rw [Nat.modEq_zero_iff_dvd, mul_pow]
  exact (pow_dvd_pow _ he).mul_right _

private theorem per3 : ∀ c : ℕ, c < 3 → c ≠ 0 → c ^ 2 ≡ 1 [MOD 3] := by decide
private theorem per4 : ∀ c : ℕ, c < 4 → ¬ 2 ∣ c → c ^ 2 ≡ 1 [MOD 4] := by decide
private theorem per5 : ∀ c : ℕ, c < 5 → c ≠ 0 → c ^ 4 ≡ 1 [MOD 5] := by decide
private theorem per7 : ∀ c : ℕ, c < 7 → c ≠ 0 → c ^ 6 ≡ 1 [MOD 7] := by decide
private theorem per8 : ∀ c : ℕ, c < 8 → ¬ 2 ∣ c → c ^ 2 ≡ 1 [MOD 8] := by decide
private theorem per9 : ∀ c : ℕ, c < 9 → ¬ 3 ∣ c → c ^ 6 ≡ 1 [MOD 9] := by decide
private theorem per16 : ∀ c : ℕ, c < 16 → ¬ 2 ∣ c → c ^ 4 ≡ 1 [MOD 16] := by decide


private theorem unit_div_congr (D m c g X X' : ℕ) (hD : D * g = X)
    (hinv : c * D ≡ 1 [MOD m]) (hX : X ≡ X' [MOD m]) : g ≡ c * X' [MOD m] := by
  have h1 : D * g ≡ X' [MOD m] := hD ▸ hX
  have h2 := h1.mul_left c
  rw [← mul_assoc] at h2
  have h3 : (c * D) * g ≡ 1 * g [MOD m] := hinv.mul_right g
  rw [one_mul] at h3
  exact h3.symm.trans h2

private theorem lift_div_congr (D m g X X' : ℕ) (hD : 1 ≤ D)
    (hDeq : D * g = X) (hX : X ≡ X' [MOD m * D]) (hdiv : D ∣ X') :
    g ≡ X' / D [MOD m] := by
  have hD0 : 0 < D := hD
  obtain ⟨q, hq⟩ := hdiv
  have h1 : D * g ≡ D * q [MOD m * D] := by rw [hDeq, ← hq]; exact hX
  have h2 : g ≡ q [MOD m] := Nat.ModEq.mul_left_cancel' hD0.ne' (by rwa [mul_comm D m])
  have hqD : X' / D = q := by
    rw [hq, Nat.mul_div_cancel_left _ hD0]
  rw [hqD]
  exact h2


private theorem pow3 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 3])
    (he : 1 ≤ e) (he' : 1 ≤ e') (hexp : e ≡ e' [MOD 2]) :
    a ^ e ≡ a' ^ e' [MOD 3] :=
  pow_period_generic 3 2 1 (by decide) (· = 0)
    (fun c _ hc e he => vanish_zero 3 c e hc he)
    (fun c hlt hne => per3 c hlt hne)
    a a' e e' hbase he he' hexp

private def d3Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let g₂ := (2 * (l₀ * (1 + l₀ ^ e₀))) % 3
  (g₂ * (2 + g₂ ^ e₀)) % 3

private theorem d3_check : ∀ k₀ ∈ Finset.Icc 2 3, ∀ l₀ ∈ Finset.Icc 0 2,
    d3Rep k₀ l₀ = 0 := by decide

private theorem d3 (k l z₂ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1))) :
    3 ∣ z₂ * (2 + z₂ ^ (k - 1)) := by
  set k₀ : ℕ := k % 2 + 2 with hk₀
  set l₀ : ℕ := l % 3 with hl₀
  have hk0mem : k₀ ∈ Finset.Icc 2 3 := by
    rw [hk₀]
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have h2lt : k % 2 < 2 := Nat.mod_lt k (by decide)
    omega
  have hl0mem : l₀ ∈ Finset.Icc 0 2 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h3lt : l % 3 < 3 := Nat.mod_lt l (by decide)
    omega
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 2] := by
    rw [hk₀]
    change (k - 1) % 2 = (k % 2 + 2 - 1) % 2
    omega
  have hl : l ≡ l₀ [MOD 3] := by rw [hl₀]; exact (Nat.mod_modEq l 3).symm
  have hpow : l ^ (k - 1) ≡ l₀ ^ (k₀ - 1) [MOD 3] :=
    pow3 l l₀ (k - 1) (k₀ - 1) hl he1 he0 hexp
  have hY : 2 * z₂ ≡ l₀ * (1 + l₀ ^ (k₀ - 1)) [MOD 3] := by
    rw [h2]
    exact hl.mul ((Nat.ModEq.refl 1).add hpow)
  have hg₂ : z₂ ≡ (2 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 3 [MOD 3] := by
    have h := unit_div_congr 2 3 2 z₂ _ _ rfl (by decide) hY
    exact h.trans (Nat.mod_modEq _ 3).symm
  have hE : z₂ * (2 + z₂ ^ (k - 1)) ≡ d3Rep k₀ l₀ [MOD 3] := by
    have hpow2 : z₂ ^ (k - 1) ≡ ((2 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 3) ^ (k₀ - 1)
        [MOD 3] := pow3 _ _ _ _ hg₂ he1 he0 hexp
    have hmul := hg₂.mul ((Nat.ModEq.refl 2).add hpow2)
    have hfold : ((2 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 3) *
        (2 + (((2 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 3) ^ (k₀ - 1))) % 3
        = d3Rep k₀ l₀ := rfl
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 3).symm
  have hcheck := d3_check k₀ hk0mem l₀ hl0mem
  have hmod : (z₂ * (2 + z₂ ^ (k - 1))) % 3 = 0 := by
    have hEq : (z₂ * (2 + z₂ ^ (k - 1))) % 3 = (d3Rep k₀ l₀) % 3 := hE
    rw [hEq, hcheck]
  exact Nat.dvd_of_mod_eq_zero hmod


private theorem pow4 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 4])
    (he : 2 ≤ e) (he' : 2 ≤ e') (hexp : e ≡ e' [MOD 2]) :
    a ^ e ≡ a' ^ e' [MOD 4] :=
  pow_period_generic 4 2 2 (by decide) (2 ∣ ·)
    (fun c _ hc e he => vanish_prime_pow 2 2 c e hc he)
    (fun c hlt hne => per4 c hlt hne)
    a a' e e' hbase he he' hexp

private theorem pow8 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 8])
    (he : 3 ≤ e) (he' : 3 ≤ e') (hexp : e ≡ e' [MOD 2]) :
    a ^ e ≡ a' ^ e' [MOD 8] :=
  pow_period_generic 8 2 3 (by decide) (2 ∣ ·)
    (fun c _ hc e he => vanish_prime_pow 2 3 c e hc he)
    (fun c hlt hne => per8 c hlt hne)
    a a' e e' hbase he he' hexp

private def d4Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let Y := l₀ * (1 + l₀ ^ e₀)
  let g₂ := (Y / 2) % 4
  let g₃ := (3 * (g₂ * (2 + g₂ ^ e₀))) % 4
  (g₃ * (3 + g₃ ^ e₀)) % 4

private theorem d4_check : ∀ k₀ ∈ Finset.Icc 2 5, ∀ l₀ ∈ Finset.Icc 0 7,
    2 ∣ l₀ * (1 + l₀ ^ (k₀ - 1)) → d4Rep k₀ l₀ = 0 := by decide

private theorem d4_core (k l z₂ z₃ k₀ l₀ : ℕ)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (hk0mem : k₀ ∈ Finset.Icc 2 5) (hl0mem : l₀ ∈ Finset.Icc 0 7)
    (hl8 : l ≡ l₀ [MOD 8])
    (hpow8 : ∀ b b' : ℕ, b ≡ b' [MOD 8] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 8])
    (hpow4 : ∀ b b' : ℕ, b ≡ b' [MOD 4] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 4]) :
    4 ∣ z₃ * (3 + z₃ ^ (k - 1)) := by
  set Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1)) with hYdef
  set g₂ : ℕ := (Y / 2) % 4 with hg₂def
  set g₃ : ℕ := (3 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 4 with hg₃def
  have hY8 : 2 * z₂ ≡ Y [MOD 8] := by
    rw [h2, hYdef]
    exact hl8.mul ((Nat.ModEq.refl 1).add (hpow8 l l₀ hl8))
  have hguard : 2 ∣ Y := by
    have h82 : (2 * z₂) ≡ Y [MOD 2] := Nat.ModEq.of_dvd (by decide) hY8
    have h82e : (2 * z₂) % 2 = Y % 2 := h82
    have hz : Y % 2 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hz
  have hg₂ : z₂ ≡ g₂ [MOD 4] := by
    have h := lift_div_congr 2 4 z₂ (2 * z₂) Y (by decide) rfl hY8 hguard
    rw [hg₂def]
    exact h.trans (Nat.mod_modEq _ 4).symm
  have hX₂ : z₂ * (2 + z₂ ^ (k - 1)) ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 4] :=
    hg₂.mul ((Nat.ModEq.refl 2).add (hpow4 z₂ g₂ hg₂))
  have hg₃ : z₃ ≡ g₃ [MOD 4] := by
    have hX₂' : 3 * z₃ ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 4] := by
      rw [h3]
      exact hX₂
    have h := unit_div_congr 3 4 3 z₃ _ _ rfl (by decide) hX₂'
    rw [hg₃def]
    exact h.trans (Nat.mod_modEq _ 4).symm
  have hE : z₃ * (3 + z₃ ^ (k - 1)) ≡ d4Rep k₀ l₀ [MOD 4] := by
    have hmul := hg₃.mul ((Nat.ModEq.refl 3).add (hpow4 z₃ g₃ hg₃))
    have hfold : (g₃ * (3 + g₃ ^ (k₀ - 1))) % 4 = d4Rep k₀ l₀ := rfl
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 4).symm
  have hguard' : 2 ∣ l₀ * (1 + l₀ ^ (k₀ - 1)) := by
    rw [← hYdef]
    exact hguard
  have hcheck := d4_check k₀ hk0mem l₀ hl0mem hguard'
  have hmod : (z₃ * (3 + z₃ ^ (k - 1))) % 4 = 0 := by
    have hEq : (z₃ * (3 + z₃ ^ (k - 1))) % 4 = (d4Rep k₀ l₀) % 4 := hE
    rw [hEq, hcheck]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem d4 (k l z₂ z₃ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1))) :
    4 ∣ z₃ * (3 + z₃ ^ (k - 1)) := by
  set l₀ : ℕ := l % 8 with hl₀
  have hl0mem : l₀ ∈ Finset.Icc 0 7 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h8lt : l % 8 < 8 := Nat.mod_lt l (by decide)
    omega
  have hl8 : l ≡ l₀ [MOD 8] := by rw [hl₀]; exact (Nat.mod_modEq l 8).symm
  by_cases hk4 : 4 ≤ k
  · set k₀ : ℕ := k % 2 + 4 with hk₀
    have hk0mem : k₀ ∈ Finset.Icc 2 5 := by
      rw [hk₀]
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h2lt : k % 2 < 2 := Nat.mod_lt k (by decide)
      omega
    have he : 3 ≤ k - 1 := by omega
    have he0 : 3 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp : k - 1 ≡ k₀ - 1 [MOD 2] := by
      rw [hk₀]
      change (k - 1) % 2 = (k % 2 + 4 - 1) % 2
      omega
    refine d4_core k l z₂ z₃ k₀ l₀ h2 h3 hk0mem hl0mem hl8 ?_ ?_
    · intro b b' h
      exact pow8 b b' (k - 1) (k₀ - 1) h he he0 hexp
    · intro b b' h
      exact pow4 b b' (k - 1) (k₀ - 1) h (by omega) (by omega) hexp
  · rw [not_le] at hk4
    have hk0mem : k ∈ Finset.Icc 2 5 := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    refine d4_core k l z₂ z₃ k l₀ h2 h3 hk0mem hl0mem hl8 ?_ ?_
    · intro b b' h
      exact h.pow (k - 1)
    · intro b b' h
      exact h.pow (k - 1)


private theorem pow5 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 5])
    (he : 1 ≤ e) (he' : 1 ≤ e') (hexp : e ≡ e' [MOD 4]) :
    a ^ e ≡ a' ^ e' [MOD 5] :=
  pow_period_generic 5 4 1 (by decide) (· = 0)
    (fun c _ hc e he => vanish_zero 5 c e hc he)
    (fun c hlt hne => per5 c hlt hne)
    a a' e e' hbase he he' hexp

private def d5Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let g₂ := (3 * (l₀ * (1 + l₀ ^ e₀))) % 5
  let g₃ := (2 * (g₂ * (2 + g₂ ^ e₀))) % 5
  let g₄ := (4 * (g₃ * (3 + g₃ ^ e₀))) % 5
  (g₄ * (4 + g₄ ^ e₀)) % 5

private theorem d5_check : ∀ k₀ ∈ Finset.Icc 4 7, ∀ l₀ ∈ Finset.Icc 0 4,
    d5Rep k₀ l₀ = 0 := by decide

private theorem d5 (k l z₂ z₃ z₄ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1))) :
    5 ∣ z₄ * (4 + z₄ ^ (k - 1)) := by
  set k₀ : ℕ := k % 4 + 4 with hk₀
  set l₀ : ℕ := l % 5 with hl₀
  set g₂ : ℕ := (3 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 5 with hg₂def
  set g₃ : ℕ := (2 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 5 with hg₃def
  set g₄ : ℕ := (4 * (g₃ * (3 + g₃ ^ (k₀ - 1)))) % 5 with hg₄def
  have hk0mem : k₀ ∈ Finset.Icc 4 7 := by
    rw [hk₀]
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have h4lt : k % 4 < 4 := Nat.mod_lt k (by decide)
    omega
  have hl0mem : l₀ ∈ Finset.Icc 0 4 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h5lt : l % 5 < 5 := Nat.mod_lt l (by decide)
    omega
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 4] := by
    rw [hk₀]
    change (k - 1) % 4 = (k % 4 + 4 - 1) % 4
    omega
  have hl : l ≡ l₀ [MOD 5] := by rw [hl₀]; exact (Nat.mod_modEq l 5).symm
  have hY : 2 * z₂ ≡ l₀ * (1 + l₀ ^ (k₀ - 1)) [MOD 5] := by
    rw [h2]
    exact hl.mul ((Nat.ModEq.refl 1).add (pow5 l l₀ (k - 1) (k₀ - 1) hl he1 he0 hexp))
  have hg₂ : z₂ ≡ g₂ [MOD 5] := by
    have h := unit_div_congr 2 5 3 z₂ _ _ rfl (by decide) hY
    rw [hg₂def]
    exact h.trans (Nat.mod_modEq _ 5).symm
  have hX₂ : z₂ * (2 + z₂ ^ (k - 1)) ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 5] :=
    hg₂.mul ((Nat.ModEq.refl 2).add (pow5 z₂ g₂ (k - 1) (k₀ - 1) hg₂ he1 he0 hexp))
  have hg₃ : z₃ ≡ g₃ [MOD 5] := by
    have hX₂' : 3 * z₃ ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 5] := by
      rw [h3]
      exact hX₂
    have h := unit_div_congr 3 5 2 z₃ _ _ rfl (by decide) hX₂'
    rw [hg₃def]
    exact h.trans (Nat.mod_modEq _ 5).symm
  have hX₃ : z₃ * (3 + z₃ ^ (k - 1)) ≡ g₃ * (3 + g₃ ^ (k₀ - 1)) [MOD 5] :=
    hg₃.mul ((Nat.ModEq.refl 3).add (pow5 z₃ g₃ (k - 1) (k₀ - 1) hg₃ he1 he0 hexp))
  have hg₄ : z₄ ≡ g₄ [MOD 5] := by
    have hX₃' : 4 * z₄ ≡ g₃ * (3 + g₃ ^ (k₀ - 1)) [MOD 5] := by
      rw [h4]
      exact hX₃
    have h := unit_div_congr 4 5 4 z₄ _ _ rfl (by decide) hX₃'
    rw [hg₄def]
    exact h.trans (Nat.mod_modEq _ 5).symm
  have hE : z₄ * (4 + z₄ ^ (k - 1)) ≡ d5Rep k₀ l₀ [MOD 5] := by
    have hmul := hg₄.mul ((Nat.ModEq.refl 4).add
      (pow5 z₄ g₄ (k - 1) (k₀ - 1) hg₄ he1 he0 hexp))
    have hfold : (g₄ * (4 + g₄ ^ (k₀ - 1))) % 5 = d5Rep k₀ l₀ := rfl
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 5).symm
  have hcheck := d5_check k₀ hk0mem l₀ hl0mem
  have hmod : (z₄ * (4 + z₄ ^ (k - 1))) % 5 = 0 := by
    have hEq : (z₄ * (4 + z₄ ^ (k - 1))) % 5 = (d5Rep k₀ l₀) % 5 := hE
    rw [hEq, hcheck]
  exact Nat.dvd_of_mod_eq_zero hmod


private theorem per2 : ∀ c : ℕ, c < 2 → c ≠ 0 → c ^ 1 ≡ 1 [MOD 2] := by decide

private theorem pow2 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 2])
    (he : 1 ≤ e) (he' : 1 ≤ e') (hexp : e ≡ e' [MOD 1]) :
    a ^ e ≡ a' ^ e' [MOD 2] :=
  pow_period_generic 2 1 1 (by decide) (· = 0)
    (fun c _ hc e he => vanish_zero 2 c e hc he)
    (fun c hlt hne => per2 c hlt hne)
    a a' e e' hbase he he' hexp

private theorem pow16 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 16])
    (he : 4 ≤ e) (he' : 4 ≤ e') (hexp : e ≡ e' [MOD 4]) :
    a ^ e ≡ a' ^ e' [MOD 16] :=
  pow_period_generic 16 4 4 (by decide) (2 ∣ ·)
    (fun c _ hc e he => vanish_prime_pow 2 4 c e hc he)
    (fun c hlt hne => per16 c hlt hne)
    a a' e e' hbase he he' hexp

private def d6m2Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let Y := l₀ * (1 + l₀ ^ e₀)
  let g₂ := (Y / 2) % 8
  let g₃ := (3 * (g₂ * (2 + g₂ ^ e₀))) % 8
  let X₄ := g₃ * (3 + g₃ ^ e₀)
  let g₄ := (X₄ / 4) % 2
  let g₅ := (g₄ * (4 + g₄ ^ e₀)) % 2
  (g₅ * (5 + g₅ ^ e₀)) % 2

private def d6m2X₄ (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let Y := l₀ * (1 + l₀ ^ e₀)
  let g₂ := (Y / 2) % 8
  let g₃ := (3 * (g₂ * (2 + g₂ ^ e₀))) % 8
  g₃ * (3 + g₃ ^ e₀)

private theorem d6m2_check : ∀ k₀ ∈ Finset.Icc 2 11, ∀ l₀ ∈ Finset.Icc 0 15,
    2 ∣ l₀ * (1 + l₀ ^ (k₀ - 1)) → 4 ∣ d6m2X₄ k₀ l₀ → d6m2Rep k₀ l₀ = 0 := by decide

private theorem d6m2_core (k l z₂ z₃ z₄ z₅ k₀ l₀ : ℕ)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1)))
    (hk0mem : k₀ ∈ Finset.Icc 2 11) (hl0mem : l₀ ∈ Finset.Icc 0 15)
    (hl16 : l ≡ l₀ [MOD 16])
    (hpow16 : ∀ b b' : ℕ, b ≡ b' [MOD 16] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 16])
    (hpow8 : ∀ b b' : ℕ, b ≡ b' [MOD 8] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 8])
    (hpow2 : ∀ b b' : ℕ, b ≡ b' [MOD 2] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 2]) :
    2 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  set Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1)) with hYdef
  set g₂ : ℕ := (Y / 2) % 8 with hg₂def
  set g₃ : ℕ := (3 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 8 with hg₃def
  set X₄ : ℕ := g₃ * (3 + g₃ ^ (k₀ - 1)) with hX₄def
  set g₄ : ℕ := (X₄ / 4) % 2 with hg₄def
  set g₅ : ℕ := (g₄ * (4 + g₄ ^ (k₀ - 1))) % 2 with hg₅def
  have hY16 : 2 * z₂ ≡ Y [MOD 16] := by
    rw [h2, hYdef]
    exact hl16.mul ((Nat.ModEq.refl 1).add (hpow16 l l₀ hl16))
  have hguard1 : 2 ∣ Y := by
    have h162 : (2 * z₂) ≡ Y [MOD 2] := Nat.ModEq.of_dvd (by decide) hY16
    have h162e : (2 * z₂) % 2 = Y % 2 := h162
    have hz : Y % 2 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hz
  have hg₂ : z₂ ≡ g₂ [MOD 8] := by
    have h := lift_div_congr 2 8 z₂ (2 * z₂) Y (by decide) rfl hY16 hguard1
    rw [hg₂def]
    exact h.trans (Nat.mod_modEq _ 8).symm
  have hX₂ : z₂ * (2 + z₂ ^ (k - 1)) ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 8] :=
    hg₂.mul ((Nat.ModEq.refl 2).add (hpow8 z₂ g₂ hg₂))
  have hg₃ : z₃ ≡ g₃ [MOD 8] := by
    have hX₂' : 3 * z₃ ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 8] := by
      rw [h3]
      exact hX₂
    have h := unit_div_congr 3 8 3 z₃ _ _ rfl (by decide) hX₂'
    rw [hg₃def]
    exact h.trans (Nat.mod_modEq _ 8).symm
  have hX₄ : 4 * z₄ ≡ X₄ [MOD 8] := by
    rw [h4, hX₄def]
    exact hg₃.mul ((Nat.ModEq.refl 3).add (hpow8 z₃ g₃ hg₃))
  have hguard2 : 4 ∣ X₄ := by
    have h84 : (4 * z₄) ≡ X₄ [MOD 4] := Nat.ModEq.of_dvd (by decide) hX₄
    have h84e : (4 * z₄) % 4 = X₄ % 4 := h84
    have hz : X₄ % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hz
  have hg₄ : z₄ ≡ g₄ [MOD 2] := by
    have h := lift_div_congr 4 2 z₄ (4 * z₄) X₄ (by decide) rfl hX₄ hguard2
    rw [hg₄def]
    exact h.trans (Nat.mod_modEq _ 2).symm
  have hX₅ : 5 * z₅ ≡ g₄ * (4 + g₄ ^ (k₀ - 1)) [MOD 2] := by
    rw [h5]
    exact hg₄.mul ((Nat.ModEq.refl 4).add (hpow2 z₄ g₄ hg₄))
  have hg₅ : z₅ ≡ g₅ [MOD 2] := by
    have h51 : 5 * z₅ ≡ z₅ [MOD 2] := by
      have h := ((by decide : 5 ≡ 1 [MOD 2]).mul_right z₅)
      rwa [one_mul] at h
    have h := h51.symm.trans hX₅
    rw [hg₅def]
    exact h.trans (Nat.mod_modEq _ 2).symm
  have hE : z₅ * (5 + z₅ ^ (k - 1)) ≡ d6m2Rep k₀ l₀ [MOD 2] := by
    have hmul := hg₅.mul ((Nat.ModEq.refl 5).add (hpow2 z₅ g₅ hg₅))
    have hfold : (g₅ * (5 + g₅ ^ (k₀ - 1))) % 2 = d6m2Rep k₀ l₀ := rfl
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 2).symm
  have hguard1' : 2 ∣ l₀ * (1 + l₀ ^ (k₀ - 1)) := by
    rw [← hYdef]
    exact hguard1
  have hguard2' : 4 ∣ d6m2X₄ k₀ l₀ := by
    have hfoldX : d6m2X₄ k₀ l₀ = X₄ := rfl
    rw [hfoldX]
    exact hguard2
  have hcheck := d6m2_check k₀ hk0mem l₀ hl0mem hguard1' hguard2'
  have hmod : (z₅ * (5 + z₅ ^ (k - 1))) % 2 = 0 := by
    have hEq : (z₅ * (5 + z₅ ^ (k - 1))) % 2 = (d6m2Rep k₀ l₀) % 2 := hE
    rw [hEq, hcheck]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem d6m2 (k l z₂ z₃ z₄ z₅ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1))) :
    2 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  set l₀ : ℕ := l % 16 with hl₀
  have hl0mem : l₀ ∈ Finset.Icc 0 15 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h16lt : l % 16 < 16 := Nat.mod_lt l (by decide)
    omega
  have hl16 : l ≡ l₀ [MOD 16] := by rw [hl₀]; exact (Nat.mod_modEq l 16).symm
  by_cases hk5 : 5 ≤ k
  · set k₀ : ℕ := k % 4 + 8 with hk₀
    have hk0mem : k₀ ∈ Finset.Icc 2 11 := by
      rw [hk₀]
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h4lt : k % 4 < 4 := Nat.mod_lt k (by decide)
      omega
    have he : 4 ≤ k - 1 := by omega
    have he0 : 4 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp16 : k - 1 ≡ k₀ - 1 [MOD 4] := by
      rw [hk₀]
      change (k - 1) % 4 = (k % 4 + 8 - 1) % 4
      omega
    have hexp8 : k - 1 ≡ k₀ - 1 [MOD 2] := Nat.ModEq.of_dvd (by decide) hexp16
    refine d6m2_core k l z₂ z₃ z₄ z₅ k₀ l₀ h2 h3 h4 h5 hk0mem hl0mem hl16 ?_ ?_ ?_
    · intro b b' h
      exact pow16 b b' (k - 1) (k₀ - 1) h he he0 hexp16
    · intro b b' h
      exact pow8 b b' (k - 1) (k₀ - 1) h (by omega) (by omega) hexp8
    · intro b b' h
      exact pow2 b b' (k - 1) (k₀ - 1) h (by omega) (by omega) Nat.modEq_one
  · rw [not_le] at hk5
    have hk0mem : k ∈ Finset.Icc 2 11 := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    refine d6m2_core k l z₂ z₃ z₄ z₅ k l₀ h2 h3 h4 h5 hk0mem hl0mem hl16 ?_ ?_ ?_
    · intro b b' h
      exact h.pow (k - 1)
    · intro b b' h
      exact h.pow (k - 1)
    · intro b b' h
      exact h.pow (k - 1)


private theorem pow9 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 9])
    (he : 2 ≤ e) (he' : 2 ≤ e') (hexp : e ≡ e' [MOD 6]) :
    a ^ e ≡ a' ^ e' [MOD 9] :=
  pow_period_generic 9 6 2 (by decide) (3 ∣ ·)
    (fun c _ hc e he => vanish_prime_pow 3 2 c e hc he)
    (fun c hlt hne => per9 c hlt hne)
    a a' e e' hbase he he' hexp

private def d6m3Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let Y := l₀ * (1 + l₀ ^ e₀)
  let g₂ := (5 * Y) % 9
  let X₂ := g₂ * (2 + g₂ ^ e₀)
  let g₃ := (X₂ / 3) % 3
  let g₄ := (g₃ * (3 + g₃ ^ e₀)) % 3
  let g₅ := (2 * (g₄ * (4 + g₄ ^ e₀))) % 3
  (g₅ * (5 + g₅ ^ e₀)) % 3

private def d6m3X₂ (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let Y := l₀ * (1 + l₀ ^ e₀)
  let g₂ := (5 * Y) % 9
  g₂ * (2 + g₂ ^ e₀)

private theorem d6m3_check : ∀ k₀ ∈ Finset.Icc 2 11, ∀ l₀ ∈ Finset.Icc 0 8,
    3 ∣ d6m3X₂ k₀ l₀ → d6m3Rep k₀ l₀ = 0 := by decide

private theorem d6m3_core (k l z₂ z₃ z₄ z₅ k₀ l₀ : ℕ)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1)))
    (hk0mem : k₀ ∈ Finset.Icc 2 11) (hl0mem : l₀ ∈ Finset.Icc 0 8)
    (hl9 : l ≡ l₀ [MOD 9])
    (hpow9 : ∀ b b' : ℕ, b ≡ b' [MOD 9] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 9])
    (hpow3 : ∀ b b' : ℕ, b ≡ b' [MOD 3] → b ^ (k - 1) ≡ b' ^ (k₀ - 1) [MOD 3]) :
    3 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  set Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1)) with hYdef
  set g₂ : ℕ := (5 * Y) % 9 with hg₂def
  set X₂ : ℕ := g₂ * (2 + g₂ ^ (k₀ - 1)) with hX₂def
  set g₃ : ℕ := (X₂ / 3) % 3 with hg₃def
  set g₄ : ℕ := (g₃ * (3 + g₃ ^ (k₀ - 1))) % 3 with hg₄def
  set g₅ : ℕ := (2 * (g₄ * (4 + g₄ ^ (k₀ - 1)))) % 3 with hg₅def
  have hY9 : 2 * z₂ ≡ Y [MOD 9] := by
    rw [h2, hYdef]
    exact hl9.mul ((Nat.ModEq.refl 1).add (hpow9 l l₀ hl9))
  have hg₂ : z₂ ≡ g₂ [MOD 9] := by
    have h := unit_div_congr 2 9 5 z₂ _ _ rfl (by decide) hY9
    rw [hg₂def]
    exact h.trans (Nat.mod_modEq _ 9).symm
  have hX₂ : 3 * z₃ ≡ X₂ [MOD 9] := by
    rw [h3, hX₂def]
    exact hg₂.mul ((Nat.ModEq.refl 2).add (hpow9 z₂ g₂ hg₂))
  have hguard : 3 ∣ X₂ := by
    have h93 : (3 * z₃) ≡ X₂ [MOD 3] := Nat.ModEq.of_dvd (by decide) hX₂
    have h93e : (3 * z₃) % 3 = X₂ % 3 := h93
    have hz : X₂ % 3 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hz
  have hg₃ : z₃ ≡ g₃ [MOD 3] := by
    have h := lift_div_congr 3 3 z₃ (3 * z₃) X₂ (by decide) rfl hX₂ hguard
    rw [hg₃def]
    exact h.trans (Nat.mod_modEq _ 3).symm
  have hX₃ : 4 * z₄ ≡ g₃ * (3 + g₃ ^ (k₀ - 1)) [MOD 3] := by
    rw [h4]
    exact hg₃.mul ((Nat.ModEq.refl 3).add (hpow3 z₃ g₃ hg₃))
  have hg₄ : z₄ ≡ g₄ [MOD 3] := by
    have h41 : 4 * z₄ ≡ z₄ [MOD 3] := by
      have h := ((by decide : 4 ≡ 1 [MOD 3]).mul_right z₄)
      rwa [one_mul] at h
    have h := h41.symm.trans hX₃
    rw [hg₄def]
    exact h.trans (Nat.mod_modEq _ 3).symm
  have hX₅ : 5 * z₅ ≡ g₄ * (4 + g₄ ^ (k₀ - 1)) [MOD 3] := by
    rw [h5]
    exact hg₄.mul ((Nat.ModEq.refl 4).add (hpow3 z₄ g₄ hg₄))
  have hg₅ : z₅ ≡ g₅ [MOD 3] := by
    have h := unit_div_congr 5 3 2 z₅ _ _ rfl (by decide) hX₅
    rw [hg₅def]
    exact h.trans (Nat.mod_modEq _ 3).symm
  have hE : z₅ * (5 + z₅ ^ (k - 1)) ≡ d6m3Rep k₀ l₀ [MOD 3] := by
    have hmul := hg₅.mul ((Nat.ModEq.refl 5).add (hpow3 z₅ g₅ hg₅))
    have hfold : (g₅ * (5 + g₅ ^ (k₀ - 1))) % 3 = d6m3Rep k₀ l₀ := rfl
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 3).symm
  have hguard' : 3 ∣ d6m3X₂ k₀ l₀ := by
    have hfoldX : d6m3X₂ k₀ l₀ = X₂ := rfl
    rw [hfoldX]
    exact hguard
  have hcheck := d6m3_check k₀ hk0mem l₀ hl0mem hguard'
  have hmod : (z₅ * (5 + z₅ ^ (k - 1))) % 3 = 0 := by
    have hEq : (z₅ * (5 + z₅ ^ (k - 1))) % 3 = (d6m3Rep k₀ l₀) % 3 := hE
    rw [hEq, hcheck]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem d6m3 (k l z₂ z₃ z₄ z₅ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1))) :
    3 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  set l₀ : ℕ := l % 9 with hl₀
  have hl0mem : l₀ ∈ Finset.Icc 0 8 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h9lt : l % 9 < 9 := Nat.mod_lt l (by decide)
    omega
  have hl9 : l ≡ l₀ [MOD 9] := by rw [hl₀]; exact (Nat.mod_modEq l 9).symm
  by_cases hk3 : 3 ≤ k
  · set k₀ : ℕ := k % 6 + 6 with hk₀
    have hk0mem : k₀ ∈ Finset.Icc 2 11 := by
      rw [hk₀]
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h6lt : k % 6 < 6 := Nat.mod_lt k (by decide)
      omega
    have he : 2 ≤ k - 1 := by omega
    have he0 : 2 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp9 : k - 1 ≡ k₀ - 1 [MOD 6] := by
      rw [hk₀]
      change (k - 1) % 6 = (k % 6 + 6 - 1) % 6
      omega
    have hexp3 : k - 1 ≡ k₀ - 1 [MOD 2] := Nat.ModEq.of_dvd (by decide) hexp9
    refine d6m3_core k l z₂ z₃ z₄ z₅ k₀ l₀ h2 h3 h4 h5 hk0mem hl0mem hl9 ?_ ?_
    · intro b b' h
      exact pow9 b b' (k - 1) (k₀ - 1) h he he0 hexp9
    · intro b b' h
      exact pow3 b b' (k - 1) (k₀ - 1) h (by omega) (by omega) hexp3
  · rw [not_le] at hk3
    have hk0mem : k ∈ Finset.Icc 2 11 := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    refine d6m3_core k l z₂ z₃ z₄ z₅ k l₀ h2 h3 h4 h5 hk0mem hl0mem hl9 ?_ ?_
    · intro b b' h
      exact h.pow (k - 1)
    · intro b b' h
      exact h.pow (k - 1)


private theorem pow7 (a a' e e' : ℕ) (hbase : a ≡ a' [MOD 7])
    (he : 1 ≤ e) (he' : 1 ≤ e') (hexp : e ≡ e' [MOD 6]) :
    a ^ e ≡ a' ^ e' [MOD 7] :=
  pow_period_generic 7 6 1 (by decide) (· = 0)
    (fun c _ hc e he => vanish_zero 7 c e hc he)
    (fun c hlt hne => per7 c hlt hne)
    a a' e e' hbase he he' hexp

private def d7Rep (k₀ l₀ : ℕ) : ℕ :=
  let e₀ := k₀ - 1
  let g₂ := (4 * (l₀ * (1 + l₀ ^ e₀))) % 7
  let g₃ := (5 * (g₂ * (2 + g₂ ^ e₀))) % 7
  let g₄ := (2 * (g₃ * (3 + g₃ ^ e₀))) % 7
  let g₅ := (3 * (g₄ * (4 + g₄ ^ e₀))) % 7
  let g₆ := (6 * (g₅ * (5 + g₅ ^ e₀))) % 7
  (g₆ * (6 + g₆ ^ e₀)) % 7

private theorem d7_check : ∀ k₀ ∈ Finset.Icc 6 11, ∀ l₀ ∈ Finset.Icc 0 6,
    (d7Rep k₀ l₀ = 0 ↔ ¬ (k₀ % 6 = 2 ∧ l₀ = 3)) := by decide

private theorem d7 (k l z₂ z₃ z₄ z₅ z₆ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1)))
    (h6 : 6 * z₆ = z₅ * (5 + z₅ ^ (k - 1))) :
    (¬ 7 ∣ z₆ * (6 + z₆ ^ (k - 1))) ↔ k % 6 = 2 ∧ l % 7 = 3 := by
  set k₀ : ℕ := k % 6 + 6 with hk₀
  set l₀ : ℕ := l % 7 with hl₀
  set g₂ : ℕ := (4 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 7 with hg₂def
  set g₃ : ℕ := (5 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 7 with hg₃def
  set g₄ : ℕ := (2 * (g₃ * (3 + g₃ ^ (k₀ - 1)))) % 7 with hg₄def
  set g₅ : ℕ := (3 * (g₄ * (4 + g₄ ^ (k₀ - 1)))) % 7 with hg₅def
  set g₆ : ℕ := (6 * (g₅ * (5 + g₅ ^ (k₀ - 1)))) % 7 with hg₆def
  have hk0mem : k₀ ∈ Finset.Icc 6 11 := by
    rw [hk₀]
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have h6lt : k % 6 < 6 := Nat.mod_lt k (by decide)
    omega
  have hl0mem : l₀ ∈ Finset.Icc 0 6 := by
    rw [hl₀]
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have h7lt : l % 7 < 7 := Nat.mod_lt l (by decide)
    omega
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 6] := by
    rw [hk₀]
    change (k - 1) % 6 = (k % 6 + 6 - 1) % 6
    omega
  have hl : l ≡ l₀ [MOD 7] := by rw [hl₀]; exact (Nat.mod_modEq l 7).symm
  have hY : 2 * z₂ ≡ l₀ * (1 + l₀ ^ (k₀ - 1)) [MOD 7] := by
    rw [h2]
    exact hl.mul ((Nat.ModEq.refl 1).add (pow7 l l₀ (k - 1) (k₀ - 1) hl he1 he0 hexp))
  have hg₂ : z₂ ≡ g₂ [MOD 7] := by
    have h := unit_div_congr 2 7 4 z₂ _ _ rfl (by decide) hY
    rw [hg₂def]
    exact h.trans (Nat.mod_modEq _ 7).symm
  have hX₂ : z₂ * (2 + z₂ ^ (k - 1)) ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 7] :=
    hg₂.mul ((Nat.ModEq.refl 2).add (pow7 z₂ g₂ (k - 1) (k₀ - 1) hg₂ he1 he0 hexp))
  have hg₃ : z₃ ≡ g₃ [MOD 7] := by
    have hX₂' : 3 * z₃ ≡ g₂ * (2 + g₂ ^ (k₀ - 1)) [MOD 7] := by
      rw [h3]
      exact hX₂
    have h := unit_div_congr 3 7 5 z₃ _ _ rfl (by decide) hX₂'
    rw [hg₃def]
    exact h.trans (Nat.mod_modEq _ 7).symm
  have hX₃ : z₃ * (3 + z₃ ^ (k - 1)) ≡ g₃ * (3 + g₃ ^ (k₀ - 1)) [MOD 7] :=
    hg₃.mul ((Nat.ModEq.refl 3).add (pow7 z₃ g₃ (k - 1) (k₀ - 1) hg₃ he1 he0 hexp))
  have hg₄ : z₄ ≡ g₄ [MOD 7] := by
    have hX₃' : 4 * z₄ ≡ g₃ * (3 + g₃ ^ (k₀ - 1)) [MOD 7] := by
      rw [h4]
      exact hX₃
    have h := unit_div_congr 4 7 2 z₄ _ _ rfl (by decide) hX₃'
    rw [hg₄def]
    exact h.trans (Nat.mod_modEq _ 7).symm
  have hX₄ : z₄ * (4 + z₄ ^ (k - 1)) ≡ g₄ * (4 + g₄ ^ (k₀ - 1)) [MOD 7] :=
    hg₄.mul ((Nat.ModEq.refl 4).add (pow7 z₄ g₄ (k - 1) (k₀ - 1) hg₄ he1 he0 hexp))
  have hg₅ : z₅ ≡ g₅ [MOD 7] := by
    have hX₄' : 5 * z₅ ≡ g₄ * (4 + g₄ ^ (k₀ - 1)) [MOD 7] := by
      rw [h5]
      exact hX₄
    have h := unit_div_congr 5 7 3 z₅ _ _ rfl (by decide) hX₄'
    rw [hg₅def]
    exact h.trans (Nat.mod_modEq _ 7).symm
  have hX₅ : z₅ * (5 + z₅ ^ (k - 1)) ≡ g₅ * (5 + g₅ ^ (k₀ - 1)) [MOD 7] :=
    hg₅.mul ((Nat.ModEq.refl 5).add (pow7 z₅ g₅ (k - 1) (k₀ - 1) hg₅ he1 he0 hexp))
  have hg₆ : z₆ ≡ g₆ [MOD 7] := by
    have hX₅' : 6 * z₆ ≡ g₅ * (5 + g₅ ^ (k₀ - 1)) [MOD 7] := by
      rw [h6]
      exact hX₅
    have h := unit_div_congr 6 7 6 z₆ _ _ rfl (by decide) hX₅'
    rw [hg₆def]
    exact h.trans (Nat.mod_modEq _ 7).symm
  have hfold : (g₆ * (6 + g₆ ^ (k₀ - 1))) % 7 = d7Rep k₀ l₀ := rfl
  have hE : z₆ * (6 + z₆ ^ (k - 1)) ≡ d7Rep k₀ l₀ [MOD 7] := by
    have hmul := hg₆.mul ((Nat.ModEq.refl 6).add
      (pow7 z₆ g₆ (k - 1) (k₀ - 1) hg₆ he1 he0 hexp))
    rw [← hfold]
    exact hmul.trans (Nat.mod_modEq _ 7).symm
  have hEq : (z₆ * (6 + z₆ ^ (k - 1))) % 7 = (d7Rep k₀ l₀) % 7 := hE
  have hcheck := d7_check k₀ hk0mem l₀ hl0mem
  have hk6 : k₀ % 6 = k % 6 := by rw [hk₀, Nat.add_mod_right, Nat.mod_mod]
  constructor
  · intro hndvd
    have hne : (z₆ * (6 + z₆ ^ (k - 1))) % 7 ≠ 0 := by omega
    have hneR : d7Rep k₀ l₀ ≠ 0 := fun h0 => hne (by rw [hEq, h0])
    have hpos : k₀ % 6 = 2 ∧ l₀ = 3 := by
      by_contra hc
      exact hneR (hcheck.mpr hc)
    rw [hk6, hl₀] at hpos
    exact hpos
  · intro hkl
    have hpos : k₀ % 6 = 2 ∧ l₀ = 3 := by
      rw [hk6, hl₀]
      exact hkl
    have hneR : d7Rep k₀ l₀ ≠ 0 := fun h0 => (hcheck.mp h0) hpos
    have hne7 : (z₆ * (6 + z₆ ^ (k - 1))) % 7 ≠ 0 := by omega
    omega


private theorem d2 (k l : ℕ) : 2 ∣ l * (1 + l ^ (k - 1)) := by
  rcases Nat.even_or_odd l with hl | hl
  · exact (even_iff_two_dvd.mp hl).mul_right _
  · have h1 : Odd (l ^ (k - 1)) := hl.pow
    have h2 : Even (1 + l ^ (k - 1)) := odd_one.add_odd h1
    exact (even_iff_two_dvd.mp h2).mul_left _

private theorem levels (k l : ℕ) (hk : 2 ≤ k) :
    ∃ z₂ z₃ z₄ z₅ z₆ : ℕ,
      gobelSequence k l 2 = ((z₂ : ℕ) : ℚ) ∧
      gobelSequence k l 3 = ((z₃ : ℕ) : ℚ) ∧
      gobelSequence k l 4 = ((z₄ : ℕ) : ℚ) ∧
      gobelSequence k l 5 = ((z₅ : ℕ) : ℚ) ∧
      gobelSequence k l 6 = ((z₆ : ℕ) : ℚ) ∧
      2 * z₂ = l * (1 + l ^ (k - 1)) ∧
      3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)) ∧
      4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)) ∧
      5 * z₅ = z₄ * (4 + z₄ ^ (k - 1)) ∧
      6 * z₆ = z₅ * (5 + z₅ ^ (k - 1)) := by
  have hz₁ : gobelSequence k l 1 = ((l : ℕ) : ℚ) := gobelSequence_one k l
  obtain ⟨q₂, hq₂⟩ := d2 k l
  have hz₂ : gobelSequence k l 2 = ((q₂ : ℕ) : ℚ) := by
    have h := gobelSequence_succ k l 1 (by decide)
    rw [hz₁] at h
    push_cast at h
    have hcast : ((l * (1 + l ^ (k - 1)) : ℕ) : ℚ)
        = (l : ℚ) * (1 + (l : ℚ) ^ (k - 1)) := by push_cast; ring
    rw [hq₂] at hcast
    push_cast at hcast
    rw [← hcast] at h
    norm_num at h
    exact h
  have h2 : 2 * q₂ = l * (1 + l ^ (k - 1)) := hq₂.symm
  obtain ⟨q₃, hq₃⟩ := d3 k l q₂ hk h2
  have hz₃ : gobelSequence k l 3 = ((q₃ : ℕ) : ℚ) := by
    have h := gobelSequence_succ k l 2 (by decide)
    rw [hz₂] at h
    push_cast at h
    have hcast : ((q₂ * (2 + q₂ ^ (k - 1)) : ℕ) : ℚ)
        = (q₂ : ℚ) * (2 + (q₂ : ℚ) ^ (k - 1)) := by push_cast; ring
    rw [hq₃] at hcast
    push_cast at hcast
    rw [← hcast] at h
    norm_num at h
    exact h
  have h3 : 3 * q₃ = q₂ * (2 + q₂ ^ (k - 1)) := hq₃.symm
  obtain ⟨q₄, hq₄⟩ := d4 k l q₂ q₃ hk h2 h3
  have hz₄ : gobelSequence k l 4 = ((q₄ : ℕ) : ℚ) := by
    have h := gobelSequence_succ k l 3 (by decide)
    rw [hz₃] at h
    push_cast at h
    have hcast : ((q₃ * (3 + q₃ ^ (k - 1)) : ℕ) : ℚ)
        = (q₃ : ℚ) * (3 + (q₃ : ℚ) ^ (k - 1)) := by push_cast; ring
    rw [hq₄] at hcast
    push_cast at hcast
    rw [← hcast] at h
    norm_num at h
    exact h
  have h4 : 4 * q₄ = q₃ * (3 + q₃ ^ (k - 1)) := hq₄.symm
  obtain ⟨q₅, hq₅⟩ := d5 k l q₂ q₃ q₄ hk h2 h3 h4
  have hz₅ : gobelSequence k l 5 = ((q₅ : ℕ) : ℚ) := by
    have h := gobelSequence_succ k l 4 (by decide)
    rw [hz₄] at h
    push_cast at h
    have hcast : ((q₄ * (4 + q₄ ^ (k - 1)) : ℕ) : ℚ)
        = (q₄ : ℚ) * (4 + (q₄ : ℚ) ^ (k - 1)) := by push_cast; ring
    rw [hq₅] at hcast
    push_cast at hcast
    rw [← hcast] at h
    norm_num at h
    exact h
  have h5 : 5 * q₅ = q₄ * (4 + q₄ ^ (k - 1)) := hq₅.symm
  have hdiv6 : 6 ∣ q₅ * (5 + q₅ ^ (k - 1)) := by
    have h2' := d6m2 k l q₂ q₃ q₄ q₅ hk h2 h3 h4 h5
    have h3' := d6m3 k l q₂ q₃ q₄ q₅ hk h2 h3 h4 h5
    omega
  obtain ⟨q₆, hq₆⟩ := hdiv6
  have hz₆ : gobelSequence k l 6 = ((q₆ : ℕ) : ℚ) := by
    have h := gobelSequence_succ k l 5 (by decide)
    rw [hz₅] at h
    push_cast at h
    have hcast : ((q₅ * (5 + q₅ ^ (k - 1)) : ℕ) : ℚ)
        = (q₅ : ℚ) * (5 + (q₅ : ℚ) ^ (k - 1)) := by push_cast; ring
    rw [hq₆] at hcast
    push_cast at hcast
    rw [← hcast] at h
    norm_num at h
    exact h
  have h6 : 6 * q₆ = q₅ * (5 + q₅ ^ (k - 1)) := hq₆.symm
  exact ⟨q₂, q₃, q₄, q₅, q₆, hz₂, hz₃, hz₄, hz₅, hz₆, h2, h3, h4, h5, h6⟩

/-- **Integrality of the early terms of $(k, l)$-Göbel sequences.** Let $g_{k,l}$ denote the
$(k, l)$-Göbel sequence. For all natural numbers $k, l \ge 2$ and $1 \le n \le 6$, the value
$g_{k,l}(n)$ is an integer. Moreover, for all natural numbers $k, l \ge 2$, the value $g_{k,l}(7)$
is not an integer if and only if $k \equiv 2 \pmod 6$ and $l \equiv 3 \pmod 7$.

Equivalently, if $N_{k,l}$ is the first index at which $g_{k,l}$ is not an integer, then
$\min_{k,l \ge 2} N_{k,l} = 7$, and $N_{k,l} = 7$ if and only if $k \equiv 2 \pmod 6$ and
$l \equiv 3 \pmod 7$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Theorem 2 (`jis-2024-24.8.1-thm-2`). -/
public theorem gobelSequence_integral_le_six_and_seven_iff :
    (∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
        ∃ z : ℤ, gobelSequence k l n = z) ∧
      ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
        ((¬ ∃ z : ℤ, gobelSequence k l 7 = z) ↔ k % 6 = 2 ∧ l % 7 = 3) := by
  constructor
  · intro k l hk _ n hn1 hn6
    obtain ⟨z₂, z₃, z₄, z₅, z₆, hz₂, hz₃, hz₄, hz₅, hz₆, -, -, -, -, -⟩ :=
      levels k l hk
    have hdisj : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(l : ℤ), by exact_mod_cast gobelSequence_one k l⟩
    · exact ⟨(z₂ : ℤ), by exact_mod_cast hz₂⟩
    · exact ⟨(z₃ : ℤ), by exact_mod_cast hz₃⟩
    · exact ⟨(z₄ : ℤ), by exact_mod_cast hz₄⟩
    · exact ⟨(z₅ : ℤ), by exact_mod_cast hz₅⟩
    · exact ⟨(z₆ : ℤ), by exact_mod_cast hz₆⟩
  · intro k l hk _
    obtain ⟨z₂, z₃, z₄, z₅, z₆, -, -, -, -, hz₆, h2, h3, h4, h5, h6⟩ :=
      levels k l hk
    have hE7 : (7 : ℚ) * gobelSequence k l 7
        = ((z₆ * (6 + z₆ ^ (k - 1)) : ℕ) : ℚ) := by
      have h := gobelSequence_succ k l 6 (by decide)
      rw [hz₆] at h
      push_cast at h
      have hcast : ((z₆ * (6 + z₆ ^ (k - 1)) : ℕ) : ℚ)
          = (z₆ : ℚ) * (6 + (z₆ : ℚ) ^ (k - 1)) := by push_cast; ring
      rw [hcast]
      norm_num at h
      exact h
    have hiff := d7 k l z₂ z₃ z₄ z₅ z₆ hk h2 h3 h4 h5 h6
    have hex : (∃ z : ℤ, gobelSequence k l 7 = z)
        ↔ 7 ∣ z₆ * (6 + z₆ ^ (k - 1)) := by
      constructor
      · rintro ⟨z, hz⟩
        have h7 : (((z₆ * (6 + z₆ ^ (k - 1)) : ℕ)) : ℚ) = 7 * (z : ℚ) := by
          rw [← hE7, hz]
        have h7z : (((z₆ * (6 + z₆ ^ (k - 1)) : ℕ)) : ℤ) = 7 * z := by
          exact_mod_cast h7
        have h7dvd : (7 : ℤ) ∣ (((z₆ * (6 + z₆ ^ (k - 1)) : ℕ)) : ℤ) := ⟨z, h7z⟩
        have h7' : ((7 : ℕ) : ℤ) ∣ (((z₆ * (6 + z₆ ^ (k - 1)) : ℕ)) : ℤ) := by
          exact_mod_cast h7dvd
        exact Int.natCast_dvd_natCast.mp h7'
      · rintro ⟨q, hq⟩
        refine ⟨(q : ℤ), ?_⟩
        have h7 : (7 : ℚ) * gobelSequence k l 7 = 7 * ((q : ℕ) : ℚ) := by
          rw [hE7, hq, Nat.cast_mul, Nat.cast_ofNat]
        exact_mod_cast (mul_left_cancel₀ (by norm_num) h7)
    rw [hex]
    exact hiff

end

end MetaMathlibExt
