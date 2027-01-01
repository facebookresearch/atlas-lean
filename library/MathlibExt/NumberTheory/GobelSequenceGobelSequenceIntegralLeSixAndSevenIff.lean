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

/-- For positive `m`, shifting a remainder by a multiple `s` of `m` with `lo ≤ s` gives
an equivalent representative in the test interval from `lo` to `s + m - 1`. -/
private theorem shifted_residue (a m s : ℕ) {lo : ℕ} (hm : 0 < m) (hlo : lo ≤ s) (hs : m ∣ s) :
    a % m + s ∈ Finset.Icc lo (s + m - 1) ∧ a ≡ a % m + s [MOD m] := by
  have hlt := Nat.mod_lt a hm
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    (Nat.mod_modEq a m).symm.trans (Nat.left_modEq_add_iff.mpr hs)⟩

/-- Congruent inputs give congruent Göbel numerators when taking the respective powers
preserves congruence modulo `m`. -/
private theorem numerator_congr (n : ℕ) {m a b e e' : ℕ} (h : a ≡ b [MOD m])
    (hp : ∀ x y : ℕ, x ≡ y [MOD m] → x ^ e ≡ y ^ e' [MOD m]) :
    a * (n + a ^ e) ≡ b * (n + b ^ e') [MOD m] :=
  h.mul ((hp a b h).add_left n)

/-- If `D * z` is the Göbel numerator and `c` inverts `D` modulo `m`, compute the residue
of `z` from a congruent input when the respective powers preserve congruence. -/
private theorem unit_step (c : ℕ) {D z a n e b m e' : ℕ} (hz : D * z = a * (n + a ^ e))
    (h : a ≡ b [MOD m]) (hp : ∀ x y : ℕ, x ≡ y [MOD m] → x ^ e ≡ y ^ e' [MOD m])
    (hinv : c * D ≡ 1 [MOD m]) : z ≡ (c * (b * (n + b ^ e'))) % m [MOD m] :=
  (unit_div_congr D m c z _ _ hz hinv (numerator_congr n h hp)).trans (Nat.mod_modEq _ m).symm

/-- If `D` is positive and divides `M`, and `D * z = X` with `X ≡ Y` modulo `M`, then
`D` divides `Y` and its quotient gives the residue of `z` modulo `M / D`. -/
private theorem lifted_step {D M z X Y : ℕ} (hD : 1 ≤ D) (hd : D ∣ M)
    (hz : D * z = X) (h : X ≡ Y [MOD M]) :
    D ∣ Y ∧ z ≡ (Y / D) % (M / D) [MOD M / D] := by
  have hguard := (h.dvd_iff hd).mp ⟨z, hz.symm⟩
  have h' : X ≡ Y [MOD M / D * D] := by rwa [Nat.div_mul_cancel hd]
  exact ⟨hguard, (lift_div_congr D (M / D) z X Y hD hz h' hguard).trans
    (Nat.mod_modEq _ _).symm⟩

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
  let l₀ : ℕ := l % 3
  obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 2 3 ∧ k ≡ k₀ [MOD 2] :=
    shifted_residue k 2 2 (by decide) le_rfl (dvd_refl _)
  obtain ⟨hl0mem, hl⟩ : l₀ ∈ Finset.Icc 0 2 ∧ l ≡ l₀ [MOD 3] :=
    shifted_residue l 3 0 (by decide) le_rfl (dvd_zero _)
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 2] :=
    hkrep.sub_right (by omega) (by omega)
  have hpow := fun a b h => pow3 a b (k - 1) (k₀ - 1) h he1 he0 hexp
  have hg₂ := unit_step 2 h2 hl hpow (by decide)
  have hmod : z₂ * (2 + z₂ ^ (k - 1)) % 3 = d3Rep k₀ l₀ := numerator_congr 2 hg₂ hpow
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (d3_check k₀ hk0mem l₀ hl0mem))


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
  let Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1))
  let g₂ : ℕ := (Y / 2) % 4
  let g₃ : ℕ := (3 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 4
  obtain ⟨hguard, hg₂⟩ : 2 ∣ Y ∧ z₂ ≡ g₂ [MOD 4] :=
    lifted_step (by decide) (by decide) h2 (numerator_congr 1 hl8 hpow8)
  have hg₃ : z₃ ≡ g₃ [MOD 4] := unit_step 3 h3 hg₂ hpow4 (by decide)
  have hmod : z₃ * (3 + z₃ ^ (k - 1)) % 4 = d4Rep k₀ l₀ := numerator_congr 3 hg₃ hpow4
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (d4_check k₀ hk0mem l₀ hl0mem hguard))

private theorem d4 (k l z₂ z₃ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1))) :
    4 ∣ z₃ * (3 + z₃ ^ (k - 1)) := by
  let l₀ : ℕ := l % 8
  obtain ⟨hl0mem, hl8⟩ : l₀ ∈ Finset.Icc 0 7 ∧ l ≡ l₀ [MOD 8] :=
    shifted_residue l 8 0 (by decide) le_rfl (dvd_zero _)
  by_cases hk4 : 4 ≤ k
  · set k₀ : ℕ := k % 2 + 4 with hk₀
    obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 2 5 ∧ k ≡ k₀ [MOD 2] :=
      shifted_residue k 2 4 (by decide) (by omega) (by omega)
    have he : 3 ≤ k - 1 := by omega
    have he0 : 3 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp : k - 1 ≡ k₀ - 1 [MOD 2] :=
      hkrep.sub_right (by omega) (by omega)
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
  let l₀ : ℕ := l % 5
  let g₂ : ℕ := (3 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 5
  let g₃ : ℕ := (2 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 5
  let g₄ : ℕ := (4 * (g₃ * (3 + g₃ ^ (k₀ - 1)))) % 5
  obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 4 7 ∧ k ≡ k₀ [MOD 4] :=
    shifted_residue k 4 4 (by decide) le_rfl (dvd_refl _)
  obtain ⟨hl0mem, hl⟩ : l₀ ∈ Finset.Icc 0 4 ∧ l ≡ l₀ [MOD 5] :=
    shifted_residue l 5 0 (by decide) le_rfl (dvd_zero _)
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 4] :=
    hkrep.sub_right (by omega) (by omega)
  have hpow := fun a b h => pow5 a b (k - 1) (k₀ - 1) h he1 he0 hexp
  have hg₂ : z₂ ≡ g₂ [MOD 5] := unit_step 3 h2 hl hpow (by decide)
  have hg₃ : z₃ ≡ g₃ [MOD 5] := unit_step 2 h3 hg₂ hpow (by decide)
  have hg₄ : z₄ ≡ g₄ [MOD 5] := unit_step 4 h4 hg₃ hpow (by decide)
  have hmod : z₄ * (4 + z₄ ^ (k - 1)) % 5 = d5Rep k₀ l₀ := numerator_congr 4 hg₄ hpow
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (d5_check k₀ hk0mem l₀ hl0mem))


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
  let Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1))
  let g₂ : ℕ := (Y / 2) % 8
  let g₃ : ℕ := (3 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 8
  let X₄ : ℕ := g₃ * (3 + g₃ ^ (k₀ - 1))
  let g₄ : ℕ := (X₄ / 4) % 2
  let g₅ : ℕ := (g₄ * (4 + g₄ ^ (k₀ - 1))) % 2
  obtain ⟨hguard1, hg₂⟩ : 2 ∣ Y ∧ z₂ ≡ g₂ [MOD 8] :=
    lifted_step (by decide) (by decide) h2 (numerator_congr 1 hl16 hpow16)
  have hg₃ : z₃ ≡ g₃ [MOD 8] := unit_step 3 h3 hg₂ hpow8 (by decide)
  obtain ⟨hguard2, hg₄⟩ : 4 ∣ X₄ ∧ z₄ ≡ g₄ [MOD 2] :=
    lifted_step (by decide) (by decide) h4 (numerator_congr 3 hg₃ hpow8)
  have hg₅ : z₅ ≡ g₅ [MOD 2] := by
    simpa only [one_mul] using unit_step 1 h5 hg₄ hpow2 (by rw [one_mul]; decide)
  have hmod : z₅ * (5 + z₅ ^ (k - 1)) % 2 = d6m2Rep k₀ l₀ := numerator_congr 5 hg₅ hpow2
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (d6m2_check k₀ hk0mem l₀ hl0mem hguard1 hguard2))

private theorem d6m2 (k l z₂ z₃ z₄ z₅ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1))) :
    2 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  let l₀ : ℕ := l % 16
  obtain ⟨hl0mem, hl16⟩ : l₀ ∈ Finset.Icc 0 15 ∧ l ≡ l₀ [MOD 16] :=
    shifted_residue l 16 0 (by decide) le_rfl (dvd_zero _)
  by_cases hk5 : 5 ≤ k
  · set k₀ : ℕ := k % 4 + 8 with hk₀
    obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 2 11 ∧ k ≡ k₀ [MOD 4] :=
      shifted_residue k 4 8 (by decide) (by omega) (by omega)
    have he : 4 ≤ k - 1 := by omega
    have he0 : 4 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp16 : k - 1 ≡ k₀ - 1 [MOD 4] :=
      hkrep.sub_right (by omega) (by omega)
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
  let Y : ℕ := l₀ * (1 + l₀ ^ (k₀ - 1))
  let g₂ : ℕ := (5 * Y) % 9
  let X₂ : ℕ := g₂ * (2 + g₂ ^ (k₀ - 1))
  let g₃ : ℕ := (X₂ / 3) % 3
  let g₄ : ℕ := (g₃ * (3 + g₃ ^ (k₀ - 1))) % 3
  let g₅ : ℕ := (2 * (g₄ * (4 + g₄ ^ (k₀ - 1)))) % 3
  have hg₂ : z₂ ≡ g₂ [MOD 9] := unit_step 5 h2 hl9 hpow9 (by decide)
  obtain ⟨hguard, hg₃⟩ : 3 ∣ X₂ ∧ z₃ ≡ g₃ [MOD 3] :=
    lifted_step (by decide) (by decide) h3 (numerator_congr 2 hg₂ hpow9)
  have hg₄ : z₄ ≡ g₄ [MOD 3] := by
    simpa only [one_mul] using unit_step 1 h4 hg₃ hpow3 (by rw [one_mul]; decide)
  have hg₅ : z₅ ≡ g₅ [MOD 3] := unit_step 2 h5 hg₄ hpow3 (by decide)
  have hmod : z₅ * (5 + z₅ ^ (k - 1)) % 3 = d6m3Rep k₀ l₀ := numerator_congr 5 hg₅ hpow3
  exact Nat.dvd_of_mod_eq_zero (hmod.trans (d6m3_check k₀ hk0mem l₀ hl0mem hguard))

private theorem d6m3 (k l z₂ z₃ z₄ z₅ : ℕ) (hk : 2 ≤ k)
    (h2 : 2 * z₂ = l * (1 + l ^ (k - 1)))
    (h3 : 3 * z₃ = z₂ * (2 + z₂ ^ (k - 1)))
    (h4 : 4 * z₄ = z₃ * (3 + z₃ ^ (k - 1)))
    (h5 : 5 * z₅ = z₄ * (4 + z₄ ^ (k - 1))) :
    3 ∣ z₅ * (5 + z₅ ^ (k - 1)) := by
  let l₀ : ℕ := l % 9
  obtain ⟨hl0mem, hl9⟩ : l₀ ∈ Finset.Icc 0 8 ∧ l ≡ l₀ [MOD 9] :=
    shifted_residue l 9 0 (by decide) le_rfl (dvd_zero _)
  by_cases hk3 : 3 ≤ k
  · set k₀ : ℕ := k % 6 + 6 with hk₀
    obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 2 11 ∧ k ≡ k₀ [MOD 6] :=
      shifted_residue k 6 6 (by decide) (by omega) (dvd_refl _)
    have he : 2 ≤ k - 1 := by omega
    have he0 : 2 ≤ k₀ - 1 := by rw [hk₀]; omega
    have hexp9 : k - 1 ≡ k₀ - 1 [MOD 6] :=
      hkrep.sub_right (by omega) (by omega)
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
  let l₀ : ℕ := l % 7
  let g₂ : ℕ := (4 * (l₀ * (1 + l₀ ^ (k₀ - 1)))) % 7
  let g₃ : ℕ := (5 * (g₂ * (2 + g₂ ^ (k₀ - 1)))) % 7
  let g₄ : ℕ := (2 * (g₃ * (3 + g₃ ^ (k₀ - 1)))) % 7
  let g₅ : ℕ := (3 * (g₄ * (4 + g₄ ^ (k₀ - 1)))) % 7
  let g₆ : ℕ := (6 * (g₅ * (5 + g₅ ^ (k₀ - 1)))) % 7
  obtain ⟨hk0mem, hkrep⟩ : k₀ ∈ Finset.Icc 6 11 ∧ k ≡ k₀ [MOD 6] :=
    shifted_residue k 6 6 (by decide) le_rfl (dvd_refl _)
  obtain ⟨hl0mem, hl⟩ : l₀ ∈ Finset.Icc 0 6 ∧ l ≡ l₀ [MOD 7] :=
    shifted_residue l 7 0 (by decide) le_rfl (dvd_zero _)
  have he0 : 1 ≤ k₀ - 1 := by rw [hk₀]; omega
  have he1 : 1 ≤ k - 1 := by omega
  have hexp : k - 1 ≡ k₀ - 1 [MOD 6] :=
    hkrep.sub_right (by omega) (by omega)
  have hpow := fun a b h => pow7 a b (k - 1) (k₀ - 1) h he1 he0 hexp
  have hg₂ : z₂ ≡ g₂ [MOD 7] := unit_step 4 h2 hl hpow (by decide)
  have hg₃ : z₃ ≡ g₃ [MOD 7] := unit_step 5 h3 hg₂ hpow (by decide)
  have hg₄ : z₄ ≡ g₄ [MOD 7] := unit_step 2 h4 hg₃ hpow (by decide)
  have hg₅ : z₅ ≡ g₅ [MOD 7] := unit_step 3 h5 hg₄ hpow (by decide)
  have hg₆ : z₆ ≡ g₆ [MOD 7] := unit_step 6 h6 hg₅ hpow (by decide)
  have hmod : z₆ * (6 + z₆ ^ (k - 1)) % 7 = d7Rep k₀ l₀ := numerator_congr 6 hg₆ hpow
  have hcheck := d7_check k₀ hk0mem l₀ hl0mem
  have hk6 : k₀ % 6 = k % 6 := hkrep.symm
  rw [Nat.dvd_iff_mod_eq_zero, hmod, hcheck, not_not, hk6]


private theorem d2 (k l : ℕ) : 2 ∣ l * (1 + l ^ (k - 1)) := by
  rcases Nat.even_or_odd l with hl | hl
  · exact (even_iff_two_dvd.mp hl).mul_right _
  · have h1 : Odd (l ^ (k - 1)) := hl.pow
    have h2 : Even (1 + l ^ (k - 1)) := odd_one.add_odd h1
    exact (even_iff_two_dvd.mp h2).mul_left _

/-- For `n ≥ 1`, if the Göbel value at `n` is the natural number `z` and its recurrence
numerator is `(n + 1) * q`, the next value and `q` agree after scaling by `n + 1`. -/
private theorem scaled_succ {k l n z q : ℕ} (hn : 1 ≤ n) (hz : gobelSequence k l n = z)
    (hq : z * (n + z ^ (k - 1)) = (n + 1) * q) :
    (n + 1 : ℚ) * gobelSequence k l (n + 1) = (n + 1 : ℚ) * q := by
  rw [gobelSequence_succ k l n hn, hz]
  exact_mod_cast hq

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
    have h := scaled_succ (by decide) hz₁ hq₂
    norm_num at h
    exact h
  have h2 : 2 * q₂ = l * (1 + l ^ (k - 1)) := hq₂.symm
  obtain ⟨q₃, hq₃⟩ := d3 k l q₂ hk h2
  have hz₃ : gobelSequence k l 3 = ((q₃ : ℕ) : ℚ) := by
    have h := scaled_succ (by decide) hz₂ hq₃
    norm_num at h
    exact h
  have h3 : 3 * q₃ = q₂ * (2 + q₂ ^ (k - 1)) := hq₃.symm
  obtain ⟨q₄, hq₄⟩ := d4 k l q₂ q₃ hk h2 h3
  have hz₄ : gobelSequence k l 4 = ((q₄ : ℕ) : ℚ) := by
    have h := scaled_succ (by decide) hz₃ hq₄
    norm_num at h
    exact h
  have h4 : 4 * q₄ = q₃ * (3 + q₃ ^ (k - 1)) := hq₄.symm
  obtain ⟨q₅, hq₅⟩ := d5 k l q₂ q₃ q₄ hk h2 h3 h4
  have hz₅ : gobelSequence k l 5 = ((q₅ : ℕ) : ℚ) := by
    have h := scaled_succ (by decide) hz₄ hq₅
    norm_num at h
    exact h
  have h5 : 5 * q₅ = q₄ * (4 + q₄ ^ (k - 1)) := hq₅.symm
  have hdiv6 : 6 ∣ q₅ * (5 + q₅ ^ (k - 1)) := by
    have h2' := d6m2 k l q₂ q₃ q₄ q₅ hk h2 h3 h4 h5
    have h3' := d6m3 k l q₂ q₃ q₄ q₅ hk h2 h3 h4 h5
    omega
  obtain ⟨q₆, hq₆⟩ := hdiv6
  have hz₆ : gobelSequence k l 6 = ((q₆ : ℕ) : ℚ) := by
    have h := scaled_succ (by decide) hz₅ hq₆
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
