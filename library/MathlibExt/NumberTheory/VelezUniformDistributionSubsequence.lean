/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.UniformDistributionMod
import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimePowIffOfFiveLe

/-!
# Vélez's theorem on uniform distribution of recurrences

`MetaMathlibExt.velez_uniformlyDistributed_subsequence` proves Vélez's theorem on uniform
distribution of second-order linear recurrences modulo prime powers by specializing
`MetaMathlibExt.uniformlyDistributed_subsequence_residueCount` to stride
`E = λ_w(p ^ e) / p ^ e`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Theorem 1.1** (Vélez). Let `p` be prime and `w(a, b)` uniformly distributed modulo `pᵉ`
(`e ≥ 1`, `p ∤ b`) with `λ_w(pᵉ) = pᵉ E`. For every `s ≥ 0`, each residue modulo `pᵉ` appears
exactly once among `w_{s + n E}`, `0 ≤ n < pᵉ`. Moreover, if `p ≥ 3` then `a ≢ 0 (mod p)` and
`E = ord_p(a/2)`, while `E = 1` if `p = 2`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.1, quoting Vélez (`integers-2025-A1-thm-1-1`). -/
public theorem velez_uniformlyDistributed_subsequence
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (he : 1 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (p ^ e)) (s : ℕ) :
    let E := recurrencePeriodMod w (p ^ e) / p ^ e
    (∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e) x = 1) ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → E = 1) := by
  dsimp only
  set E := recurrencePeriodMod w (p ^ e) / p ^ e
  have h1 := uniformlyDistributed_subsequence_residueCount hw he hb hud (g := 1) Nat.one_pos
    (Nat.coprime_one_left p) s
  dsimp only at h1
  have hE : 0 < E := by
    have hp : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    have hdvd : p ^ e ∣ recurrencePeriodMod w (p ^ e) := ⟨_, (hud.2 0).symm⟩
    exact Nat.div_pos (Nat.le_of_dvd hud.1 hdvd) hp
  have hEp : Nat.Coprime E p := by
    by_cases hp2 : p = 2
    · simpa only [E, h1.2.2 hp2] using Nat.coprime_one_left p
    · have hp3 : 3 ≤ p := by
        have hp2le := (Fact.out : p.Prime).two_le
        omega
      obtain ⟨ha, hord⟩ := h1.2.1 hp3
      have ha0 : (a : ZMod p) ≠ 0 :=
        fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
      have h20 : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        exact hp2 ((Nat.prime_two.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp hd).symm
      have hr0 : (a : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero h20)
      have hdvd : E ∣ p - 1 := by
        simpa only [E, hord] using ZMod.orderOf_dvd_card_sub_one hr0
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h =>
        Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p - 1 < p)
          (dvd_trans h hdvd)).symm
  have hEres := uniformlyDistributed_subsequence_residueCount hw he hb hud hE hEp s
  dsimp only at hEres
  change (∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e * (E / Nat.gcd E E)) x =
      E / Nat.gcd E E) ∧
    (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
    (p = 2 → E = 1) at hEres
  rw [Nat.gcd_self, Nat.div_self hE, mul_one] at hEres
  exact hEres

end

end MetaMathlibExt
