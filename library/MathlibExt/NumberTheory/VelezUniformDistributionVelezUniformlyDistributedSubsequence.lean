/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimePowIffOfFiveLe

import Mathlib.FieldTheory.Finite.Basic

/-!
# Uniform distribution along the Vélez stride

`MetaMathlibExt.velez_uniformlyDistributed_subsequence` shows that a second-order recurrence
uniformly distributed modulo `pᵉ` takes every residue exactly once in each block of `pᵉ`
terms along the stride `E = λ_w(pᵉ)/pᵉ`, for every prime `p`. It is the stride `g = E` case
of `MetaMathlibExt.uniformlyDistributed_subsequence_residueCount`, once `E` is shown to be
positive and coprime to `p`.
-/

namespace MetaMathlibExt

/-- **Theorem 1.1** (Vélez). Let `p` be prime and `w(a, b)` uniformly distributed modulo `pᵉ`
(`e ≥ 1`, `p ∤ b`) with `λ_w(pᵉ) = pᵉ E`. For every `s ≥ 0`, each residue modulo `pᵉ` appears
exactly once among `w_{s + n E}`, `0 ≤ n < pᵉ`. Moreover, if `p ≥ 3` then `a ≢ 0 (mod p)` and
`E = ord_p(a/2)`, while `E = 1` if `p = 2`.

Source: Somer and Křížek (not read; unverified), *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Theorem 1.1, quoting Vélez (`integers-2025-A1-thm-1-1`)
(not read; unverified). -/
public theorem velez_uniformlyDistributed_subsequence
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p e : ℕ}
        [Fact p.Prime] (he : 1 ≤ e)
    (hb : ¬ (p : ℤ) ∣ b) (hud : IsUniformlyDistributedMod w (p ^ e)) (s : ℕ) :
    let E := recurrencePeriodMod w (p ^ e) / p ^ e
    (∀ x : ℤ, residueCount (fun n => w (s + n * E)) (p ^ e) (p ^ e) x = 1) ∧
      (3 ≤ p → ¬ (p : ℤ) ∣ a ∧ E = orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)) ∧
      (p = 2 → E = 1) := by
  have hp := (Fact.out : p.Prime)
  -- The facts about `E` do not depend on the stride; take the stride `1`.
  obtain ⟨-, hodd, htwo⟩ := uniformlyDistributed_subsequence_residueCount hw he hb hud
    Nat.one_pos (Nat.coprime_one_left p) s
  dsimp only at hodd htwo ⊢
  -- `0 < E < p`: `E = 1` if `p = 2`, and otherwise `E` is the order of a unit modulo `p`.
  have hE : 0 < recurrencePeriodMod w (p ^ e) / p ^ e ∧
      recurrencePeriodMod w (p ^ e) / p ^ e < p := by
    rcases hp.eq_two_or_odd with h2 | h2
    · rw [htwo h2]
      omega
    · have h3 : 3 ≤ p := by
        have := hp.two_le
        omega
      obtain ⟨ha, hord⟩ := hodd h3
      have htwo' : (2 : ZMod p) ≠ 0 := by
        rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => by have := Nat.le_of_dvd two_pos h; omega
      have hx : (a : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 :=
        mul_ne_zero (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))
          (inv_ne_zero htwo')
      have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
      rw [hord]
      exact ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), by have := Nat.le_of_dvd (by omega) hdvd; omega⟩
  have hcop : Nat.Coprime (recurrencePeriodMod w (p ^ e) / p ^ e) p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hE.1 hE.2)).symm
  obtain ⟨hc, -, -⟩ := uniformlyDistributed_subsequence_residueCount hw he hb hud hE.1 hcop s
  refine ⟨fun x => ?_, hodd, htwo⟩
  simpa only [Nat.gcd_self, Nat.div_self hE.1, mul_one] using hc x

end MetaMathlibExt
