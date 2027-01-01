/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Ordinary and restricted periods of regular recurrences

A regular sequence and its one-step shift span every solution after multiplication by the
initial determinant. That determinant is coprime to every power of the prime, so a shift
and its multiplier work for one regular sequence exactly when they work for the other.
-/

namespace MetaMathlibExt

/-- The period length `λ_w(m)`: the least positive `ℓ` with `w (n + ℓ) ≡ w n (mod m)` for all
`n` (`0` if there is none).

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1. -/
@[expose] public noncomputable def recurrencePeriodMod (w : ℕ → ℤ) (m : ℕ) : ℕ :=
  sInf {ℓ | 0 < ℓ ∧ ∀ n : ℕ, w (n + ℓ) ≡ w n [ZMOD m]}

/-- The restricted period `h_w(m)`: the least positive `f` such that, for some fixed multiplier `M`
coprime to `m`, `w (n + f) ≡ M * w n (mod m)` for all `n` (`0` if there is none).

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Section 1, (1.1). -/
@[expose] public noncomputable def recurrenceRestrictedPeriodMod (w : ℕ → ℤ) (m : ℕ) : ℕ :=
  sInf {f | 0 < f ∧ ∃ M : ℤ, IsCoprime M m ∧ ∀ n : ℕ, w (n + f) ≡ M * w n [ZMOD m]}

/-- Let `p` be prime and `u` a `p`-regular solution of `u (n + 2) = a * u (n + 1) + b * u n`
over the integers. If shifting `u` by `t` multiplies its terms by `M` modulo `p ^ e`,
the same congruence holds for every solution of the same recurrence. -/
public theorem IsRegularMod.transfer_shift {a b : ℤ} {u v : ℕ → ℤ}
    (hu : ∀ n, u (n + 2) = a * u (n + 1) + b * u n)
    (hv : ∀ n, v (n + 2) = a * v (n + 1) + b * v n)
    {p : ℕ} [Fact p.Prime] (hreg : IsRegularMod u p) (e t : ℕ) (M : ℤ)
    (h : ∀ n, u (n + t) ≡ M * u n [ZMOD (p ^ e : ℕ)]) (n : ℕ) :
    v (n + t) ≡ M * v n [ZMOD (p ^ e : ℕ)] := by
  let d := u 0 * u 2 - u 1 ^ 2
  let c := u 2 * v 0 - u 1 * v 1
  let f := u 0 * v 1 - u 1 * v 0
  have repr (i : ℕ) : d * v i = c * u i + f * u (i + 1) := by
    induction i using Nat.twoStepInduction with
    | zero => dsimp [d, c, f]; ring
    | one => dsimp [d, c, f]; ring
    | more i ih ih' =>
      rw [hv, hu i, show i + 2 + 1 = (i + 1) + 2 by omega, hu (i + 1)]
      linear_combination a * ih' + b * ih
  have hnd : ¬ p ∣ d.natAbs := by
    intro hd
    apply hreg
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hc : IsCoprime ((p ^ e : ℕ) : ℤ) d := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change ((p ^ e : ℤ).natAbs).gcd d.natAbs = 1
    simpa using (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnd).pow_left e)
  have hnext := h (n + 1)
  rw [show n + 1 + t = n + t + 1 by omega] at hnext
  have hscaled : d * v (n + t) ≡ M * (d * v n) [ZMOD (p ^ e : ℕ)] := by
    rw [repr, repr]
    convert (h n).mul_left c |>.add (hnext.mul_left f) using 1
    ring
  apply Int.modEq_iff_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  convert hscaled.dvd using 1
  ring

/-- **Regular recurrences with the same parameters share their periods.** If `p` is prime and two
recurrences `w, w'` with
the same parameters `(a, b)` are both `p`-regular, then for every natural number `e` they have the
same period length `λ(pᵉ)` and the same restricted period `h(pᵉ)` (returning `0` when no positive
period or restricted period exists). (The congruence `M_w(pᵉ) ≡ M_{w'}(pᵉ)` of multipliers is not
formalized.) Here `w` and `w'` both satisfy `x_{n+2} = a x_{n+1} + b x_n`. The theorem holds for
every `e : ℕ` and without requiring `p ∤ b`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (vii) (`integers-2025-A1-lem-2-2`) (not read; unverified),
for `e ≥ 1` and `p ∤ b`; the Lean proof extends the two period equalities to `e = 0` and `p ∣ b`
here. -/
public theorem recurrencePeriodMod_eq_of_isRegularMod
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {w' : ℕ → ℤ}
        (hw' : ∀ n : ℕ, w' (n + 2) = a * w' (n + 1) + b * w' n)
    {p e : ℕ} [Fact p.Prime]
    (hreg : IsRegularMod w p) (hreg' : IsRegularMod w' p) :
    recurrencePeriodMod w (p ^ e) = recurrencePeriodMod w' (p ^ e) ∧
      recurrenceRestrictedPeriodMod w (p ^ e) = recurrenceRestrictedPeriodMod w' (p ^ e) := by
  have same (t : ℕ) (M : ℤ) : (∀ n, w (n + t) ≡ M * w n [ZMOD (p ^ e : ℕ)]) ↔
      ∀ n, w' (n + t) ≡ M * w' n [ZMOD (p ^ e : ℕ)] :=
    ⟨hreg.transfer_shift hw hw' e t M, hreg'.transfer_shift hw' hw e t M⟩
  constructor
  · apply congrArg sInf
    ext t
    exact and_congr_right fun _ => by simpa only [one_mul] using same t 1
  · apply congrArg sInf
    ext t
    exact and_congr_right fun _ => exists_congr fun M => and_congr_right fun _ => same t M

end MetaMathlibExt
