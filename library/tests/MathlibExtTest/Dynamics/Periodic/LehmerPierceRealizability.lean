/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Periodic.LehmerPierceRealizability

/-!
# Tests for Lehmer--Pierce, Fibonacci, and Bernoulli-denominator realizability

Anonymous checks of the public realizability API: elaboration of the
definitions at their stated types, assembly of
`isRealizable_of_forall_isLocallyRealizableAt` for the Bernoulli-denominator
sequence, elaboration of the named consequences at their stated types, and
axiom pins for the two global realizability theorems.
-/

open MetaMathlibExt

-- Elaboration of `primePowerPart` at its stated type.
example (u : ℕ → ℕ) (p : ℕ) (n : ℕ) : ℕ := primePowerPart u p n

-- Elaboration of `IsRealizable` at its stated type.
example (u : ℕ → ℕ) : Prop := IsRealizable u

-- Elaboration of `IsLocallyRealizableAt` at its stated type.
example (u : ℕ → ℕ) (p : ℕ) : Prop := IsLocallyRealizableAt u p

-- Nonzero branch: the 2-part of a sequence taking the value 12 is 4.
example : primePowerPart (fun _ => 12) 2 0 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hclose : (2 : ℕ) ^ 2 = 4 := by decide
  have h12 : (12 : ℕ) ≠ 0 := by decide
  have hle : 2 ≤ padicValNat 2 12 :=
    Nat.padicValNat_def ▸ (multiplicity_dvd_iff_le (p := 2) h12).mp (by decide : (2 : ℕ) ^ 2 ∣ 12)
  have hge : padicValNat 2 12 ≤ 2 := by
    by_contra hc
    have hc3 : 3 ≤ padicValNat 2 12 := by omega
    exact (by decide : ¬ ((2 : ℕ) ^ 3 ∣ 12))
      ((multiplicity_dvd_iff_le (p := 2) h12).mpr (Nat.padicValNat_def ▸ hc3))
  have hval : padicValNat 2 12 = 2 := by omega
  rw [primePowerPart_of_ne_zero (fun _ => 12) 2 0 (by decide)]
  change 2 ^ padicValNat 2 12 = 4
  rw [hval, hclose]

-- Nonzero branch: the 3-part of a sequence taking the value 12 is 3.
example : primePowerPart (fun _ => 12) 3 5 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hclose : (3 : ℕ) ^ 1 = 3 := by decide
  have h12 : (12 : ℕ) ≠ 0 := by decide
  have hle : 1 ≤ padicValNat 3 12 :=
    Nat.padicValNat_def ▸ (multiplicity_dvd_iff_le (p := 3) h12).mp (by decide : (3 : ℕ) ^ 1 ∣ 12)
  have hge : padicValNat 3 12 ≤ 1 := by
    by_contra hc
    have hc2 : 2 ≤ padicValNat 3 12 := by omega
    exact (by decide : ¬ ((3 : ℕ) ^ 2 ∣ 12))
      ((multiplicity_dvd_iff_le (p := 3) h12).mpr (Nat.padicValNat_def ▸ hc2))
  have hval : padicValNat 3 12 = 1 := by omega
  rw [primePowerPart_of_ne_zero (fun _ => 12) 3 5 (by decide)]
  change 3 ^ padicValNat 3 12 = 3
  rw [hval, hclose]

-- Zero branch: a sequence taking the value 0 gives 0.
example : primePowerPart (fun _ => 0) 7 3 = 0 :=
  primePowerPart_of_eq_zero (fun _ => 0) 7 3 rfl

-- Local realizability unfolds to realizability of the prime-power part.
example (u : ℕ → ℕ) (p : ℕ) :
    IsLocallyRealizableAt u p ↔ IsRealizable (primePowerPart u p) :=
  isLocallyRealizableAt_iff u p

-- Assembly via `isRealizable_of_forall_isLocallyRealizableAt` for Bernoulli
-- denominators, with hypotheses from the other public theorems.
example : IsRealizable (fun n => (bernoulli (2 * n)).den) :=
  isRealizable_of_forall_isLocallyRealizableAt (fun n => (bernoulli (2 * n)).den)
    (fun _ _ => Rat.den_nz _)
    (fun p hp => isLocallyRealizableAt_bernoulli_den p hp)

-- Elaboration of `isLocallyRealizableAt_fib` at its stated type.
example (p : ℕ) (hp : Nat.Prime p) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    IsLocallyRealizableAt Nat.fib p :=
  isLocallyRealizableAt_fib p hp h5

-- Elaboration of `isRealizable_lehmerPierce` at its stated type.
example (f : Polynomial ℤ) (hf : f.Monic)
    (hres : ∀ n : ℕ, 0 < n → Polynomial.resultant f (Polynomial.X ^ n - 1) ≠ 0) :
    IsRealizable
      (fun n => Int.natAbs (Polynomial.resultant f (Polynomial.X ^ n - 1))) :=
  isRealizable_lehmerPierce f hf hres

-- Elaboration of `isRealizable_bernoulli_den` at its stated type.
example : IsRealizable (fun n => (bernoulli (2 * n)).den) :=
  isRealizable_bernoulli_den

/-- info: 'MetaMathlibExt.isRealizable_bernoulli_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isRealizable_bernoulli_den

/-- info: 'MetaMathlibExt.isRealizable_lehmerPierce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isRealizable_lehmerPierce
