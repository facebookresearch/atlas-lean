/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.LPN

/-!
# Tests for learning parity with noise

With `m n = n` samples, coins in `Unit` and every distinguisher family admissible:

* at noise rate `1/4`, the noise law of `learningParityWithNoise` gives `1` probability `1/4`
  and `0` probability `3/4`;
* for every noise rate `τ ≤ 1`, the two masses of the noise law of
  `learningParityWithNoiseOfLeOne` add up to `1`;
* at the noise rates `0` and `1`, which `learningParityWithNoise` excludes, the noise laws of
  `learningParityWithNoiseOfLeOne` are the point masses at `0` and at `1`.

For all parameters, there are no LPN data for a noise rate above `1`, so the bound `τ ≤ 1` of the
construction is needed, and any two LPN data with the same parameters are equal, so the
construction is the only one.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.LPNTests

open Cslib.Crypto.PublicKey.Assumptions
open scoped NNReal ENNReal

/-- The sample count `m n = n`, bounded by the polynomial `X`. -/
theorem lpnTest_hm : ∃ p : Polynomial ℕ, ∀ n, (fun n : ℕ => n) n ≤ p.eval n :=
  ⟨Polynomial.X, fun n => by simp⟩

/-- At noise rate `1/4` the noise law gives `1` probability `1/4`. -/
theorem learningParityWithNoise_quarter_noise_one :
    (learningParityWithNoise (1 / 4) (by norm_num) (by norm_num) (fun n => n) lpnTest_hm
      (fun _ => Unit) fun _ => True).noise 1 = 1 / 4 := by
  rw [LPN.noise_one]
  norm_num

/-- At noise rate `1/4` the noise law gives `0` probability `3/4`. -/
theorem learningParityWithNoise_quarter_noise_zero :
    (learningParityWithNoise (1 / 4) (by norm_num) (by norm_num) (fun n => n) lpnTest_hm
      (fun _ => Unit) fun _ => True).noise 0 = 3 / 4 := by
  rw [LPN.noise_zero, tsub_eq_of_eq_add_rev (show (1 : ℝ≥0) = 1 / 4 + 3 / 4 by norm_num)]
  norm_num

/-- The masses of the noise law add up to `1`. -/
theorem learningParityWithNoiseOfLeOne_noise_mass (τ : ℝ≥0) (hτ : τ ≤ 1) :
    (learningParityWithNoiseOfLeOne τ hτ (fun n => n) lpnTest_hm (fun _ => Unit)
      fun _ => True).noise 0 +
    (learningParityWithNoiseOfLeOne τ hτ (fun n => n) lpnTest_hm (fun _ => Unit)
      fun _ => True).noise 1 = 1 := by
  rw [LPN.noise_zero, LPN.noise_one, ← ENNReal.coe_add, tsub_add_cancel_of_le hτ,
    ENNReal.coe_one]

/-- At noise rate `0` the noise law is the point mass at `0`. -/
theorem learningParityWithNoiseOfLeOne_zero_noise :
    (learningParityWithNoiseOfLeOne 0 zero_le_one (fun n => n) lpnTest_hm (fun _ => Unit)
      fun _ => True).noise = PMF.pure 0 := by
  ext x
  rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
  · simp [LPN.noise_zero]
  · simp [LPN.noise_one, show (1 : ZMod 2) ≠ 0 by decide]

/-- At noise rate `1` the noise law is the point mass at `1`. -/
theorem learningParityWithNoiseOfLeOne_one_noise :
    (learningParityWithNoiseOfLeOne 1 le_rfl (fun n => n) lpnTest_hm (fun _ => Unit)
      fun _ => True).noise = PMF.pure 1 := by
  ext x
  rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
  · simp [LPN.noise_zero, show (0 : ZMod 2) ≠ 1 by decide]
  · simp [LPN.noise_one]

/-- For a noise rate above `1` there are no LPN data: no law gives `1` such a probability. -/
theorem lpn_isEmpty_of_one_lt {τ : ℝ≥0} (hτ : 1 < τ) {m : ℕ → ℕ}
    {hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n}
    {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    {Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop} :
    IsEmpty (LPN τ m hm S Admissible) := by
  refine ⟨fun L => ?_⟩
  have h := L.noise.coe_le_one 1
  rw [L.noise_one] at h
  exact absurd (ENNReal.coe_le_one_iff.mp h) (not_le.mpr hτ)

/-- Any two LPN data with the same parameters are equal. -/
theorem lpn_eq {τ : ℝ≥0} {m : ℕ → ℕ} {hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n}
    {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    {Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop}
    (L L' : LPN τ m hm S Admissible) : L = L' := by
  have hnoise : L.noise = L'.noise := by
    ext x
    rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
    · exact L.noise_zero.trans L'.noise_zero.symm
    · exact L.noise_one.trans L'.noise_one.symm
  obtain ⟨noise, h1, h0, samples, hs, search, hsearch, adv, hadv, assume, hassume, err, herr⟩ := L
  obtain ⟨noise', h1', h0', samples', hs', search', hsearch', adv', hadv', assume', hassume',
    err', herr'⟩ := L'
  dsimp only at hnoise
  subst hnoise
  have hsamples : samples = samples' :=
    funext fun n => funext fun s => (hs n s).trans (hs' n s).symm
  subst hsamples
  have hsearch₀ : search = search' :=
    funext fun n => funext fun F => (hsearch n F).trans (hsearch' n F).symm
  have hadv₀ : adv = adv' := funext fun n => funext fun D => (hadv n D).trans (hadv' n D).symm
  have hassume₀ : assume = assume' := hassume.trans hassume'.symm
  have herr₀ : err = err' := funext fun n => (herr n).trans (herr' n).symm
  subst hsearch₀ hadv₀ hassume₀ herr₀
  rfl

end Cslib.Crypto.PublicKey.Assumptions.LPNTests

#print axioms Cslib.Crypto.PublicKey.Assumptions.learningParityWithNoise
#print axioms Cslib.Crypto.PublicKey.Assumptions.learningParityWithNoiseOfLeOne
