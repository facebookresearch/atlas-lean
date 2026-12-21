/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.OneWayAndUnpredictabilityPackage
import Mathlib.Tactic.NormNum

/-!
# Tests for the one-wayness and unpredictability package

The package's one-wayness and strong unpredictability are `IsOneWay` and
`IsStronglyUnpredictable`. A scheme that only returns the error is `0`-unpredictable in the
package's sense, which leaves the error out, but not in the sense of `IsUnpredictable`, and it is
strongly unpredictable with the zero bound. A scheme whose ciphertext is uniform on the three
values of `Option Bool` is `1`-spread but not `2`-spread. A masking scheme falls to the adversary
that undoes the mask, and is one-way, with the zero bound, against the class whose only member
never guesses. A scheme that returns a non-error ciphertext with probability one at a malformed
key is not strongly unpredictable.
-/

namespace Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityPackageTests

open Filter Topology
open Framework (PKEScheme winProb)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped NNReal

-- The package's one-wayness and strong unpredictability unfold to the existing predicates.
example {M PK SK C : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    [∀ n, DecidableEq (M n)] (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (Option (C n)))
    (E : ((n : ℕ) → PK n → Option (C n) → PMF (Option (M n))) → Prop) :
    (oneWayAndUnpredictability S E).1 = IsOneWay S E ∧
      (oneWayAndUnpredictability S E).2.2.2.1 = IsStronglyUnpredictable S :=
  ⟨rfl, rfl⟩

-- A nonnegative bound that never drops below one has no superpolynomial decay.
private theorem not_superpolynomialDecay_of_one_le {ε : ℕ → ℝ≥0} (h : ∀ n, 1 ≤ ε n) :
    ¬ Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ≥0)) ε := by
  intro hε
  have hlim : Tendsto ε atTop (𝓝 0) := by simpa using hε 0
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  exact absurd (h n) (not_le.2 hn)

private noncomputable def scheme (enc : Bool → Bool → PMF (Option Bool)) :
    PKEScheme Bool Bool Unit (Option Bool) :=
  ⟨PMF.pure (true, ()), enc, fun _ _ => none⟩

private noncomputable def errorOnly : Bool → Bool → PMF (Option Bool) := fun _ _ => PMF.pure none

-- Only the error has positive probability, and the package's unpredictability ignores it.
example (E : ((n : ℕ) → Bool → Option Bool → PMF (Option Bool)) → Prop) (n : ℕ) :
    (oneWayAndUnpredictability (fun _ => scheme errorOnly) E).2.1 n 0 := by
  refine ((oneWayAndUnpredictability (fun _ => scheme errorOnly) E).2.2.2.2.2.1 n 0).2 ?_
  intro kp _ m c
  simp [scheme, errorOnly, PMF.pure_apply]

-- `IsUnpredictable` also bounds the error, which has probability one.
example : ¬ IsUnpredictable (scheme errorOnly) 0 := by
  rw [isUnpredictable_option_iff]
  rintro ⟨-, h⟩
  have h' := h (true, ()) (by simp [scheme]) true
  norm_num [scheme, errorOnly] at h'

-- With no non-error ciphertext at all, the zero bound shows strong unpredictability.
example (E : ((n : ℕ) → Bool → Option Bool → PMF (Option Bool)) → Prop) :
    (oneWayAndUnpredictability (fun _ => scheme errorOnly) E).2.2.2.1 := by
  refine (oneWayAndUnpredictability (fun _ => scheme errorOnly) E).2.2.2.2.2.2.2.2 ⟨0,
    Asymptotics.superpolynomialDecay_zero _ _, fun n pk m c => ?_⟩
  simp [scheme, errorOnly, PMF.pure_apply]

private noncomputable def uniformOut : Bool → Bool → PMF (Option Bool) :=
  fun _ _ => uniformOfFintype (Option Bool)

private theorem uniformOut_mass (pk m : Bool) (c : Bool) :
    (uniformOut pk m (some c)).toReal = 1 / 3 := by
  simp [uniformOut, uniformOfFintype_apply, Fintype.card_option, Fintype.card_bool, one_div]

-- Each non-error ciphertext has probability `1 / 3 ≤ 2 ^ (-1)`.
example (E : ((n : ℕ) → Bool → Option Bool → PMF (Option Bool)) → Prop) (n : ℕ) :
    (oneWayAndUnpredictability (fun _ => scheme uniformOut) E).2.2.1 n 1 := by
  have hspec := (oneWayAndUnpredictability (fun _ => scheme uniformOut) E).2.2.2.2
  refine (hspec.2.2.1 n 1).2 ((hspec.2.1 n _).2 fun kp _ m c => ?_)
  rw [scheme, uniformOut_mass, Real.rpow_neg_one]
  norm_num

-- But `1 / 3 > 2 ^ (-2)`.
example (E : ((n : ℕ) → Bool → Option Bool → PMF (Option Bool)) → Prop) (n : ℕ) :
    ¬ (oneWayAndUnpredictability (fun _ => scheme uniformOut) E).2.2.1 n 2 := by
  have hspec := (oneWayAndUnpredictability (fun _ => scheme uniformOut) E).2.2.2.2
  intro h
  have h' := (hspec.2.1 n _).1 ((hspec.2.2.1 n 2).1 h) (true, ()) (by simp [scheme]) true true
  rw [scheme, uniformOut_mass, Real.rpow_neg (by norm_num), Real.rpow_two] at h'
  norm_num at h'

private def mask (pk m : Bool) : Bool := if pk then !m else m

private noncomputable def masking : Bool → Bool → PMF (Option Bool) :=
  fun pk m => PMF.pure (some (mask pk m))

-- Undoing the mask with the public key always wins, so no bound of superpolynomial decay exists.
example : ¬ (oneWayAndUnpredictability (fun _ => scheme masking) (fun _ => True)).1 := by
  intro h
  obtain ⟨ε, hε, hle⟩ := ((oneWayAndUnpredictability (fun _ => scheme masking)
    (fun _ => True)).2.2.2.2.1.1 h) (fun _ pk c => PMF.pure (c.map (mask pk))) trivial
  refine not_superpolynomialDecay_of_one_le (fun n => ?_) hε
  have h1 := hle n
  simp [oneWayRecoveryGame, scheme, masking, mask, winProb] at h1
  exact_mod_cast h1

-- Against the class whose only member never guesses, the zero bound shows one-wayness.
example : (oneWayAndUnpredictability (fun _ => scheme masking)
    (fun A => A = fun _ _ _ => PMF.pure none)).1 := by
  refine (oneWayAndUnpredictability (fun _ => scheme masking)
    (fun A => A = fun _ _ _ => PMF.pure none)).2.2.2.2.1.2 ?_
  rintro _ rfl
  refine ⟨0, Asymptotics.superpolynomialDecay_zero _ _, fun n => ?_⟩
  simp [oneWayRecoveryGame, scheme, masking, winProb]

private noncomputable def malformedKeyLeak : Bool → Bool → PMF (Option Bool) :=
  fun pk m => PMF.pure (if pk then none else some m)

-- At the malformed key `false`, a non-error ciphertext has probability one.
example (E : ((n : ℕ) → Bool → Option Bool → PMF (Option Bool)) → Prop) :
    ¬ (oneWayAndUnpredictability (fun _ => scheme malformedKeyLeak) E).2.2.2.1 := by
  intro h
  obtain ⟨ε, hε, hle⟩ :=
    (oneWayAndUnpredictability (fun _ => scheme malformedKeyLeak) E).2.2.2.2.2.2.2.1 h
  refine not_superpolynomialDecay_of_one_le (fun n => ?_) hε
  have h1 := hle n false true true
  simp [scheme, malformedKeyLeak] at h1
  exact_mod_cast h1

end Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityPackageTests
