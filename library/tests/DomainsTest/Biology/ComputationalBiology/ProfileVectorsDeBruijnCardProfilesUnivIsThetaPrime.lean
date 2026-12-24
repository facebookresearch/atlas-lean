/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardProfilesUnivIsThetaPrime

/-!
# Unrestricted profile growth at the boundary cases

The unary alphabet gives exponent zero even for longer grams. For single-letter grams
there are no extra letters to append, and both bounds have exponent one over two letters.
-/

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
open WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted

example (k : ℕ) : IsThetaPrime (k + 1)
    (fun n => ((profiles (Finset.univ : Finset (Fin (k + 1) → Fin 1)) (n - k)).ncard : ℝ))
    (fun _ => 1) := by
  simpa using (card_profiles_univ_isThetaPrime 1 k (by decide)).1

example : IsThetaPrime 1
      (fun n => ((profiles (Finset.univ : Finset (Fin 1 → Fin 2)) n).ncard : ℝ))
      (fun n => (n : ℝ)) ∧
    IsThetaPrime 1
      (fun n => ((closedProfiles (Finset.univ : Finset (Fin 1 → Fin 2)) n).ncard : ℝ))
      (fun n => (n : ℝ)) := by
  simpa using card_profiles_univ_isThetaPrime 2 0 (by decide)

example : IsThetaPrime 2
    (fun n => ((profiles (Finset.univ : Finset (Fin 2 → Fin 2)) (n - 1)).ncard : ℝ))
    (fun n => (n : ℝ) ^ 2) :=
  (card_profiles_univ_isThetaPrime 2 1 (by decide)).1
