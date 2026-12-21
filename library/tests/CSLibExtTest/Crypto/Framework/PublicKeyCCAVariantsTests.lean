/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.PublicKeyCCAVariants

/-!
# Tests for the chosen-ciphertext variant rounds
-/

@[expose] public section

namespace Cslib.Crypto.Framework.PublicKeyCCAVariantsTests

open Cslib.Crypto.Framework

variable (S : PKEScheme (List Bool) (List Bool) (List Bool) (List Bool)) (pk sk : List Bool)
  (b : Bool)

/-- With no fuel left, nothing is asked. -/
example (v : PubCCAVariant) (next : PubCCAView → Bool × Bool × List Bool × List Bool)
    (view : PubCCAView) :
    pubCCAVariantRounds v S pk sk b 5 next 0 view = PMF.pure view := rfl

/-- A halting request returns the view unchanged, transcript included. -/
example (v : PubCCAVariant) (view : PubCCAView) :
    pubCCAVariantRounds v S pk sk b 5 (fun _ => (false, true, [true], [false])) 3 view =
      PMF.pure view := by
  simp [pubCCAVariantRounds]

/-- A challenge pair of unequal lengths stops the rounds without encrypting. -/
example (v : PubCCAVariant) (view : PubCCAView) :
    pubCCAVariantRounds v S pk sk b 5 (fun _ => (true, true, [true], [true, false])) 3 view =
      PMF.pure view := by
  simp [pubCCAVariantRounds]

/-- A second challenge pair stops the single-challenge rounds. -/
example (rest : List (Bool × List Bool × List Bool × List Bool)) :
    pubCCAVariantRounds .single S pk sk b 5 (fun _ => (true, true, [true], [false])) 3
        ([], pk, [], (true, [false], [true], [true, true]) :: rest) =
      PMF.pure ([], pk, [], (true, [false], [true], [true, true]) :: rest) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges]

/-- In the non-adaptive variant, a decryption query after the challenge stops the rounds. -/
example :
    pubCCAVariantRounds .nonAdaptive S pk sk b 5 (fun _ => (true, false, [true], [])) 3
        ([], pk, [], [(true, [false], [true], [false, true])]) =
      PMF.pure ([], pk, [], [(true, [false], [true], [false, true])]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges]

/-- A challenge ciphertext submitted for decryption is answered with `⊥`, encoded `[false]`,
whatever the scheme decrypts it to. -/
example :
    pubCCAVariantRounds .single S pk sk b 5 (fun _ => (true, false, [false, true], [])) 1
        ([], pk, [], [(true, [false], [true], [false, true])]) =
      PMF.pure ([], pk, [],
        [(true, [false], [true], [false, true]), (false, [false, true], [], [false])]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges]

/-- Any other ciphertext is decrypted under the secret key, a failure encoded as `[false]` and a
message `m` as `true :: m`. -/
example (hdec : S.dec sk [true] = some [false, false]) :
    pubCCAVariantRounds .multiChallenge S pk sk b 5 (fun _ => (true, false, [true], [])) 1
        ([], pk, [], [(true, [false], [true], [false, true])]) =
      PMF.pure ([], pk, [],
        [(true, [false], [true], [false, true]), (false, [true], [], [true, false, false])]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges, hdec]

/-- With bit `true`, a first challenge pair of equal lengths is answered, in every variant, with an
encryption of its second message, recorded with its ciphertext. -/
example (v : PubCCAVariant) :
    pubCCAVariantRounds v S pk sk true 5 (fun _ => (true, true, [true], [false])) 1
        ([], pk, [], []) =
      (S.enc pk [false]).bind fun c => PMF.pure ([], pk, [], [(true, [true], [false], c)]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges, pick]

/-- The multi-challenge rounds admit a second challenge pair; with bit `false` it is answered with
an encryption of its first message. -/
example :
    pubCCAVariantRounds .multiChallenge S pk sk false 5 (fun _ => (true, true, [true], [false])) 1
        ([], pk, [], [(true, [false], [true], [true, true])]) =
      (S.enc pk [true]).bind fun c =>
        PMF.pure ([], pk, [],
          [(true, [false], [true], [true, true]), (true, [true], [false], c)]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges, pick]

/-- In the non-adaptive variant, a decryption query made before any challenge is answered with the
encoded decryption. -/
example (hdec : S.dec sk [true] = some [false]) :
    pubCCAVariantRounds .nonAdaptive S pk sk b 5 (fun _ => (true, false, [true], [])) 1
        ([], pk, [], []) = PMF.pure ([], pk, [], [(false, [true], [], [true, false])]) := by
  simp [pubCCAVariantRounds, PubCCAView.challenges, hdec]

end Cslib.Crypto.Framework.PublicKeyCCAVariantsTests
