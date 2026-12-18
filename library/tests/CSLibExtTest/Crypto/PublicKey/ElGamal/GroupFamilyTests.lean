/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.ElGamal.GroupFamily

/-!
# Tests for bitstring adversaries against ElGamal over a group family

One description, the group `C₃ = Multiplicative (ZMod 3)`, and candidate algorithms `F` whose
element encoding writes `x` as `toAdd x` ones, an injective encoding whose image contains no string
with a `false` bit.
* `ddhDistinguisher` runs the bitstring function on `1ⁿ`, the description, the three encodings and
  the coin bits in order.
* `cpaAdversary` draws uniform coin bits. Its first stage reads the encoding of an element as that
  element, whichever pair of encodings the chooser returns, and reads a string that encodes no
  element, `[false]`, as `1`. Its second stage runs the guesser on the encodings of the public key
  and of both ciphertext components.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKeyTests.ElGamalGroupFamily

open Cslib.Crypto.PublicKey.Families (GroupFamilyAlgorithms)
open Cslib.Crypto.PublicKey.ElGamal.GroupFamily

-- The group `ZMod 3`, written multiplicatively.
local notation "C₃" => Multiplicative (ZMod 3)

/-- Candidate algorithms with one description and the group `C₃`, encoding `x` as `toAdd x`
ones. Only the element encoding matters here. -/
private noncomputable def F : GroupFamilyAlgorithms Unit fun _ => C₃ where
  encode _ x := List.replicate (Multiplicative.toAdd x).val true
  sample _ := ()
  randomBits := 0
  generator _ := [true]
  order _ := 3
  multiply p := p.2.1 ++ p.2.2
  invert p := p.2
  equal p := decide (p.2.1 = p.2.2)

private theorem encode_injective : Function.Injective (F.encode ()) := by decide

private theorem not_mem_range_false : ¬∃ x, F.encode () x = [false] := by decide

/-- The distinguisher runs the bitstring function on the unary parameter, the description, the
three encodings and the coin bits. -/
example (dist : List Bool × Unit × (List Bool × List Bool × List Bool) × List Bool → Bool)
    (x y z : C₃) (r : Fin (Polynomial.eval 2 (Polynomial.C 2 : Polynomial ℕ)) → Bool) :
    ddhDistinguisher F (Polynomial.C 2) dist 2 () x y z r =
      dist ([true, true], (), (F.encode () x, F.encode () y, F.encode () z), List.ofFn r) :=
  rfl

/-- The adversary draws uniform coin bits. -/
example (chooser : List Bool × Unit × List Bool × List Bool → List Bool × List Bool)
    (guesser : List Bool × Unit × List Bool × (List Bool × List Bool) × List Bool → Bool)
    (n : ℕ) :
    (cpaAdversary F (Polynomial.C 1) chooser guesser n ()).coins =
      Cslib.Probability.PMF.uniformOfFintype _ :=
  rfl

/-- Strings that encode elements are read as those elements. -/
example (guesser : List Bool × Unit × List Bool × (List Bool × List Bool) × List Bool → Bool)
    (u : C₃) (r : Fin (Polynomial.eval 3 (Polynomial.C 1 : Polynomial ℕ)) → Bool) :
    (cpaAdversary F (Polynomial.C 1)
        (fun _ => (F.encode () (Multiplicative.ofAdd 2), F.encode () (Multiplicative.ofAdd 1)))
        guesser 3 ()).choose u r =
      (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) := by
  simp only [cpaAdversary, encode_injective.extend_apply, id]

/-- A string that encodes no element is read as `1`. -/
example (guesser : List Bool × Unit × List Bool × (List Bool × List Bool) × List Bool → Bool)
    (u : C₃) (r : Fin (Polynomial.eval 3 (Polynomial.C 1 : Polynomial ℕ)) → Bool) :
    (cpaAdversary F (Polynomial.C 1) (fun _ => ([false], F.encode () (Multiplicative.ofAdd 1)))
        guesser 3 ()).choose u r =
      (1, Multiplicative.ofAdd 1) := by
  simp only [cpaAdversary, Function.extend_apply' _ _ _ not_mem_range_false,
    encode_injective.extend_apply, id, Pi.one_apply]

/-- The guesser sees the encodings of the public key and of both ciphertext components. -/
example (chooser : List Bool × Unit × List Bool × List Bool → List Bool × List Bool)
    (guesser : List Bool × Unit × List Bool × (List Bool × List Bool) × List Bool → Bool)
    (u w₁ w₂ : C₃) (r : Fin (Polynomial.eval 1 (Polynomial.C 1 : Polynomial ℕ)) → Bool) :
    (cpaAdversary F (Polynomial.C 1) chooser guesser 1 ()).guess u (w₁, w₂) r =
      guesser ([true], (), F.encode () u, (F.encode () w₁, F.encode () w₂), List.ofFn r) :=
  rfl

end Cslib.Crypto.PublicKeyTests.ElGamalGroupFamily
