/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Primitives.PRG.Asymptotic
public import CSLibExt.Crypto.Protocols.Commitment.Naor

/-!
# Security of Naor's bit commitment

This file states the computational-hiding and statistical-binding guarantees of Naor's
commitment from a pseudorandom generator. The hiding game lets a potentially malicious receiver
choose the public mask while retaining private state. The binding failure event is
information-theoretic: an honest uniform mask admits openings of one commitment to both bits.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.Naor

open Cslib.Crypto.Framework
open Cslib.Crypto.PRG
open Cslib.Probability.PMF (uniformOfFintype)

/-- A receiver in the hiding game for Naor's commitment. From private coins it chooses the public
mask, keeps those coins as state, and guesses the committed bit from the commitment. -/
structure HidingAdversary (n : ℕ) (R : Type*) where
  /-- The receiver's private randomness and retained state. -/
  coins : PMF R
  /-- The public receiver mask chosen from the retained state. -/
  mask : R → BitString (3 * n)
  /-- The receiver's guess from its retained state and the commitment. -/
  guess : R → BitString (3 * n) → Bool

/-- The hiding experiment for Naor's commitment: the receiver chooses its mask, a fair bit and a
uniform seed are sampled, and the receiver wins exactly when it guesses the bit from the resulting
commitment. -/
noncomputable def hidingGame {n : ℕ} {R : Type*}
    (G : PRG.Generator (BitString n) (BitString (3 * n))) (A : HidingAdversary n R) : PMF Bool :=
  A.coins.bind fun r => fairCoin.bind fun b =>
    (((protocol G).2 (A.mask r)).commit b).map fun cs => A.guess r cs.1 == b

/-- The PRG distinguisher induced by a receiver in the hiding game. Given a putative generator
output `y`, it runs the receiver with a fair challenge bit and uses `y` as the unmasked commitment
or `y XOR R` as the masked commitment. -/
noncomputable def hidingReduction {n : ℕ} {R : Type*}
    (A : HidingAdversary n R) : PRG.Adversary (BitString (3 * n)) := fun y =>
  A.coins.bind fun r => fairCoin.map fun b =>
    A.guess r (if b then fun i => Bool.xor (y i) (A.mask r i) else y) == b

/-- A receiver mask is double-openable when one commitment admits a valid opening to both bits
under Naor's commitment scheme. -/
def DoubleOpenable {n : ℕ} (G : PRG.Generator (BitString n) (BitString (3 * n)))
    (R : BitString (3 * n)) : Prop :=
  ∃ c : BitString (3 * n), ∃ s₀ s₁ : BitString n,
    ((protocol G).2 R).Accepts false c s₀ ∧ ((protocol G).2 R).Accepts true c s₁

/-- The information-theoretic binding-failure experiment: sample the honest receiver's mask
uniformly and test whether it is double-openable. -/
noncomputable def bindingFailureGame {n : ℕ}
    (G : PRG.Generator (BitString n) (BitString (3 * n))) : PMF Bool := by
  classical
  exact (uniformOfFintype (BitString (3 * n))).map fun R => decide (DoubleOpenable G R)

/-- **Naor's commitment is computationally hiding and statistically binding.** Let `G n` map
`n`-bit seeds to `3n`-bit strings. Assume that the generator family is pseudorandom against
`PRGAdmissible`, and that every receiver family admitted by `HidingAdmissible` induces an admitted
PRG distinguisher through `hidingReduction`. Then every such receiver has negligible guessing
advantage even though it chooses the public mask adversarially and retains private state.

For every positive `n`, an honest uniform mask is double-openable with probability strictly below
`2⁻ⁿ`. This is the statistical-binding guarantee: a double opening requires the mask to equal
`G(s₀) XOR G(s₁)`, while fewer than `2^(2n)` distinct such masks occur among the `2^(3n)` masks.
The hypothesis `_hHiding` records that the receiver class is nonempty; the logical reduction does
not otherwise need it.

Source: M. Naor, *Bit Commitment Using Pseudorandomness*, Journal of Cryptology 4(2), 1991,
Section 3. -/
theorem_wanted computationallyHiding_statisticallyBinding
    {R : ℕ → Type*} [∀ n, Nonempty (R n)]
    (G : PRG.Family (fun n => BitString n) (fun n => BitString (3 * n)))
    (PRGAdmissible : (∀ n, PRG.Adversary (BitString (3 * n))) → Prop)
    (HidingAdmissible : ((n : ℕ) → HidingAdversary n (R n)) → Prop)
    (_hHiding : ∃ A, HidingAdmissible A)
    (hReduction : ∀ A, HidingAdmissible A →
      PRGAdmissible fun n => hidingReduction (A n))
    (hG : G.Secure PRGAdmissible) :
    AsymptoticallySecure
      (fun n A => guessAdvantage (hidingGame (G n) A)) HidingAdmissible ∧
      ∀ n, 0 < n → winProb (bindingFailureGame (G n)) < (2 : ℝ)⁻¹ ^ n

end Cslib.Crypto.Protocols.Commitment.Naor
