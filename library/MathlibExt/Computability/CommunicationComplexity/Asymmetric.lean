/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized

/-!
# Asymmetric communication

The bits Alice and Bob send along a protocol, deterministic and public-coin `[a, b]`-protocols,
and `1`-rectangles of a Boolean function.

Source: P. B. Miltersen, N. Nisan, S. Safra, and A. Wigderson, "On Data Structures and
Asymmetric Communication Complexity", Journal of Computer and System Sciences 57(1) (1998),
37–49.
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Bits sent by Alice and Bob.** The numbers of bits sent by Alice and Bob, respectively, on
an input pair. -/
def Protocol.bitsSent {X Y : Type*} : Protocol X Y → X → Y → ℕ × ℕ
  | .output _, _, _ => (0, 0)
  | .alice g p₀ p₁, x, y =>
      let c := if g x then p₁.bitsSent x y else p₀.bitsSent x y
      (c.1 + 1, c.2)
  | .bob g p₀ p₁, x, y =>
      let c := if g y then p₁.bitsSent x y else p₀.bitsSent x y
      (c.1, c.2 + 1)

/-- **Deterministic `[a, b]`-protocol.** A deterministic protocol in which, on every input, Alice
sends at most `a` bits and Bob sends at most `b` bits. -/
def Protocol.IsABProtocol {X Y : Type*} (p : Protocol X Y) (a b : ℕ) : Prop :=
  ∀ x y, (p.bitsSent x y).1 ≤ a ∧ (p.bitsSent x y).2 ≤ b

/-- **Public-coin `[a, b]`-protocol.** A public-coin protocol that is an `[a, b]`-protocol for
every shared random string. -/
def PublicCoinProtocol.IsABProtocol {X Y R : Type*}
    (P : PublicCoinProtocol X Y R) (a b : ℕ) : Prop :=
  ∀ r, (P.run r).IsABProtocol a b

/-- **`1`-rectangle of a Boolean function.** A rectangle `A × B` on which the Boolean function
`f` is identically `true`. -/
def IsOneRectangle {X Y : Type*} (f : X → Y → Bool) (A : Set X) (B : Set Y) : Prop :=
  Set.EqOn (Function.uncurry f) (fun _ => true) (A ×ˢ B)

end MathlibExt.Computability.CommunicationComplexity
