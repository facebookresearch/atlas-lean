/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomCodingBound
public import Mathlib.Topology.Instances.Real.Lemmas

public section

/-!
# Two-receiver discrete memoryless broadcast channels

A two-receiver discrete memoryless broadcast channel `W : α → PMF (γ₁ × γ₂)` has a finite input
alphabet `α` and, for each input letter, a probability mass function on pairs of output letters
from the finite alphabets `γ₁` and `γ₂`. It is used without memory and without feedback: the
probability of a pair of output words given an input word is the product of the single-use
probabilities, `RandomCodingBound.blockTransition` on the paired output alphabet, and receiver `j`
observes the `j`-th coordinate word.

A `BroadcastCode` of block length `n` with message sizes `M₁` and `M₂` has one encoder, which sees
both messages, and one decoder per receiver, which sees only that receiver's output word and
returns an estimate of its own message or `none`, the error symbol. `BroadcastCode.averageError`
is the probability, over uniformly distributed message pairs, that at least one decoder fails to
return its message. `broadcastAchievableRates` is the set of pairs of nonnegative rates, in bits
per channel use, for which codes with the message sizes `2 ^ ⌈n R₁⌉₊` and `2 ^ ⌈n R₂⌉₊` exist at
every block length `n ≥ 1` with average error tending to zero. `broadcastCapacityRegion` is the
closure of that set in `ℝ × ℝ`. These are the private-message versions, with no common message.

## References

* Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*,
  arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–33 (the message set `[1 : 2^a]`);
  Lecture Notes 3, pp. 3–2 to 3–3 (memoryless use of a channel without feedback);
  Lecture Notes 5, pp. 5–2 to 5–3 (the broadcast channel, its codes, average error
  probability, achievability and capacity region) and p. 5–5 (the private-message case, with
  rate `R₀ = 0` for the common message). <https://arxiv.org/abs/1001.3404v4>
* The layout of `BroadcastCode` and `BroadcastCode.averageError` follows
  `InformationTheory.MACCode` and `InformationTheory.MACCode.averageError` in
  `MathlibExt.InformationTheory.MultipleAccessCapacity`.
-/

namespace InformationTheory

open Filter Topology
open MathlibExt.InformationTheory.RandomCodingBound
open scoped BigOperators

/-- **Code for a two-receiver broadcast channel.** For a finite input alphabet `α`, finite output
alphabets `γ₁` and `γ₂`, a positive block length `n` and positive message sizes `M₁` and `M₂`, the
encoder maps each message pair to an input word of length `n`. Decoder `j` maps each output word
of length `n` over `γ_j` to an estimate of message `j`, or to `none`, the error symbol. The
encoder need not be injective.

Source: Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*,
arXiv:1001.3404v4 (2010), Lecture Notes 5, pp. 5–2 to 5–3 (the channel and its codes), with
the common message removed as on p. 5–5. -/
structure BroadcastCode (α γ₁ γ₂ : Type*) [Finite α] [Finite γ₁] [Finite γ₂] (n M₁ M₂ : ℕ) where
  /-- The block length is positive. -/
  blocklength_pos : 0 < n
  /-- Receiver 1 has at least one possible message. -/
  messages₁_pos : 0 < M₁
  /-- Receiver 2 has at least one possible message. -/
  messages₂_pos : 0 < M₂
  /-- The encoder, which sees both messages. -/
  encode : Fin M₁ × Fin M₂ → Fin n → α
  /-- Decoder 1, which sees only the first receiver's output word; `none` is the error symbol. -/
  decode₁ : (Fin n → γ₁) → Option (Fin M₁)
  /-- Decoder 2, which sees only the second receiver's output word; `none` is the error symbol. -/
  decode₂ : (Fin n → γ₂) → Option (Fin M₂)

variable {α γ₁ γ₂ : Type*} [Finite α] [Fintype γ₁] [Fintype γ₂]

namespace BroadcastCode

/-- **Average error probability of a broadcast code.** For a memoryless broadcast channel `W`
with finite alphabets, sum, for each message pair `m`, the block probabilities, given the input
word `c.encode m`, of the pairs of output words `y` on which decoder 1 does not return `m.1` from
the first coordinate word or decoder 2 does not return `m.2` from the second, and divide by the
`M₁ * M₂` equally likely message pairs.

Source: Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*,
arXiv:1001.3404v4 (2010) (Lecture Notes 3, pp. 3–2 to 3–3, for the block probabilities of
memoryless use without feedback; Lecture Notes 5, p. 5–3). -/
noncomputable def averageError {n M₁ M₂ : ℕ} (c : BroadcastCode α γ₁ γ₂ n M₁ M₂)
    (W : α → PMF (γ₁ × γ₂)) : ℝ :=
  (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ₁ × γ₂,
      if c.decode₁ (fun i => (y i).1) = some m.1 ∧ c.decode₂ (fun i => (y i).2) = some m.2
      then 0 else blockTransition W (c.encode m) y) / ((M₁ : ℝ) * M₂)

/-- **The average error probability as a sum.** It is the sum over message pairs and output
word pairs that `averageError` is defined by: the block probability counts exactly when at least
one of the two decoders misses its message, and the total is divided by `M₁ * M₂`. -/
theorem averageError_eq {n M₁ M₂ : ℕ} (c : BroadcastCode α γ₁ γ₂ n M₁ M₂)
    (W : α → PMF (γ₁ × γ₂)) :
    c.averageError W =
      (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ₁ × γ₂,
        if c.decode₁ (fun i => (y i).1) = some m.1 ∧ c.decode₂ (fun i => (y i).2) = some m.2
        then 0 else blockTransition W (c.encode m) y) / ((M₁ : ℝ) * M₂) := by
  rw [averageError]

end BroadcastCode

/-- **Achievable rate pairs of a two-receiver broadcast channel.** For a memoryless broadcast
channel `W` with finite alphabets, a pair `R = (R₁, R₂)` of nonnegative real rates is achievable
when there are codes `c n`, one for each block length `n + 1 ≥ 1`, with message sizes
`2 ^ ⌈(n + 1) R₁⌉₊` and `2 ^ ⌈(n + 1) R₂⌉₊`, whose average error probabilities tend to zero.

Source: Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*,
arXiv:1001.3404v4 (2010), Lecture Notes 1, p. 1–33 (the message set `[1 : 2^a]` has
`2 ^ ⌈a⌉` elements), and Lecture Notes 5, p. 5–3 (achievable rates), with the common message
removed as on p. 5–5. -/
def broadcastAchievableRates (W : α → PMF (γ₁ × γ₂)) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ c : (n : ℕ) → BroadcastCode α γ₁ γ₂ (n + 1) (2 ^ ⌈((n + 1 : ℕ) : ℝ) * R.1⌉₊)
      (2 ^ ⌈((n + 1 : ℕ) : ℝ) * R.2⌉₊),
      Tendsto (fun n => (c n).averageError W) atTop (𝓝 0)}

/-- **Membership in the achievable rate pairs.** A pair is achievable exactly when both rates are
nonnegative and some sequence of codes, one for each block length `n + 1`, with message sizes
`2 ^ ⌈(n + 1) R₁⌉₊` and `2 ^ ⌈(n + 1) R₂⌉₊`, has average error probability tending to zero. -/
theorem mem_broadcastAchievableRates_iff {W : α → PMF (γ₁ × γ₂)} {R : ℝ × ℝ} :
    R ∈ broadcastAchievableRates W ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        ∃ c : (n : ℕ) → BroadcastCode α γ₁ γ₂ (n + 1) (2 ^ ⌈((n + 1 : ℕ) : ℝ) * R.1⌉₊)
          (2 ^ ⌈((n + 1 : ℕ) : ℝ) * R.2⌉₊),
          Tendsto (fun n => (c n).averageError W) atTop (𝓝 0) :=
  Iff.rfl

/-- **Private-message capacity region of a two-receiver broadcast channel.** For a memoryless
broadcast channel `W` with finite alphabets, the closure in `ℝ × ℝ` of its achievable rate pairs.

Source: Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*,
arXiv:1001.3404v4 (2010), Lecture Notes 5, p. 5–3 (the capacity region), and p. 5–5
(the private-message case). -/
def broadcastCapacityRegion (W : α → PMF (γ₁ × γ₂)) : Set (ℝ × ℝ) :=
  closure (broadcastAchievableRates W)

/-- **The capacity region equals the closure of the achievable pairs.** This restates the definition
of `broadcastCapacityRegion`. -/
theorem broadcastCapacityRegion_eq (W : α → PMF (γ₁ × γ₂)) :
    broadcastCapacityRegion W = closure (broadcastAchievableRates W) := by
  rw [broadcastCapacityRegion]

end InformationTheory
