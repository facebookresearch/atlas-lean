/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Encoding
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Greedy combinatorial designs for the Nisan–Wigderson generator

Executable helpers for the greedy construction of combinatorial designs: the block of an
`ℓ`-bit mask, the greedy search over masks in increasing order, the design predicate, and the
bracketed encoding of a list of blocks. The construction's guarantee (the greedy family is a
design of the stated size, computed in time `2^{O(ℓ)}`) is proved in
`CSLibExt.Computability.Complexity.NisanWigdersonDesignConstruction`.

Sources: N. Nisan and A. Wigderson, "Hardness vs randomness", Journal of Computer and System
Sciences 49(2):149–167, 1994; S. Arora and B. Barak, Computational Complexity: A Modern
Approach, Cambridge University Press, 2009, Section 17.2.2, Definition 17.17 and
Lemmas 17.18–17.19.
-/

@[expose] public section

namespace Cslib.NisanWigdersonDesign

set_option autoImplicit false

/-- **Block of a mask.** For natural numbers `ℓ` and `k`, the block of `k` is the set of indices
`i < ℓ` whose bit in `k`, counting from the least significant bit `0`, is `1`: the subset of an
`ℓ`-element universe encoded by the low `ℓ` bits of `k`. Index `i : Fin ℓ` stands for the point
`i + 1` of `{1, …, ℓ}`. -/
def blockFromMask (ℓ k : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i => k.testBit i.val = true

/-- **Greedy design.** Run through the masks `k = 0, 1, …, 2 ^ ℓ - 1` in increasing order with a
list of accepted blocks, initially empty, and append the block of `k` when it has exactly `n`
elements and meets every block accepted so far in at most `a` elements. The result is the list
of the first `Nat.nthRoot 10 (2 ^ a)` accepted blocks, that is `⌊(2 ^ a) ^ (1 / 10)⌋` of them,
in acceptance order, or of all accepted blocks when there are fewer. The function is total: for
example, no block is accepted when `n > ℓ`, and the result is then empty. -/
def greedyDesign (ℓ n a : ℕ) : List (Finset (Fin ℓ)) :=
  ((List.range (2 ^ ℓ)).foldl (fun accepted k =>
    let S := blockFromMask ℓ k
    if S.card == n && accepted.all (fun T => decide ((S ∩ T).card ≤ a)) then
      accepted ++ [S]
    else accepted) []).take (Nat.nthRoot 10 (2 ^ a))

/-- **Combinatorial design.** A list `S` of subsets of an `ℓ`-element universe is an
`(ℓ, n, a)`-design when every block of the list has exactly `n` elements and any two blocks at
distinct indices of the list meet in at most `a` elements. The size of the design is the length
of the list: a block listed at two indices counts twice and must then meet itself in at most `a`
elements. -/
def IsDesign (ℓ n a : ℕ) (S : List (Finset (Fin ℓ))) : Prop :=
  (∀ i : Fin S.length, (S.get i).card = n) ∧
    ∀ i j : Fin S.length, i ≠ j → ((S.get i) ∩ (S.get j)).card ≤ a

instance (ℓ n a : ℕ) (S : List (Finset (Fin ℓ))) : Decidable (IsDesign ℓ n a S) := by
  unfold IsDesign
  infer_instance

/-- **Encoding of a list of blocks.** A list of subsets of `{0, …, ℓ - 1}` is encoded block by
block, in list order: each block becomes the symbol `bra`, then its `ℓ` membership bits (bit `i`
is `true` when `i` belongs to the block), then the symbol `ket`. Every block thus takes `ℓ + 2`
symbols, so the delimiters keep the block boundaries even when `ℓ = 0`: the empty list encodes
to no symbol and a list with one block to `ℓ + 2` symbols. -/
def encodeDesign (ℓ : ℕ) (S : List (Finset (Fin ℓ))) : List Computability.Γ' :=
  S.flatMap fun s =>
    [Computability.Γ'.bra] ++
      (List.ofFn fun i : Fin ℓ => Computability.Γ'.bit (decide (i ∈ s))) ++
        [Computability.Γ'.ket]

theorem length_encodeDesign (ℓ : ℕ) (S : List (Finset (Fin ℓ))) :
    (encodeDesign ℓ S).length = S.length * (ℓ + 2) := by
  induction S with
  | nil => simp [encodeDesign]
  | cons s S ih =>
    simp only [encodeDesign, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn] at ih ⊢
    rw [ih, Nat.succ_mul]
    omega

end Cslib.NisanWigdersonDesign
