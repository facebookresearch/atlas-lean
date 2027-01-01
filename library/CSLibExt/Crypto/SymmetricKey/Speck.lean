/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# The Speck round function

Speck is a family of block ciphers whose round uses only modular addition, rotation and exclusive
or. For a word size `k`, rotation amounts `α` and `β` and a round key `K`, a round maps a block
`(x, y)` of two `k`-bit words to `(x', y')`, where `x' = ((x ⋙ α) + y) ⊕ K` and
`y' = (y ⋘ β) ⊕ x'`. Words are `BitVec k`, so `+` and `-` are modulo `2 ^ k`; `⋙` and `⋘` are the
rotations `BitVec.rotateRight`, towards the least significant bit, and `BitVec.rotateLeft`, towards
the most significant bit, which read the amount modulo `k`.

Every round is a permutation of the block space, for all rotation amounts and round keys, so
`speckRound` is an `Equiv.Perm`, the permutation type of the block-cipher API
`Cslib.Crypto.Modes.BlockCipher K X := K → Equiv.Perm X`.

The key schedule, which derives the round keys from the cipher key by applying the round function
with the round index as key, is not defined here: `speckRounds` and `speck32Rounds` take the
round keys as given. No security property is stated.

## Main declarations

* `Cslib.Crypto.Speck.speckRound`: one Speck round, as a permutation of the block space.
* `Cslib.Crypto.Speck.speckRound_eq_iff`: the round as a recurrence on the two words.
* `Cslib.Crypto.Speck.speckRotationAmounts`: the rotation amounts at each word size.
* `Cslib.Crypto.Speck.speckRounds`, `Cslib.Crypto.Speck.speckRounds_eq_last`: rounds in sequence.
* `Cslib.Crypto.Speck.speck32Rounds`: the 22 rounds of Speck32/64.

## References

* Ray Beaulieu, Douglas Shors, Jason Smith, Stefan Treatman-Clark, Bryan Weeks and Louis Wingers,
  *Simon and Speck: Block Ciphers for the Internet of Things*, NIST Lightweight Cryptography
  Workshop 2015, Section 3 and Table 1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.Speck

variable {k : ℕ}

private theorem rotateLeft_rotateRight (x : BitVec k) (r : ℕ) :
    (x.rotateRight r).rotateLeft r = x := by
  ext i hi
  have hr : r % k < k := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  rw [BitVec.getElem_rotateLeft]
  split <;> rw [BitVec.getElem_rotateRight] <;> split <;> first | omega | (congr 1; omega)

private theorem rotateRight_rotateLeft (x : BitVec k) (r : ℕ) :
    (x.rotateLeft r).rotateRight r = x := by
  ext i hi
  have hr : r % k < k := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  rw [BitVec.getElem_rotateRight]
  split <;> rw [BitVec.getElem_rotateLeft] <;> split <;> first | omega | (congr 1; omega)

/-- **The Speck round function.** For a word size $k$, rotation amounts $\alpha$ and $\beta$ and a
round key $K \in \{0,1\}^k$, this is the permutation of the blocks $(x, y)$ of two $k$-bit words
given by
$$R_K(x, y) = \bigl(((x \ggg \alpha) \boxplus y) \oplus K,\
  (y \lll \beta) \oplus ((x \ggg \alpha) \boxplus y) \oplus K\bigr).$$
Here $\boxplus$ and $\boxminus$ are addition and subtraction modulo $2^k$, $\oplus$ is bitwise
exclusive or, and $\ggg$ and $\lll$ are the rotations right (towards the least significant bit) and
left (towards the most significant bit), with the amount read modulo $k$. The inverse permutation is
$$R_K^{-1}(x, y) = \bigl(((x \oplus K) \boxminus ((x \oplus y) \ggg \beta)) \lll \alpha,\
  (x \oplus y) \ggg \beta\bigr).$$
Every word size, every pair of rotation amounts and every round key is allowed.

Source: Ray Beaulieu, Douglas Shors, Jason Smith, Stefan Treatman-Clark, Bryan Weeks and Louis
Wingers, *Simon and Speck: Block Ciphers for the Internet of Things*, NIST Lightweight Cryptography
Workshop 2015, Section 3 (not read; unverified). -/
def speckRound (α β : ℕ) (K : BitVec k) : Equiv.Perm (BitVec k × BitVec k) where
  toFun p :=
    ((p.1.rotateRight α + p.2) ^^^ K, p.2.rotateLeft β ^^^ (p.1.rotateRight α + p.2) ^^^ K)
  invFun p :=
    (((p.1 ^^^ K) - (p.1 ^^^ p.2).rotateRight β).rotateLeft α, (p.1 ^^^ p.2).rotateRight β)
  left_inv := by
    rintro ⟨x, y⟩
    have h (a b : BitVec k) : a ^^^ K ^^^ (b ^^^ a ^^^ K) = b := by
      rw [show a ^^^ K ^^^ (b ^^^ a ^^^ K) = b ^^^ (a ^^^ a) ^^^ (K ^^^ K) by ac_rfl]
      simp only [BitVec.xor_self, BitVec.xor_zero]
    simp only [h, rotateRight_rotateLeft, BitVec.xor_assoc _ K K, BitVec.xor_self,
      BitVec.xor_zero, BitVec.add_sub_cancel, rotateLeft_rotateRight]
  right_inv := by
    rintro ⟨x, y⟩
    have h : x ^^^ y ^^^ x = y := by
      rw [BitVec.xor_comm x y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    simp only [rotateLeft_rotateRight, rotateRight_rotateLeft, BitVec.sub_add_cancel,
      BitVec.xor_assoc x K K, BitVec.xor_assoc (x ^^^ y), BitVec.xor_self, BitVec.xor_zero, h]

@[simp]
theorem speckRound_apply (α β : ℕ) (K x y : BitVec k) :
    speckRound α β K (x, y) =
      ((x.rotateRight α + y) ^^^ K, y.rotateLeft β ^^^ (x.rotateRight α + y) ^^^ K) :=
  rfl

@[simp]
theorem speckRound_symm_apply (α β : ℕ) (K x y : BitVec k) :
    (speckRound α β K).symm (x, y) =
      (((x ^^^ K) - (x ^^^ y).rotateRight β).rotateLeft α, (x ^^^ y).rotateRight β) :=
  rfl

/-- **The Speck round as a recurrence.** The Speck round with round key $K$ and rotation amounts
$\alpha$ and $\beta$ takes the block $(L, R)$ to $(L', R')$ exactly when
$L' = ((L \ggg \alpha) \boxplus R) \oplus K$ and $R' = (R \lll \beta) \oplus L'$. All words have
$k$ bits, $\boxplus$ is addition modulo $2^k$, $\oplus$ is bitwise exclusive or, and $\ggg$ and
$\lll$ are the rotations right and left, with the amount read modulo $k$. -/
theorem speckRound_eq_iff (α β : ℕ) (K L R L' R' : BitVec k) :
    speckRound α β K (L, R) = (L', R') ↔
      L' = (L.rotateRight α + R) ^^^ K ∧ R' = R.rotateLeft β ^^^ L' := by
  rw [speckRound_apply, Prod.mk.injEq, BitVec.xor_assoc]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **Rotation amounts of Speck.** At word size $k$, that is, block size $2k$, the pair
$(\alpha, \beta)$ of rotation amounts is $(7, 2)$ when $k = 16$ (block size $32$) and $(8, 3)$ at
every other $k$. The definition gives a value at every natural number $k$, including those that are
not the word size of a member of the Speck family.

Source: Ray Beaulieu, Douglas Shors, Jason Smith, Stefan Treatman-Clark, Bryan Weeks and Louis
Wingers, *Simon and Speck: Block Ciphers for the Internet of Things*, NIST Lightweight Cryptography
Workshop 2015, Section 3 (not read; unverified). -/
def speckRotationAmounts (k : ℕ) : ℕ × ℕ :=
  if k = 16 then (7, 2) else (8, 3)

/-- **Speck rounds in sequence.** For $r$ round keys $K_0, \dots, K_{r-1}$ of $k$ bits, this is the
permutation $R_{K_{r-1}} \circ \dots \circ R_{K_0}$ of the blocks of two $k$-bit words, where $R_K$
is the Speck round with rotation amounts $\alpha$ and $\beta$; the round with key $K_0$ is applied
first. With no round keys it is the identity. -/
def speckRounds (α β : ℕ) : {r : ℕ} → (Fin r → BitVec k) → Equiv.Perm (BitVec k × BitVec k)
  | 0, _ => Equiv.refl _
  | _ + 1, K => (speckRounds α β fun i => K i.castSucc).trans (speckRound α β (K (Fin.last _)))

/-- **States of a sequence of Speck rounds.** Let $K_0, \dots, K_{r-1}$ be $k$-bit round keys and
$s_0, \dots, s_r$ blocks of two $k$-bit words such that, for each $i < r$, the Speck round with
rotation amounts $\alpha$ and $\beta$ and key $K_i$ takes $s_i$ to $s_{i+1}$. Then these $r$ rounds
in sequence, the round with key $K_0$ first, take $s_0$ to $s_r$. -/
theorem speckRounds_eq_last (α β : ℕ) {r : ℕ} (K : Fin r → BitVec k)
    (s : Fin (r + 1) → BitVec k × BitVec k)
    (h : ∀ i : Fin r, s i.succ = speckRound α β (K i) (s i.castSucc)) :
    speckRounds α β K (s 0) = s (Fin.last r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := ih (fun i => K i.castSucc) (fun i => s i.castSucc) fun i => h i.castSucc
    rw [speckRounds, Equiv.trans_apply, ← Fin.succ_last, h]
    exact congrArg _ this

/-- **The rounds of Speck32/64.** Speck32/64 has block size $32$ and key size $64$. For $22$ round
keys $K_0, \dots, K_{21}$ of $16$ bits, this is the permutation of its blocks, pairs of $16$-bit
words, that applies the $22$ Speck rounds with keys $K_0, \dots, K_{21}$ in this order, with
rotation amounts $\alpha = 7$ and $\beta = 2$. The round keys are arbitrary here: the key schedule
that derives them from the $64$-bit key is not part of this definition.

Source: Ray Beaulieu, Douglas Shors, Jason Smith, Stefan Treatman-Clark, Bryan Weeks and Louis
Wingers, *Simon and Speck: Block Ciphers for the Internet of Things*, NIST Lightweight Cryptography
Workshop 2015, Section 3 and Table 1 (not read; unverified). -/
def speck32Rounds (K : Fin 22 → BitVec 16) : Equiv.Perm (BitVec 16 × BitVec 16) :=
  speckRounds 7 2 K

end Cslib.Crypto.Speck
