/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.Modes
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Randomized CBC mode on bit strings

Randomized cipher block chaining (CBC) for a block cipher on `b`-bit blocks, with bitwise XOR and
messages of any number of whole blocks: `c₀` is uniform, `cⱼ = E(k, cⱼ₋₁ ⊕ mⱼ)` for
`1 ≤ j ≤ ℓ`, the ciphertext is `c₀ ‖ c₁ ‖ ⋯ ‖ c_ℓ`, and `mⱼ = D(k, cⱼ) ⊕ cⱼ₋₁`.

`Cslib.Crypto.Modes.cbcScheme ℓ` is CBC over any finite additive commutative group of blocks, on
messages of exactly `ℓ` blocks. This file takes that group to be `Fin b → Bool`, where Mathlib's
addition and subtraction are both bitwise XOR (`Bool.add_eq_xor`, `Bool.sub_eq_xor`), and joins
the schemes for all `ℓ` into one scheme on lists of blocks.

* `cbcXorBlocks p c₀ m` is the list `[c₁, …, c_ℓ]`, and `getElem_cbcXorBlocks` its recurrence.
* `cbcXorUnblocks q c₀ c` is the list `[m₁, …, m_ℓ]`, and `getElem_cbcXorUnblocks` its formula.
* `randomizedCbc E` is the encryption scheme; `randomizedCbc_correct` is its correctness.
* `randomizedCbc_enc_ofFn` and `randomizedCbc_dec_ofFn`: on `ℓ` blocks it is `cbcScheme ℓ E`.

A block cipher is a keyed permutation `BlockCipher K (Fin b → Bool)`, with `E(k, ·) = E k` and
`D(k, ·) = (E k).symm`. The scheme needs no efficiency or pseudorandomness assumption on it, and
nothing here says that CBC mode is secure. A family `F` of permutations of `b n`-bit blocks with
`κ n`-bit keys (`Cslib.Crypto.BlockCipher.CipherFamily κ b`) has the scheme `randomizedCbc (F n)`
at each parameter `n`.

A ciphertext is the pair of `c₀` and the list `[c₁, …, c_ℓ]`, so every ciphertext has a first
block. Messages are lists of whole blocks: there is no padding, and the empty message encrypts to
`c₀` alone. The length of a ciphertext reveals the length of its message, and the framework's CPA
game (`Cslib.Crypto.Framework.cpaGame`) does not ask for challenge messages of equal length, so a
security statement needs messages of a fixed length, as in `cbcScheme ℓ`, or a length condition.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  2023][boneh2023graduate] (not read; unverified)
* M. Bellare, A. Desai, E. Jokipii and P. Rogaway, *A Concrete Security Treatment of Symmetric
  Encryption*, FOCS 1997 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Modes

variable {b : ℕ}

/-! ### Chaining lists of blocks -/

/-- For any width `b`, block function `p`, first block `c₀` and list `m = [m₁, …, m_ℓ]` of `b`-bit
blocks, the list `[c₁, …, c_ℓ]` with `cⱼ = p (cⱼ₋₁ ⊕ mⱼ)`. It is `cbcChain` over the group of
`b`-bit blocks under bitwise XOR. The empty list is allowed. -/
def cbcXorBlocks (p : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (m : List (Fin b → Bool)) : List (Fin b → Bool) :=
  List.ofFn (cbcChain p c₀ m.length m.get)

/-- For any width `b`, block function `q`, first block `c₀` and list `c = [c₁, …, c_ℓ]` of `b`-bit
blocks, the list `[m₁, …, m_ℓ]` with `mⱼ = q cⱼ ⊕ cⱼ₋₁`. It is `cbcUnchain` over the group of
`b`-bit blocks under bitwise XOR. The empty list is allowed. -/
def cbcXorUnblocks (q : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (c : List (Fin b → Bool)) : List (Fin b → Bool) :=
  List.ofFn (cbcUnchain q c₀ c.length c.get)

@[simp] theorem length_cbcXorBlocks (p : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (m : List (Fin b → Bool)) : (cbcXorBlocks p c₀ m).length = m.length :=
  List.length_ofFn

@[simp] theorem length_cbcXorUnblocks (q : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (c : List (Fin b → Bool)) : (cbcXorUnblocks q c₀ c).length = c.length :=
  List.length_ofFn

@[simp] theorem cbcXorBlocks_nil (p : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool) :
    cbcXorBlocks p c₀ [] = [] :=
  rfl

@[simp] theorem cbcXorUnblocks_nil (q : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool) :
    cbcXorUnblocks q c₀ [] = [] :=
  rfl

@[simp] theorem cbcXorBlocks_cons (p : (Fin b → Bool) → Fin b → Bool) (c₀ a : Fin b → Bool)
    (m : List (Fin b → Bool)) :
    cbcXorBlocks p c₀ (a :: m) =
      p (fun i => c₀ i ^^ a i) :: cbcXorBlocks p (p fun i => c₀ i ^^ a i) m :=
  List.ofFn_succ

@[simp] theorem cbcXorUnblocks_cons (q : (Fin b → Bool) → Fin b → Bool) (c₀ a : Fin b → Bool)
    (c : List (Fin b → Bool)) :
    cbcXorUnblocks q c₀ (a :: c) = (fun i => q a i ^^ c₀ i) :: cbcXorUnblocks q a c :=
  List.ofFn_succ

private theorem cbcXorBlocks_ofFn (p : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool) :
    ∀ {ℓ : ℕ} (m : Fin ℓ → Fin b → Bool),
      cbcXorBlocks p c₀ (List.ofFn m) = List.ofFn (cbcChain p c₀ ℓ m)
  | 0, _ => rfl
  | ℓ + 1, m => by
    rw [List.ofFn_succ, cbcXorBlocks_cons, cbcXorBlocks_ofFn p _ fun i => m i.succ]
    exact (List.ofFn_succ (f := cbcChain p c₀ (ℓ + 1) m)).symm

private theorem cbcXorUnblocks_ofFn (q : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool) :
    ∀ {ℓ : ℕ} (c : Fin ℓ → Fin b → Bool),
      cbcXorUnblocks q c₀ (List.ofFn c) = List.ofFn (cbcUnchain q c₀ ℓ c)
  | 0, _ => rfl
  | ℓ + 1, c => by
    rw [List.ofFn_succ, cbcXorUnblocks_cons, cbcXorUnblocks_ofFn q _ fun i => c i.succ]
    exact (List.ofFn_succ (f := cbcUnchain q c₀ (ℓ + 1) c)).symm

/-- **The CBC recurrence.** For any block function `p`, first block `c₀` and list `m` of `b`-bit
blocks, and any index `j < m.length`, block `j + 1` of `c₀ :: cbcXorBlocks p c₀ m` is `p` of the
XOR of block `j` of that list with block `j` of `m`. Counting ciphertext blocks from zero and
message blocks from one, this is `cⱼ₊₁ = p (cⱼ ⊕ mⱼ₊₁)`. -/
theorem getElem_cbcXorBlocks (p : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (m : List (Fin b → Bool)) (j : ℕ) (hj : j < m.length) :
    (c₀ :: cbcXorBlocks p c₀ m)[j + 1]'(by simpa) =
      p fun i => ((c₀ :: cbcXorBlocks p c₀ m)[j]'(by simp; omega)) i ^^ m[j] i := by
  induction m generalizing c₀ j with
  | nil => simp at hj
  | cons a m ih =>
    cases j with
    | zero => simp
    | succ j =>
      generalize_proofs h₁ h₂ h₃
      revert h₁ h₂
      rw [cbcXorBlocks_cons]
      intro h₁ h₂
      exact ih (p fun i => c₀ i ^^ a i) j (by simpa using hj)

/-- **The CBC decryption formula.** For any block function `q`, first block `c₀` and list `c` of
`b`-bit blocks, and any index `j < c.length`, block `j` of `cbcXorUnblocks q c₀ c` is the XOR of `q`
of block `j` of `c` with block `j` of `c₀ :: c`, the block before it. Counting ciphertext blocks
from zero and message blocks from one, this is `mⱼ₊₁ = q cⱼ₊₁ ⊕ cⱼ`. -/
theorem getElem_cbcXorUnblocks (q : (Fin b → Bool) → Fin b → Bool) (c₀ : Fin b → Bool)
    (c : List (Fin b → Bool)) (j : ℕ) (hj : j < c.length) :
    (cbcXorUnblocks q c₀ c)[j]'(by simpa) =
      fun i => q c[j] i ^^ ((c₀ :: c)[j]'(by simp; omega)) i := by
  induction c generalizing c₀ j with
  | nil => simp at hj
  | cons a c ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih a j (by simpa using hj)

/-- For block functions `p` and `q` on `b`-bit blocks with `q (p x) = x` for every `x`, any first
block `c₀` and any list `m` of blocks, `cbcXorUnblocks q c₀` recovers `m` from
`cbcXorBlocks p c₀ m`. -/
theorem cbcXorUnblocks_cbcXorBlocks {p q : (Fin b → Bool) → Fin b → Bool}
    (h : ∀ x, q (p x) = x) (c₀ : Fin b → Bool) (m : List (Fin b → Bool)) :
    cbcXorUnblocks q c₀ (cbcXorBlocks p c₀ m) = m := by
  induction m generalizing c₀ with
  | nil => rfl
  | cons a m ih =>
    rw [cbcXorBlocks_cons, cbcXorUnblocks_cons, ih, h]
    congr 1
    funext i
    rw [Bool.xor_comm (c₀ i), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### The scheme -/

variable {K : Type*} [Fintype K] [Nonempty K]

/-- **CBC mode with a random initial value.** For a finite nonempty key type `K`, a block length `b`
and a block cipher `E` on `b`-bit blocks, that is, a permutation `E k` of `Fin b → Bool` for each
key `k`, generate a uniform key. To encrypt a list `m = [m₁, …, m_ℓ]` of `b`-bit blocks, of any
length `ℓ`, under `k`, draw a uniform block `c₀` and set `cⱼ = E k (cⱼ₋₁ ⊕ mⱼ)` for `1 ≤ j ≤ ℓ`;
the ciphertext `c₀ ‖ c₁ ‖ ⋯ ‖ c_ℓ` is the pair of `c₀` and the list `[c₁, …, c_ℓ]`. Decryption of
`c₀` and `[c₁, …, c_ℓ]` never fails and returns the blocks `mⱼ = D(k, cⱼ) ⊕ cⱼ₋₁`, where
`D(k, ·)` is the inverse permutation of `E k`.

Sources: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023][boneh2023graduate] (not read; unverified); M. Bellare, A. Desai, E. Jokipii and P. Rogaway,
*A Concrete Security Treatment of Symmetric Encryption*, FOCS 1997 (not read; unverified). -/
noncomputable def randomizedCbc (E : BlockCipher K (Fin b → Bool)) :
    Framework.SymmEncScheme (List (Fin b → Bool)) K ((Fin b → Bool) × List (Fin b → Bool)) where
  gen := Cslib.Probability.PMF.uniformOfFintype K
  enc k m := (Cslib.Probability.PMF.uniformOfFintype (Fin b → Bool)).map fun c₀ =>
    (c₀, cbcXorBlocks (E k) c₀ m)
  dec k c := some (cbcXorUnblocks (E k).symm c.1 c.2)

/-- For a finite nonempty key type `K`, a block cipher `E` on `b`-bit blocks, a key `k` and a list
`m` of blocks, the pair `(c₀, c)` is a possible ciphertext of `m` under `k` exactly when
`c = cbcXorBlocks (E k) c₀ m`; every block `c₀` is possible. -/
theorem mem_support_randomizedCbc_enc_iff (E : BlockCipher K (Fin b → Bool)) (k : K)
    (m : List (Fin b → Bool)) (c₀ : Fin b → Bool) (c : List (Fin b → Bool)) :
    (c₀, c) ∈ ((randomizedCbc E).enc k m).support ↔ c = cbcXorBlocks (E k) c₀ m := by
  refine (PMF.mem_support_map_iff _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨x, -, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    rfl
  · rintro rfl
    exact ⟨c₀, (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).2 (Finset.mem_univ _),
      rfl⟩

/-- **Correctness of randomized CBC mode.** For a finite nonempty key type `K` and a block cipher
`E` on `b`-bit blocks, decryption under any generated key recovers every message, of any number of
blocks, from each of its possible ciphertexts under that key. This is not a security statement. -/
theorem randomizedCbc_correct (E : BlockCipher K (Fin b → Bool)) :
    (randomizedCbc E).Correct := by
  intro k _ m ⟨c₀, c⟩ hc
  obtain rfl := (mem_support_randomizedCbc_enc_iff E k m c₀ c).1 hc
  exact congrArg some (cbcXorUnblocks_cbcXorBlocks (E k).symm_apply_apply c₀ m)

/-- For a finite nonempty key type `K`, a block cipher `E` on `b`-bit blocks, a key `k` and a
message `m` of `ℓ` blocks, encryption by `randomizedCbc E` is encryption by the fixed-length scheme
`cbcScheme ℓ E`, with the `ℓ` ciphertext blocks after the first one written as a list. -/
theorem randomizedCbc_enc_ofFn (E : BlockCipher K (Fin b → Bool)) (k : K) {ℓ : ℕ}
    (m : Fin ℓ → Fin b → Bool) :
    (randomizedCbc E).enc k (List.ofFn m) =
      ((cbcScheme ℓ E).enc k m).map fun c => (c.1, List.ofFn c.2) := by
  change PMF.map _ _ = (PMF.map _ _).map _
  rw [PMF.map_comp]
  congr 1
  funext c₀
  exact congrArg (Prod.mk c₀) (cbcXorBlocks_ofFn (E k) c₀ m)

/-- For a finite nonempty key type `K`, a block cipher `E` on `b`-bit blocks, a key `k`, a first
block `c₀` and `ℓ` further blocks `c`, decryption by `randomizedCbc E` is decryption by the
fixed-length scheme `cbcScheme ℓ E`, with the `ℓ` message blocks written as a list. -/
theorem randomizedCbc_dec_ofFn (E : BlockCipher K (Fin b → Bool)) (k : K) {ℓ : ℕ}
    (c₀ : Fin b → Bool) (c : Fin ℓ → Fin b → Bool) :
    (randomizedCbc E).dec k (c₀, List.ofFn c) =
      ((cbcScheme ℓ E).dec k (c₀, c)).map List.ofFn :=
  congrArg some (cbcXorUnblocks_ofFn (E k).symm c₀ c)

end Cslib.Crypto.Modes
