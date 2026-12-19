/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.Lattice.GadgetMatrix
public import CSLibExt.Crypto.PublicKey.MLKEM.Compression

/-!
# The Gentry–Sahai–Waters (GSW) encryption scheme

The algorithms of the GSW scheme for bit messages at modulus `q = 2 ^ w`, written with the gadget
matrix `G = gadgetMatrix (n + 1) w` of `CSLibExt.Crypto.PublicKey.Lattice.GadgetMatrix` and with
`G⁻¹` the rowwise bit decomposition. Ciphertexts are square matrices indexed by
`Fin (n + 1) × Fin w`, a set of `N = (n + 1) * w` indices.

* `bitDecompRows`: the rowwise bit decomposition `G⁻¹`.
* `publicMatrix`, `secretVector`, `keyGen`: the LWE public matrix `A = [B t + e | B]`, the secret
  vector `s = (1, -t)`, and key generation with uniform `B`, `t` and errors drawn from `χ`.
* `encryptWith`, `encrypt`: encryption `C = G⁻¹(μ Gᵀ + R A)` with a binary coin matrix `R`, and
  its distribution for a uniform `R`.
* `decrypt`: half-modulus decoding of the row indexed by the first coordinate and the top bit.
* `nand`, `const`: homomorphic NAND `G⁻¹(Gᵀ - C₁ C₂ Gᵀ)` and the constant ciphertext `G⁻¹(μ Gᵀ)`.

The theorems give the identities behind the scheme: `G⁻¹` does not change a product with `Gᵀ`,
`A s = e`, and the approximate eigenvector relation `C (Gᵀ s) = μ (Gᵀ s) + R e`. They are exact
identities in `ℤ_q` and carry no bound on the error `R e`; the module states no correctness or
security result.

The definitions take any `n`, `m` and `w`, including `n = 0`, `m = 0` and `w = 0` (this
module's convention). The source works with an arbitrary modulus `q`, `⌊log₂ q⌋ + 1` bits and
messages in `ℤ_q`; here `q = 2 ^ w`, `w` bits suffice for the canonical representatives, and
messages are bits. The source writes ciphertexts as `Flatten(μ I_N + BitDecomp(R A))`; for a
matrix `X` with `N` columns, `Flatten(X)` is `G⁻¹(X Gᵀ)`, which gives the forms above.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§1.3, pp. 79–81; §3.1,
  pp. 84–85; §3.2, p. 85; §3.3, pp. 86–87)][gentry2013homomorphic].
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Lattice.GSW

open Cslib.Crypto.PublicKey.Assumptions Cslib.Crypto.PublicKey.MLKEM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix

variable {n m w : ℕ}

/-- **Rowwise bit decomposition.** For a matrix `M` over `ℤ/(2^w)` with rows indexed by any
type and `ℓ` columns, `G⁻¹(M)` replaces each row by its width-`w` bit decomposition (`bitDecomp`):
entry `(i, (k, j))` is the `j`th binary bit, least significant first, of the canonical
representative of `M i k`, so every entry is `0` or `1` (`bitDecomp_eq_zero_or_eq_one`). The
result has no columns if `ℓ = 0` or `w = 0`.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*
(§1.3, pp. 80–81)][gentry2013homomorphic], `BitDecomp` applied to each row, with `w` bits in
place of `⌊log₂ q⌋ + 1` (this definition's convention for `q = 2^w`). -/
def bitDecompRows {ι : Type*} {ℓ : ℕ} (M : Matrix ι (Fin ℓ) (ZMod (2 ^ w))) :
    Matrix ι (Fin ℓ × Fin w) (ZMod (2 ^ w)) :=
  Matrix.of fun i ↦ bitDecomp (M i)

/-- **GSW public matrix.** For `B ∈ ℤ_q^{m × n}`, `t ∈ ℤ_q^n` and `e ∈ ℤ_q^m` with `q = 2^w`, the
matrix `A = [B t + e | B] ∈ ℤ_q^{m × (n + 1)}`: row `i` is `(B t + e)_i` followed by row `i` of `B`.
For `n = 0` it is the single column `e`, and for `m = 0` it has no rows.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, PublicKeyGen,
p. 84)][gentry2013homomorphic]. -/
def publicMatrix (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
    (e : Fin m → ZMod (2 ^ w)) : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) :=
  Matrix.of fun i ↦ Matrix.vecCons ((B *ᵥ t + e) i) (B i)

/-- **GSW secret vector.** For `t ∈ ℤ_q^n` with `q = 2^w`, the vector
`s = (1, -t₁, …, -tₙ) ∈ ℤ_q^{n + 1}`. For `n = 0` it is `(1)`.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, SecretKeyGen,
p. 84)][gentry2013homomorphic]. -/
def secretVector (t : Fin n → ZMod (2 ^ w)) : Fin (n + 1) → ZMod (2 ^ w) :=
  Matrix.vecCons 1 (-t)

/-- **GSW key generation.** Let `q = 2^w` and let `χ` be a probability distribution on `ℤ_q`.
Key generation draws `B ∈ ℤ_q^{m × n}` and the LWE secret `t ∈ ℤ_q^n` uniformly and the error
`e ∈ ℤ_q^m` from `χ^m` (`lweErrors`), independently, and outputs the public matrix
`A = [B t + e | B]` (`publicMatrix`) and the secret vector `s = (1, -t)` (`secretVector`).

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, SecretKeyGen and
PublicKeyGen, p. 84)][gentry2013homomorphic]. The source chooses `n`, `q`, `χ` and `m` in Setup
(§3.1, p. 84); here they are arbitrary. The source's `χ` is a distribution on `ℤ` (§2.1,
Definition 1, p. 82), whose samples enter `b = B t + e` modulo `q`; here `χ` is a law on `ℤ_q`
directly, such as the reduction modulo `q` of a law on `ℤ` (this definition's convention). The
definition assumes no bound on the errors; the source's correctness argument assumes that the
error of the decrypted row has magnitude at most `q/8` and chooses `χ` so that this holds with
overwhelming probability (§3.1, p. 85). -/
noncomputable def keyGen (n m : ℕ) (χ : PMF (ZMod (2 ^ w))) :
    PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) × (Fin (n + 1) → ZMod (2 ^ w))) :=
  (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w)))).bind
    fun ω ↦ (lweErrors χ m).map fun e ↦ (publicMatrix ω.1 ω.2 e, secretVector ω.2)

/-- **GSW encryption with given coins.** Let `q = 2^w`, `N = (n + 1) w`, and let
`G = gadgetMatrix (n + 1) w`. For a public matrix `A ∈ ℤ_q^{m × (n + 1)}`, a bit `μ` and a binary
matrix `R ∈ {0,1}^{N × m}`, the ciphertext is the `N × N` matrix
`C = G⁻¹(μ Gᵀ + R A)` (`bitDecompRows`). Here `μ` and the entries of `R` are read as the residues
`0` and `1`. For `m = 0` the product `R A` is zero.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, Enc, p. 84; §1.3,
pp. 80–81; §3.2, p. 85)][gentry2013homomorphic], which writes
`C = Flatten(μ I_N + BitDecomp(R A))` for `μ ∈ ℤ_q` and observes that `BitDecomp⁻¹(C)` is
`μ BitDecomp⁻¹(I_N) + R A` and that `C` is its bit decomposition; `BitDecomp⁻¹(I_N)` is `Gᵀ`
here. The restriction to bits and to `q = 2^w` is this definition's. -/
def encryptWith (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : ZMod 2)
    (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w)) :=
  bitDecompRows (((μ.val : ℕ) : ZMod (2 ^ w)) • (gadgetMatrix (n + 1) w)ᵀ +
    R.map (fun b ↦ ((b.toNat : ℕ) : ZMod (2 ^ w))) * A)

/-- **GSW encryption.** Let `q = 2^w` and `N = (n + 1) w`. For a public matrix
`A ∈ ℤ_q^{m × (n + 1)}` and a bit `μ`, the distribution of `G⁻¹(μ Gᵀ + R A)` (`encryptWith`)
for a uniformly random binary matrix `R ∈ {0,1}^{N × m}`.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, Enc,
p. 84)][gentry2013homomorphic], restricted to bits and to `q = 2^w` as in `encryptWith`. -/
noncomputable def encrypt (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : ZMod 2) :
    PMF (Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w))) :=
  (uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)).map (encryptWith A μ)

/-- **GSW decryption.** Let `q = 2^w` with `w ≥ 1` and `G = gadgetMatrix (n + 1) w`. For a secret
vector `s ∈ ℤ_q^{n + 1}` and an `N × N` matrix `C`, take the row `c` of `C` indexed by the first
coordinate and the top bit `w - 1`, recompose it to `G c ∈ ℤ_q^{n + 1}`, pair it with `s`, and
decode the result `x` by one-bit compression (`coefficientCompression q 1`): the output is `1`
when the canonical representative `r` of `x` satisfies `q ≤ 4 r < 3 q`, and `0` otherwise (as
`half_modulus_bit_decoding` states). So a residue nearer to `2^(w-1)` than to `0` modulo `q`
gives `1` and one nearer to `0` gives `0`. For `w ≥ 2` there are two residues at equal distance,
`r = q/4` and `r = 3q/4`, and the endpoint rule above sends them to `1` and `0` respectively
(this definition's convention). For `w = 1` (`q = 2`) no residue is at equal distance and the
output is `r` itself. For `w = 0` there is no such row and the output is `0` (this definition's
convention).

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, Dec,
p. 84)][gentry2013homomorphic], which looks only at the first block of `v = Powersof2(s)`,
whose entries are `1, 2, …, 2^(ℓ-1)`, takes the row `i` whose entry `v_i = 2^i` there lies in
`(q/4, q/2]`, and outputs the rounding of `⟨C_i, v⟩ / v_i`. For `q = 2^w` the entry of the first
block in that interval is `2^(w-1)`, unique within that block (entries of other blocks need not
be powers of two), so the row is the one above, since `⟨c, Gᵀ s⟩ = ⟨G c, s⟩`. The source does
not say how its rounding treats ties. Decoding to a bit by one-bit compression, in place of the
source's rounded quotient, and the endpoint rule above are this definition's choices. -/
def decrypt (s : Fin (n + 1) → ZMod (2 ^ w))
    (C : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w))) : ZMod 2 :=
  if h : 0 < w then
    (coefficientCompression (2 ^ w) 1).1
      ((gadgetMatrix (n + 1) w *ᵥ C (0, ⟨w - 1, Nat.sub_lt h Nat.one_pos⟩)) ⬝ᵥ s)
  else 0

/-- **GSW homomorphic NAND.** Let `q = 2^w` and `G = gadgetMatrix (n + 1) w`. For `N × N`
matrices `C₁` and `C₂` over `ℤ_q`, the ciphertext `G⁻¹(Gᵀ - C₁ C₂ Gᵀ)` (`bitDecompRows`).

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.3, NAND,
pp. 86–87; §1.3, p. 81)][gentry2013homomorphic], which writes `Flatten(I_N - C₁ C₂)`, with
`Flatten(X) = BitDecomp(BitDecomp⁻¹(X))` rowwise; `BitDecomp⁻¹(X)` is `X Gᵀ` here. -/
def nand (C₁ C₂ : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w))) :
    Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w)) :=
  bitDecompRows ((gadgetMatrix (n + 1) w)ᵀ - C₁ * C₂ * (gadgetMatrix (n + 1) w)ᵀ)

/-- **GSW constant ciphertext.** Let `q = 2^w` and `G = gadgetMatrix (n + 1) w`. For a bit `μ`,
read as the residue `0` or `1`, the `N × N` ciphertext `G⁻¹(μ Gᵀ)` (`bitDecompRows`).

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.3, MultConst,
p. 86; §1.3, p. 81)][gentry2013homomorphic], the matrix `M_α = Flatten(α I_N)` for `α = μ`,
with `Flatten(X) = BitDecomp(BitDecomp⁻¹(X))` rowwise; `BitDecomp⁻¹(X)` is `X Gᵀ` here. -/
def const (μ : ZMod 2) : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1) × Fin w) (ZMod (2 ^ w)) :=
  bitDecompRows (((μ.val : ℕ) : ZMod (2 ^ w)) • (gadgetMatrix (n + 1) w)ᵀ)

/-- **Rowwise bit decomposition is undone by `Gᵀ`.** For a matrix `M` over `ℤ/(2^w)` with
`ℓ` columns, `G⁻¹(M) Gᵀ = M` for `G = gadgetMatrix ℓ w`, including at width zero.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§1.3, pp. 80–81, `BitDecomp⁻¹` as
the inverse of `BitDecomp`)][gentry2013homomorphic], in the transposed gadget form (derived
here). -/
theorem bitDecompRows_mul_transpose_gadgetMatrix {ι : Type*} {ℓ : ℕ}
    (M : Matrix ι (Fin ℓ) (ZMod (2 ^ w))) :
    bitDecompRows M * (gadgetMatrix ℓ w)ᵀ = M := by
  ext i k
  have h := congrFun (gadgetMatrix_mulVec_bitDecomp (M i)) k
  simp only [Matrix.mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bitDecompRows, Matrix.of_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- **Decryption of a decomposed matrix.** Let `q = 2^w` with `w ≥ 1`. For a secret vector
`s ∈ ℤ_q^{n + 1}` and an `N × (n + 1)` matrix `M` over `ℤ_q`, decrypting `G⁻¹(M)` decodes, by
one-bit compression, the pairing `⟨M_j, s⟩` of `s` with the row `M_j` of `M` indexed by the first
coordinate and the top bit `w - 1` (derived here from the definitions). -/
theorem decrypt_bitDecompRows (hw : 0 < w) (s : Fin (n + 1) → ZMod (2 ^ w))
    (M : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w))) :
    decrypt s (bitDecompRows M) =
      (coefficientCompression (2 ^ w) 1).1
        (M (0, ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩) ⬝ᵥ s) := by
  simp only [decrypt, hw, ↓reduceDIte]
  rw [show bitDecompRows M (0, ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩) =
    bitDecomp (M (0, ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩)) from rfl, gadgetMatrix_mulVec_bitDecomp]

/-- **The public matrix annihilates the secret vector up to the error.** For
`A = [B t + e | B]` and `s = (1, -t)` over `ℤ/(2^w)`, `A s = e`.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.1, PublicKeyGen, the remark,
p. 84)][gentry2013homomorphic]. -/
theorem publicMatrix_mulVec_secretVector (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (t : Fin n → ZMod (2 ^ w)) (e : Fin m → ZMod (2 ^ w)) :
    publicMatrix B t e *ᵥ secretVector t = e := by
  ext i
  simp only [Matrix.mulVec, publicMatrix, secretVector, Matrix.of_apply,
    Matrix.cons_dotProduct_cons, mul_one, dotProduct_neg, Pi.add_apply]
  rw [show B i ⬝ᵥ t = (B *ᵥ t) i from rfl]
  abel

/-- **GSW ciphertexts recompose to `μ Gᵀ + R A`.** For every public matrix `A`, bit `μ` and binary
coin matrix `R`, the ciphertext `C = G⁻¹(μ Gᵀ + R A)` satisfies `C Gᵀ = μ Gᵀ + R A`, where
`G = gadgetMatrix (n + 1) w` and `μ` and the entries of `R` are read as residues.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§3.2,
p. 85)][gentry2013homomorphic], `BitDecomp⁻¹(C) = μ · G + R · A`, whose `G = BitDecomp⁻¹(I_N)`
is `Gᵀ` here. -/
theorem encryptWith_mul_transpose_gadgetMatrix (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))
    (μ : ZMod 2) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    encryptWith A μ R * (gadgetMatrix (n + 1) w)ᵀ =
      ((μ.val : ℕ) : ZMod (2 ^ w)) • (gadgetMatrix (n + 1) w)ᵀ +
        R.map (fun b ↦ ((b.toNat : ℕ) : ZMod (2 ^ w))) * A :=
  bitDecompRows_mul_transpose_gadgetMatrix _

/-- **Approximate eigenvector relation.** Let `A = [B t + e | B]` and `s = (1, -t)` over
`ℤ/(2^w)`, and `G = gadgetMatrix (n + 1) w`. For every bit `μ` and binary coin matrix `R`, the
ciphertext `C = G⁻¹(μ Gᵀ + R A)` satisfies `C (Gᵀ s) = μ (Gᵀ s) + R e`, where `μ` and the entries
of `R` are read as residues. This is an identity in `ℤ_q` and carries no bound on `R e`.

Source: [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
Conceptually-Simpler, Asymptotically-Faster, Attribute-Based* (§1.3, p. 79; §3.1,
p. 85)][gentry2013homomorphic], `C · v = μ · v + R · e` for `v = Powersof2(s)`, which is
`Gᵀ s` here; the source bounds the error separately for correctness (§3.1, p. 85). -/
theorem encryptWith_mulVec_transpose_gadgetMatrix_mulVec_secretVector
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (t : Fin n → ZMod (2 ^ w))
    (e : Fin m → ZMod (2 ^ w)) (μ : ZMod 2) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
    encryptWith (publicMatrix B t e) μ R *ᵥ ((gadgetMatrix (n + 1) w)ᵀ *ᵥ secretVector t) =
      ((μ.val : ℕ) : ZMod (2 ^ w)) • ((gadgetMatrix (n + 1) w)ᵀ *ᵥ secretVector t) +
        R.map (fun b ↦ ((b.toNat : ℕ) : ZMod (2 ^ w))) *ᵥ e := by
  rw [Matrix.mulVec_mulVec, encryptWith_mul_transpose_gadgetMatrix, Matrix.add_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, publicMatrix_mulVec_secretVector]

/-- **The constant ciphertext is an encryption with zero coins.** For every public matrix `A`
and bit `μ`, `G⁻¹(μ Gᵀ)` equals `G⁻¹(μ Gᵀ + R A)` for the all-zero coin matrix `R` (derived
here from the definitions). -/
theorem const_eq_encryptWith (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) (μ : ZMod 2) :
    (const μ : Matrix (Fin (n + 1) × Fin w) _ _) = encryptWith A μ (fun _ _ ↦ false) := by
  have h : (Matrix.map (fun _ _ ↦ false : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
      fun b ↦ ((b.toNat : ℕ) : ZMod (2 ^ w))) = 0 := by
    ext i j
    change ((Bool.toNat false : ℕ) : ZMod (2 ^ w)) = 0
    simp
  simp only [const, encryptWith, h, Matrix.zero_mul, add_zero]

end Cslib.Crypto.PublicKey.Lattice.GSW
