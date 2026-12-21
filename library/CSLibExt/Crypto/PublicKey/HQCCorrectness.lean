/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.HQC

/-!
# Decryption correctness of HQC

For honestly generated HQC-PKE keys and ciphertexts, the word that decryption passes to the
decoder is the codeword of the message plus the truncation of the error
$e' = x r_2 - r_1 y + e$. So decryption returns the message when that truncated error is within
the decoding radius, and decryption fails at most as often as the decoder fails on the codeword
plus the truncated error.

## Main statements

* `Cslib.Crypto.HQC.Specification.decryption_correctness`: the decoder input, decryption within
  the decoding radius, and the bound on the probability of a decryption failure.

## References

* [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, version 5.1 (§3.6, p. 40; §6.2.2,
  pp. 64–65)][gaborit2026hqc]
-/

@[expose] public section

namespace Cslib.Crypto.HQC

open CodingTheory

variable {n l : ℕ}

-- The word that decryption passes to the decoder, for the public key `(h, x + h y)`, the secret
-- key `y` and the ciphertext of `encoded` with coins `r₁, r₂, e`: multiplication in a cyclic model
-- is the ring multiplication of `CyclicRing n` carried over by `R.coordinates`, so the terms
-- `h y r₂` cancel.
theorem encryptionCoins_sub_truncate_mul (R : CyclicModel n) (hln : l ≤ n) (encoded : Word l)
    (h x y r₁ r₂ e : Word n) :
    (encryptionCoins R hln encoded (h, x + R.mul h y) r₁ r₂ e).2 -
        truncate hln (R.mul (encryptionCoins R hln encoded (h, x + R.mul h y) r₁ r₂ e).1 y) =
      encoded + truncate hln (R.mul x r₂ - R.mul r₁ y + e) := by
  have hadd : ∀ a b c : Word n, R.mul (a + b) c = R.mul a c + R.mul b c := fun a b c => by
    simp only [CyclicModel.mul, map_add, add_mul]
  have hcomm : R.mul (R.mul h y) r₂ = R.mul (R.mul h r₂) y := by
    simp only [CyclicModel.mul, AddEquiv.symm_apply_apply, mul_right_comm]
  funext i
  simp only [encryptionCoins, hadd, hcomm, truncate, pad, Pi.add_apply, Pi.sub_apply,
    Fin.val_castLE, i.isLt, dite_true, Fin.eta]
  ring

/-- **Decryption correctness of HQC.** Let $\mathcal{R} = \mathbb{F}_2[X]/(X^n - 1)$, with the words
of length $n$ over $\mathbb{F}_2$ as coordinates. Let $\mathbf{G}$ be the generator matrix of the
public code, of length $n_1 n_2 \le n$, whose decoder corrects every error of Hamming weight at most
$\Delta$, and let $\mathrm{trunc}$ keep the first $n_1 n_2$ coordinates of a word. Take an HQC-PKE
scheme over these data with weights $w$, $w_r$ and $w_e$, a message $m$, a key pair with public key
$(h, s)$, where $s = x + h y$, and secret key $y$, and the ciphertext $(u, v)$ of $m$ with coins
$r_1, r_2, e$, where $u = r_1 + h r_2$ and $v = \mathrm{trunc}(m\mathbf{G} + s r_2 + e)$, with
$m\mathbf{G}$ padded with zeros to length $n$. Then the word $v - \mathrm{trunc}(u y)$ that
decryption passes to the decoder is $m\mathbf{G} + \mathrm{trunc}(e')$ with
$e' = x r_2 - r_1 y + e$, and if $\mathrm{trunc}(e')$ has Hamming weight at most $\Delta$,
decryption returns $m$. Consequently, the probability that decrypting an encryption of $m$ under a
freshly generated key pair does not return $m$ is at most the probability that the decoder does not
return $m$ on $m\mathbf{G} + \mathrm{trunc}(e')$, where $x$ and $y$ are drawn uniformly among the
words of weight $w$, $r_1$ and $r_2$ among those of weight $w_r$, and $e$ among those of weight
$w_e$, all independently.

The decoder-input identity holds for every cyclic model and all words $h, x, y, r_1, r_2, e$; the
received-word identity recorded in the HQC-PKE specification follows from it.

The source's version (Gaborit et al., §3.6, p. 40) asks that the untruncated error $e'$ have
Hamming weight at most $\Delta$; since $\mathrm{trunc}(e')$ has weight at most that of $e'$, it
implies the condition here.

Source: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, version 5.1 (§3.6, the correctness
paragraph, p. 40; §6.2.2, Definition 6.2.1 and the discussion after it,
pp. 64–65)][gaborit2026hqc]. -/
theorem Specification.decryption_correctness {F : Type*} [Field F] [Fintype F]
    {n₁ n₂ k d : ℕ} {R : CyclicModel n} {P : Parameters n} {C : PublicCode F n₁ n₂ k d}
    {hln : n₁ * n₂ ≤ n} (S : Specification R P C hln) (m : Word k) :
    (∀ h x y r₁ r₂ e : Word n,
      (encryptionCoins R hln (LinearCode.encode C.generator m) (h, x + R.mul h y) r₁ r₂ e).2 -
          truncate hln (R.mul (encryptionCoins R hln (LinearCode.encode C.generator m)
            (h, x + R.mul h y) r₁ r₂ e).1 y) =
        LinearCode.encode C.generator m + truncate hln (R.mul x r₂ - R.mul r₁ y + e)) ∧
    (∀ h x y r₁ r₂ e : Word n,
      hammingNorm (truncate hln (R.mul x r₂ - R.mul r₁ y + e)) ≤ C.radius →
        S.scheme.dec y (encryptionCoins R hln (LinearCode.encode C.generator m)
          (h, x + R.mul h y) r₁ r₂ e) = some m) ∧
    (S.scheme.gen.bind fun kp => (S.scheme.enc kp.1 m).map (S.scheme.dec kp.2)).toOuterMeasure
        {o | o ≠ some m} ≤
      ((fixedWeight n P.w P.weight_nonempty).bind fun x =>
        (fixedWeight n P.w P.weight_nonempty).bind fun y =>
          (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₁ =>
            (fixedWeight n P.wr P.randomizer_nonempty).bind fun r₂ =>
              (fixedWeight n P.we P.error_nonempty).map fun e =>
                C.decoder (LinearCode.encode C.generator m +
                  truncate hln (R.mul x r₂ - R.mul r₁ y + e))).toOuterMeasure {o | o ≠ some m} := by
  have hdec : ∀ h x y r₁ r₂ e : Word n,
      S.scheme.dec y (encryptionCoins R hln (LinearCode.encode C.generator m)
        (h, x + R.mul h y) r₁ r₂ e) =
        C.decoder (LinearCode.encode C.generator m + truncate hln (R.mul x r₂ - R.mul r₁ y + e)) :=
    fun h x y r₁ r₂ e => by
      rw [S.decrypt_eq, encryptionCoins_sub_truncate_mul]
  refine ⟨fun h x y r₁ r₂ e => encryptionCoins_sub_truncate_mul R hln _ h x y r₁ r₂ e,
    fun h x y r₁ r₂ e herr => by rw [hdec]; exact C.decode_small_error m _ herr, le_of_eq ?_⟩
  rw [S.keygen_eq, keyGeneration]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, S.encrypt_eq, encryption,
    PMF.map_bind, PMF.map_comp, hdec, PMF.bind_const]

end Cslib.Crypto.HQC
