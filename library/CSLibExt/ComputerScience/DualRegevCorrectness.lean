/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CSLibExt.Crypto.PublicKey.Lattice.HalfModulusBitDecoding


/-!
# Correctness of dual-Regev decryption

We prove cancellation of the encryption randomness, an integer noise bound, and
one-bit message recovery under the quarter-modulus bound, including binary secrets.

## References

* C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*, STOC 2008.
* C. Peikert, *A Decade of Lattice Cryptography*,
  Foundations and Trends in Theoretical Computer Science 10(4) (2016).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.DualRegev

open Cslib.Crypto.PublicKey.MLKEM
open scoped Matrix

private theorem residual (w n m : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
    (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool) :
    dotProduct ((fun i => (e i : ZMod (2 ^ w))) ᵥ* A) s +
        (x₀ : ZMod (2 ^ w)) + ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) -
        dotProduct (fun i => (e i : ZMod (2 ^ w)))
          (A *ᵥ s + fun i => (x i : ZMod (2 ^ w))) =
      ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) +
        ((x₀ - dotProduct e x : ℤ) : ZMod (2 ^ w)) := by
  rw [dotProduct_add, Matrix.dotProduct_mulVec]
  have hcast : dotProduct (fun i => (e i : ZMod (2 ^ w)))
      (fun i => (x i : ZMod (2 ^ w))) = ((dotProduct e x : ℤ) : ZMod (2 ^ w)) := by
    simp [dotProduct]
  rw [hcast, Int.cast_sub]
  ring

private theorem noise_bound (m β η : ℕ) (e x : Fin m → ℤ) (x₀ : ℤ)
    (he : ∀ i, |e i| ≤ (β : ℤ)) (hx : ∀ i, |x i| ≤ (η : ℤ))
    (hx₀ : |x₀| ≤ (η : ℤ)) :
    |x₀ - dotProduct e x| ≤ ((m * β * η + η : ℕ) : ℤ) := by
  have hsum : |dotProduct e x| ≤ (m : ℤ) * ((β : ℤ) * η) := by
    calc
      |dotProduct e x| ≤ ∑ i : Fin m, |e i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (β : ℤ) * η := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (he i) (hx i) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (m : ℤ) * ((β : ℤ) * η) := by simp
  calc
    |x₀ - dotProduct e x| ≤ |x₀| + |dotProduct e x| := by
      simpa using (abs_sub_le x₀ 0 (dotProduct e x))
    _ ≤ (η : ℤ) + (m : ℤ) * ((β : ℤ) * η) := add_le_add hx₀ hsum
    _ = ((m * β * η + η : ℕ) : ℤ) := by push_cast; ring

private theorem recover (w n m β η : ℕ) (hw : 1 ≤ w)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
    (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool)
    (he : ∀ i, |e i| ≤ (β : ℤ)) (hx : ∀ i, |x i| ≤ (η : ℤ))
    (hx₀ : |x₀| ≤ (η : ℤ))
    (hbound : 4 * ((m * β * η + η : ℕ) : ℤ) < (2 ^ w : ℤ)) :
    (coefficientCompression (2 ^ w) 1).1
      (dotProduct ((fun i => (e i : ZMod (2 ^ w))) ᵥ* A) s +
        (x₀ : ZMod (2 ^ w)) + ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) -
        dotProduct (fun i => (e i : ZMod (2 ^ w)))
          (A *ᵥ s + fun i => (x i : ZMod (2 ^ w)))) = (μ.toNat : ZMod 2) := by
  rw [residual]
  apply (Cslib.Crypto.PublicKey.Lattice.half_modulus_bit_decoding
    (ι := Fin m) hw).2.1
  have hnoise := noise_bound m β η e x x₀ he hx hx₀
  linarith

/-- **Correctness of dual-Regev decryption.** For `q = 2^w` with `w ≥ 1` and natural-number
dimensions `n, m` (with empty sums equal to `0` when `n = 0` or `m = 0`), every key `(A, u)` with
`u = eᵀ A` and every ciphertext
`(b, c₀)` with `b = A s + x` and `c₀ = ⟨u, s⟩ + x₀ + μ 2^(w-1)` (integer errors reduced
modulo `q`) has decryption residual `c₀ - ⟨e, b⟩ = μ 2^(w-1) + (x₀ - ⟨e, x⟩)` in `ZMod q`;
the terms in `s` cancel. If `|e i| ≤ β` for all `i` and `|x i|, |x₀| ≤ η`, the integer
noise satisfies `|x₀ - ⟨e, x⟩| ≤ m * β * η + η`, so one-bit coefficient compression of
the residual recovers `μ` whenever `4 * (m * β * η + η) < q`. For binary secrets this
is `4 * (m * η + η) < q`, matching the decryption equation of `exists_scheme`.

Sources: C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
Cryptographic Constructions*, STOC 2008; C. Peikert, *A Decade of Lattice Cryptography*,
Foundations and Trends in Theoretical Computer Science 10(4) (2016).
The sources take positive lattice dimensions `n, m ≥ 1`; the zero-dimension cases are derived
here. -/
public theorem decryption_correctness (w n m β η : ℕ) (hw : 1 ≤ w) :
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      let u := (fun i => (e i : ZMod (2 ^ w))) ᵥ* A;
      let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
      let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
        ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
      c₀ - dotProduct (fun i => (e i : ZMod (2 ^ w))) b =
        ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w)) +
          ((x₀ - dotProduct e x : ℤ) : ZMod (2 ^ w))) ∧
    (∀ (e : Fin m → ℤ) (x : Fin m → ℤ) (x₀ : ℤ),
      (∀ i, |e i| ≤ (β : ℤ)) → (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        |x₀ - dotProduct e x| ≤ ((m * β * η + η : ℕ) : ℤ)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → ℤ)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      (∀ i, |e i| ≤ (β : ℤ)) → (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        4 * ((m * β * η + η : ℕ) : ℤ) < (2 ^ w : ℤ) →
        let u := (fun i => (e i : ZMod (2 ^ w))) ᵥ* A;
        let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
        let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
          ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
        (coefficientCompression (2 ^ w) 1).1
          (c₀ - dotProduct (fun i => (e i : ZMod (2 ^ w))) b) =
          (μ.toNat : ZMod 2)) ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (e : Fin m → Bool)
      (s : Fin n → ZMod (2 ^ w)) (x : Fin m → ℤ) (x₀ : ℤ) (μ : Bool),
      (∀ i, |x i| ≤ (η : ℤ)) → |x₀| ≤ (η : ℤ) →
        4 * ((m * η + η : ℕ) : ℤ) < (2 ^ w : ℤ) →
        let u := (fun i => (e i).toNat : Fin m → ZMod (2 ^ w)) ᵥ* A;
        let b := A *ᵥ s + fun i => (x i : ZMod (2 ^ w));
        let c₀ := dotProduct u s + (x₀ : ZMod (2 ^ w)) +
          ((μ.toNat * 2 ^ (w - 1) : ℕ) : ZMod (2 ^ w));
        (coefficientCompression (2 ^ w) 1).1
          (c₀ - dotProduct (fun i => (e i).toNat : Fin m → ZMod (2 ^ w)) b) =
          (μ.toNat : ZMod 2)) := by
  refine ⟨residual w n m, noise_bound m β η, recover w n m β η hw, ?_⟩
  intro A e s x x₀ μ hx hx₀ hbound
  have he : ∀ i, |((e i).toNat : ℤ)| ≤ (1 : ℤ) := by
    intro i
    cases e i <;> decide
  simpa only [Nat.mul_one, Int.cast_natCast] using
    recover w n m 1 η hw A (fun i => ((e i).toNat : ℤ)) s x x₀ μ he hx hx₀
      (by simpa only [Nat.mul_one] using hbound)

end Cslib.Crypto.PublicKey.DualRegev
