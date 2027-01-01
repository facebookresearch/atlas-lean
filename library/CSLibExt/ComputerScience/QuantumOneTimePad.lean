/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Quantum.PauliXZ
import Cslib.Crypto.Protocols.PerfectSecrecy.Basic

/-!
# The quantum one-time pad

The ciphertext density matrix averaged over the uniform pair of independent
`n`-bit keys (`averageCiphertext`), and the proof that encryption by a random
Pauli string recovers every `n`-qubit density operator under decryption by the
adjoint, while the averaged ciphertext is the maximally mixed state
(`quantumOneTimePad`): decryption is entrywise unitarity of `pauliXZ`, and the
average is the completely depolarizing channel, computed entrywise from the
character sum over the `Z` keys and the trace over the `X` keys.

Source: Andris Ambainis, Michele Mosca, Alain Tapp, and Ronald de Wolf,
“Private Quantum Channels”, 41st Annual Symposium on Foundations of Computer Science
(FOCS 2000), 2000.
-/

@[expose] public section

namespace Cslib.Crypto.QuantumOneTimePad

open MathlibExt.Quantum.PauliXZ
open scoped Matrix ComplexOrder

/-- The ciphertext density matrix averaged over the uniform pair of independent
`n`-bit keys, each represented by `Fin n → ZMod 2`. -/
noncomputable def averageCiphertext {n : ℕ}
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2,
    pauliXZ a b * ρ * (pauliXZ a b)ᴴ

/-- Pointwise doubling vanishes on bitstrings. -/
private theorem bit_add_self {n : ℕ} (a : Fin n → ZMod 2) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (a i)

/-- Shifting twice by the same bitstring is the identity. -/
private theorem add_add_self_cancel {n : ℕ} (x a : Fin n → ZMod 2) :
    (x + a) + a = x := by
  rw [add_assoc, bit_add_self a, add_zero]

/-- Membership in a shifted singleton, read from either side. -/
private theorem eq_add_swap {n : ℕ} (x y a : Fin n → ZMod 2) :
    (y = x + a) ↔ (x = y + a) := by
  constructor
  · intro h
    rw [h, add_add_self_cancel]
  · intro h
    rw [h, add_add_self_cancel]

/-- `(-1)^_` squared is one on `ZMod 2` values. -/
private theorem neg_one_pow_val_mul_self (s : ZMod 2) :
    (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val = 1 := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have v0 : (0 : ZMod 2).val = 0 := by decide
  have v1 : (1 : ZMod 2).val = 1 := by decide
  rcases h2 s with rfl | rfl <;> simp [v0, v1]

/-- `star` fixes `(-1)^_` over `ℂ`. -/
private theorem star_neg_one_pow (k : ℕ) : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  rw [star_pow]
  have hs1 : star (-1 : ℂ) = -1 := by simp
  rw [hs1]

/-- Cardinality of bitstrings. -/
private theorem card_bitstring (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [Fintype.card_pi]
  simp [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A sum negated by the shift `x ↦ x + e` vanishes. -/
private theorem sum_eq_zero_of_involution_neg {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (e : Fin n → ZMod 2) (hneg : ∀ x, f (x + e) = -f x) :
    ∑ x, f x = 0 := by
  have hsum : (∑ x : Fin n → ZMod 2, f x) = ∑ x : Fin n → ZMod 2, f (x + e) := by
    have h := Equiv.sum_comp (Equiv.addRight e) f
    simpa using h.symm
  have hneg_sum : (∑ x : Fin n → ZMod 2, f (x + e)) = -∑ x : Fin n → ZMod 2, f x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact hneg x
  have hself : (∑ x : Fin n → ZMod 2, f x) = -∑ x : Fin n → ZMod 2, f x :=
    hsum.trans hneg_sum
  have h2 : (∑ x : Fin n → ZMod 2, f x) + (∑ x : Fin n → ZMod 2, f x) = 0 := by
    linear_combination hself
  have h3 : (2 : ℂ) * (∑ x : Fin n → ZMod 2, f x) = 0 := by
    rw [two_mul]
    exact h2
  have hne : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h3).resolve_left hne

/-- Dot product against a single-site basis vector picks out one coordinate. -/
private theorem dot_single {n : ℕ} (d : Fin n → ZMod 2) (i : Fin n) :
    (fun j => if j = i then (1 : ZMod 2) else 0) ⬝ᵥ d = d i := by
  have hdef : (fun j => if j = i then (1 : ZMod 2) else 0) ⬝ᵥ d
      = ∑ j, (if j = i then (1 : ZMod 2) else 0) * d j := rfl
  rw [hdef]
  have hpt : ∀ j : Fin n, (if j = i then (1 : ZMod 2) else 0) * d j
      = (if j = i then d j else 0) := by
    intro j
    by_cases hj : j = i <;> simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => hpt j)]
  rw [Finset.sum_ite_eq' Finset.univ i (fun j => d j)]
  simp

/-- Character sums over bitstrings: `∑_b (-1)^(b·d)` is `2^n` if `d = 0`, else `0`. -/
private theorem char_sum {n : ℕ} (d : Fin n → ZMod 2) :
    (∑ b, (-1 : ℂ) ^ ((b ⬝ᵥ d).val)) = (if d = 0 then (2 : ℂ) ^ n else 0) := by
  by_cases hd : d = 0
  · subst hd
    simp only [dotProduct_zero, ZMod.val_zero, pow_zero, ite_true]
    have h : (∑ _b : Fin n → ZMod 2, (1 : ℂ)) = (Fintype.card (Fin n → ZMod 2) : ℂ) := by
      simp
    rw [h, card_bitstring]
    norm_cast
  · rw [ite_eq_right hd]
    have hex : ∃ i, d i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd (funext hcon)
    obtain ⟨i, hi⟩ := hex
    have hdi : d i = 1 := by
      have h : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
      exact h _ hi
    let e : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
    have he : e ⬝ᵥ d = 1 := by
      rw [dot_single, hdi]
    have hneg : ∀ b : Fin n → ZMod 2,
        (-1 : ℂ) ^ (((b + e) ⬝ᵥ d).val) = -(-1 : ℂ) ^ ((b ⬝ᵥ d).val) := by
      intro b
      rw [add_dotProduct, he]
      have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have v0 : (0 : ZMod 2).val = 0 := by decide
      have v1 : (1 : ZMod 2).val = 1 := by decide
      rcases h2 (b ⬝ᵥ d) with h | h <;> rw [h] <;> simp [h11, v0, v1]
    exact sum_eq_zero_of_involution_neg (fun b => (-1 : ℂ) ^ ((b ⬝ᵥ d).val)) e hneg

/-- Entries of the conjugate transpose of a Pauli string. -/
private theorem conjTranspose_apply' {n : ℕ} (a b y x : Fin n → ZMod 2) :
    (pauliXZ a b)ᴴ y x
      = if x = y + a then (-1 : ℂ) ^ ((b ⬝ᵥ y).val) else 0 := by
  rw [Matrix.conjTranspose_apply, pauliXZ_apply]
  by_cases h : x = y + a
  · rw [ite_eq_left h, star_neg_one_pow]
  · rw [ite_eq_right h]
    simp

/-- Pauli strings are unitary: `P† * P = 1`. -/
private theorem conjTranspose_mul_self {n : ℕ} (a b : Fin n → ZMod 2) :
    (pauliXZ a b)ᴴ * pauliXZ a b = 1 := by
  ext y x
  simp only [Matrix.mul_apply, conjTranspose_apply', pauliXZ_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    rw [Finset.sum_eq_single (y + a)]
    · rw [ite_eq_left (rfl : y + a = y + a), neg_one_pow_val_mul_self,
        ite_eq_left (rfl : y = y)]
    · intro z _ hz
      rw [ite_eq_right hz, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = y + a
    · have hx : ¬ (z = x + a) := by
        intro hh
        rw [hz] at hh
        have h2 := congrArg (fun w : Fin n → ZMod 2 => w + a) hh
        simp only [add_add_self_cancel] at h2
        exact h h2
      rw [ite_eq_right hx, mul_zero]
    · rw [ite_eq_right hz, zero_mul]

/-- `y + y' = 0 ↔ y = y'` on bitstrings. -/
private theorem add_eq_zero_iff_eq {n : ℕ} (y y' : Fin n → ZMod 2) :
    y + y' = 0 ↔ y = y' := by
  constructor
  · intro h
    have hyy : y' + y' = (0 : Fin n → ZMod 2) := bit_add_self y'
    have h1 : y + (y' + y') = y' := by rw [← add_assoc, h, zero_add]
    rw [hyy, add_zero] at h1
    exact h1
  · intro h
    subst h
    exact bit_add_self y

/-- The `X`-key phases cancel in the conjugated entry. -/
private theorem dot_add_cancel {n : ℕ} (b y y' a : Fin n → ZMod 2) :
    b ⬝ᵥ (y + a) + b ⬝ᵥ (y' + a) = b ⬝ᵥ (y + y') := by
  have h2 : b ⬝ᵥ a + b ⬝ᵥ a = 0 := CharTwo.add_self_eq_zero _
  have h3 : b ⬝ᵥ (y + y') = b ⬝ᵥ y + b ⬝ᵥ y' := dotProduct_add b y y'
  rw [dotProduct_add, dotProduct_add, h3]
  linear_combination h2

/-- Entries of a Pauli-conjugated matrix. -/
private theorem conj_entry {n : ℕ} (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (a b y y' : Fin n → ZMod 2) :
    (pauliXZ a b * ρ * (pauliXZ a b)ᴴ) y y'
      = (-1 : ℂ) ^ ((b ⬝ᵥ (y + y')).val) * ρ (y + a) (y' + a) := by
  have hPR : ∀ x' : Fin n → ZMod 2, (pauliXZ a b * ρ) y x'
      = (-1 : ℂ) ^ ((b ⬝ᵥ (y + a)).val) * ρ (y + a) x' := by
    intro x'
    rw [Matrix.mul_apply, Finset.sum_eq_single (y + a)]
    · rw [pauliXZ_apply, ite_eq_left (add_add_self_cancel y a).symm]
    · intro z _ hz
      have hne : ¬ (y = z + a) := fun hh => hz ((eq_add_swap z y a).mp hh)
      rw [pauliXZ_apply, ite_eq_right hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [Matrix.mul_apply]
  simp only [hPR]
  rw [Finset.sum_eq_single (y' + a)]
  · rw [conjTranspose_apply', ite_eq_left (add_add_self_cancel y' a).symm]
    have hphase : (-1 : ℂ) ^ ((b ⬝ᵥ (y + a)).val) * (-1 : ℂ) ^ ((b ⬝ᵥ (y' + a)).val)
        = (-1 : ℂ) ^ ((b ⬝ᵥ (y + y')).val) := by
      rw [← dot_add_cancel b y y' a]
      have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have v0 : (0 : ZMod 2).val = 0 := by decide
      have v1 : (1 : ZMod 2).val = 1 := by decide
      rcases h2 (b ⬝ᵥ (y + a)) with h | h <;>
        rcases h2 (b ⬝ᵥ (y' + a)) with h' | h' <;> rw [h, h'] <;> simp [h11, v0, v1]
    calc (((-1 : ℂ) ^ ((b ⬝ᵥ (y + a)).val) * ρ (y + a) (y' + a))
          * (-1 : ℂ) ^ ((b ⬝ᵥ (y' + a)).val))
        = (((-1 : ℂ) ^ ((b ⬝ᵥ (y + a)).val) * (-1 : ℂ) ^ ((b ⬝ᵥ (y' + a)).val))
          * ρ (y + a) (y' + a)) := by ring
      _ = (-1 : ℂ) ^ ((b ⬝ᵥ (y + y')).val) * ρ (y + a) (y' + a) := by rw [hphase]
  · intro z _ hz
    have hne : ¬ (y' = z + a) := fun hh => hz ((eq_add_swap z y' a).mp hh)
    rw [conjTranspose_apply', ite_eq_right hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Summing the diagonal over all `X`-key shifts gives the trace. -/
private theorem sum_shift_diag {n : ℕ} (τ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (y : Fin n → ZMod 2) :
    (∑ a, τ (y + a) (y + a)) = τ.trace := by
  have htrace : τ.trace = ∑ x : Fin n → ZMod 2, τ x x := by
    simp [Matrix.trace, Matrix.diag_apply]
  rw [htrace]
  have h := Equiv.sum_comp (Equiv.addLeft y) (fun x : Fin n → ZMod 2 => τ x x)
  simpa using h

/-- The `4^n` average over both keys leaves one `2^n` factor. -/
private theorem four_pow_inv_mul_two_pow (n : ℕ) :
    ((4 : ℂ) ^ n)⁻¹ * (2 : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one]

/-- **The quantum one-time pad.** For every `n`-qubit density operator `ρ`, encryption
with the shared uniform key `(a, b)` is `X^a Z^b ρ (X^a Z^b)†`, using the computational
basis indexed by `n`-bit strings. Decryption by conjugation with `(X^a Z^b)†` recovers
`ρ` for every key. Averaging the ciphertext over all `4^n` keys gives the maximally
mixed density matrix `I / 2^n`, so this average is the same for every plaintext density
operator: the scheme is a private quantum channel.

Density operators are positive-semidefinite complex matrices with trace one, including
mixed states. The key is sampled independently of the plaintext; its uniform average
is `averageCiphertext`. Secrecy concerns the averaged quantum state.

Ambainis, Mosca, Tapp, and de Wolf state this for density matrices (`ρ.PosSemidef`); the broader
statement requiring only `ρ.trace = 1` is derived here.

Source: Andris Ambainis, Michele Mosca, Alain Tapp, and Ronald de Wolf,
“Private Quantum Channels”, 41st Annual Symposium on Foundations of Computer Science
(FOCS 2000), 2000. -/
public theorem quantumOneTimePad (n : ℕ)
    (ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (htrace : ρ.trace = 1) :
    (∀ a b : Fin n → ZMod 2,
      (pauliXZ a b)ᴴ * (pauliXZ a b * ρ * (pauliXZ a b)ᴴ) * pauliXZ a b = ρ) ∧
    averageCiphertext ρ = ((2 : ℂ) ^ n)⁻¹ • 1 ∧
    (∀ σ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      σ.PosSemidef → σ.trace = 1 → averageCiphertext ρ = averageCiphertext σ)
    := by
  have hdec : ∀ a b : Fin n → ZMod 2,
      (pauliXZ a b)ᴴ * (pauliXZ a b * ρ * (pauliXZ a b)ᴴ) * pauliXZ a b = ρ := by
    intro a b
    have h1 : (pauliXZ a b)ᴴ * pauliXZ a b = 1 := conjTranspose_mul_self a b
    calc (pauliXZ a b)ᴴ * (pauliXZ a b * ρ * (pauliXZ a b)ᴴ) * pauliXZ a b
        = ((pauliXZ a b)ᴴ * pauliXZ a b) * (ρ * ((pauliXZ a b)ᴴ * pauliXZ a b)) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [h1, one_mul, mul_one]
  have havg : ∀ τ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      τ.trace = 1 → averageCiphertext τ = ((2 : ℂ) ^ n)⁻¹ • 1 := by
    intro τ hτ
    ext y y'
    simp only [averageCiphertext, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.one_apply, conj_entry]
    have hfactor : ∀ a : Fin n → ZMod 2,
        (∑ b, (-1 : ℂ) ^ ((b ⬝ᵥ (y + y')).val) * τ (y + a) (y' + a))
          = (∑ b : Fin n → ZMod 2, (-1 : ℂ) ^ ((b ⬝ᵥ (y + y')).val))
            * τ (y + a) (y' + a) :=
      fun a => (Finset.sum_mul _ _ _).symm
    simp only [hfactor, char_sum]
    by_cases h : y = y'
    · rw [h]
      have hyy : y' + y' = (0 : Fin n → ZMod 2) := bit_add_self y'
      rw [hyy, ite_eq_left rfl, ite_eq_left rfl]
      rw [← Finset.mul_sum, sum_shift_diag, hτ, mul_one, mul_one,
        four_pow_inv_mul_two_pow]
    · have hne : y + y' ≠ 0 := fun hh => h ((add_eq_zero_iff_eq y y').mp hh)
      rw [ite_eq_right hne, ite_eq_right h]
      simp
  exact ⟨hdec, havg ρ htrace, fun σ _ hσ => (havg ρ htrace).trans (havg σ hσ).symm⟩

end Cslib.Crypto.QuantumOneTimePad

end
