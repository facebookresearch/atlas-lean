/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equality with one binary inner-product message

The public seed is a vector of `n` independent fair bits, represented as a uniformly chosen
vector in `Fin n → ZMod 2`. Alice sends one bit; Bob announces his decision so that both parties
reach the same output leaf. The second transmission counts toward the tree depth.

## References

- [D. Jacobs, J. Jeang, V. Podolskii, M. Prior and I. Volkovich,
  *Communication Complexity of Equality and Error-Correcting Codes*
  (§1, p. 37:2)][jacobsEtAl2025equality].
- [D. Jacobs et al., *Communication Complexity of Equality and Error Correcting Codes*
  (ECCC Report 68, standard protocol following Fact 3)][jacobsEtAl2025equalityReport].
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset

/-- Inner-product message of a Boolean input against a binary public seed. The input's `false`
and `true` coordinates are interpreted as zero and one in the existing binary inner product.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error-Correcting Codes*
(§1, p. 37:2)][jacobsEtAl2025equality]. -/
def innerProductBit {n : ℕ} (x : Fin n → Bool) (r : Discrepancy.Bits n) : Bool :=
  Discrepancy.innerProduct n (fun i => if x i then 1 else 0) r

/-- The two-message equality tree using a uniform binary seed. Alice announces her inner-product
bit; Bob announces whether his own bit matches. When `n = 0` the empty inner products are zero,
so the two messages are `false` and `true` and the output is `true`.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error Correcting Codes*
(ECCC Report 68, standard protocol following Fact 3)][jacobsEtAl2025equalityReport]. -/
def eqInnerProductProtocol (n : ℕ) :
    PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) (Discrepancy.Bits n) where
  run r := .alice (fun x => innerProductBit x r)
    (.bob (fun y => !innerProductBit y r) (.output false) (.output true))
    (.bob (fun y => innerProductBit y r) (.output false) (.output true))

/-- The public-coin run accepts exactly when the two binary inner products agree.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error-Correcting Codes*
(§1, p. 37:2)][jacobsEtAl2025equality]. -/
theorem eval_eqInnerProductProtocol {n : ℕ} (r : Discrepancy.Bits n) (x y : Fin n → Bool) :
    ((eqInnerProductProtocol n).run r).eval x y =
      decide (innerProductBit x r = innerProductBit y r) := by
  cases hx : innerProductBit x r <;> cases hy : innerProductBit y r <;>
    simp [eqInnerProductProtocol, Protocol.eval, hx, hy]

/-- The transcript consists of Alice's one-bit fingerprint and Bob's output bit.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error Correcting Codes*
(ECCC Report 68, standard protocol following Fact 3)][jacobsEtAl2025equalityReport]. -/
theorem transcript_eqInnerProductProtocol {n : ℕ} (r : Discrepancy.Bits n)
    (x y : Fin n → Bool) :
    ((eqInnerProductProtocol n).run r).transcript x y =
      [innerProductBit x r, decide (innerProductBit x r = innerProductBit y r)] := by
  cases hx : innerProductBit x r <;> cases hy : innerProductBit y r <;>
    simp [eqInnerProductProtocol, Protocol.transcript, hx, hy]

/-- The labelled-output tree has depth two, counting Bob's announcement as a transmission.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error Correcting Codes*
(ECCC Report 68, standard protocol following Fact 3)][jacobsEtAl2025equalityReport]. -/
theorem cost_eqInnerProductProtocol (n : ℕ) : (eqInnerProductProtocol n).cost = 2 := by
  refine le_antisymm (Finset.sup_le fun r _ => ?_) ?_
  · rfl
  · exact (eqInnerProductProtocol n).depth_le_cost (0 : Discrepancy.Bits n)

/-- The protocol never errs on equal inputs.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error Correcting Codes*
(ECCC Report 68, standard protocol following Fact 3)][jacobsEtAl2025equalityReport]. -/
theorem errorProb_eqInnerProductProtocol_self {n : ℕ} (x : Fin n → Bool) :
    (eqInnerProductProtocol n).errorProb (eqFn n) x x = 0 := by
  simp [PublicCoinProtocol.errorProb, eval_eqInnerProductProtocol, eqFn]

private theorem card_eqInnerProductBit {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    (Finset.univ.filter fun r : Discrepancy.Bits n =>
      innerProductBit x r = innerProductBit y r).card * 2 = Fintype.card (Discrepancy.Bits n) := by
  classical
  let a : Discrepancy.Bits n := fun i => if x i then 1 else 0
  let b : Discrepancy.Bits n := fun i => if y i then 1 else 0
  let v := a + b
  have hex : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hex
  let d : Discrepancy.Bits n := Pi.single i 1
  have hi' : v i = 1 :=
    (by decide : ∀ p q : Bool, p ≠ q →
      (if p then (1 : ZMod 2) else 0) + (if q then 1 else 0) = 1) (x i) (y i) hi
  have hd : v ⬝ᵥ d = 1 := by simp [d, dotProduct_single, hi']
  let C (r : Discrepancy.Bits n) : Prop := innerProductBit x r = innerProductBit y r
  have hc (r : Discrepancy.Bits n) : C r ↔ v ⬝ᵥ r = 0 := by
    change (decide (a ⬝ᵥ r = 1) : Bool) = decide (b ⬝ᵥ r = 1) ↔ (a + b) ⬝ᵥ r = 0
    rw [add_dotProduct]
    exact (by decide : ∀ p q : ZMod 2,
      (decide (p = 1) : Bool) = decide (q = 1) ↔ p + q = 0) _ _
  have hflip (r : Discrepancy.Bits n) : C r ↔ ¬ C (Equiv.addRight d r) := by
    rw [hc, hc]
    change v ⬝ᵥ r = 0 ↔ ¬ (v ⬝ᵥ (r + d) = 0)
    rw [dotProduct_add, hd]
    exact (by decide : ∀ p : ZMod 2, p = 0 ↔ ¬ (p + 1 = 0)) _
  have hcount : (univ.filter C).card = (univ.filter fun r => ¬ C r).card := by
    simpa only [Fintype.card_subtype] using
      Fintype.card_congr ((Equiv.addRight d).subtypeEquiv (p := C) (q := fun r => ¬ C r) hflip)
  have hsum := (univ : Finset (Discrepancy.Bits n)).card_filter_add_card_filter_not C
  rw [← hcount, card_univ, ← Nat.mul_two] at hsum
  exact hsum

/-- On unequal inputs, the acceptance (and hence error) probability is exactly one half.
Translation of the uniform mask by a basis vector in a differing coordinate pairs accepting
masks with rejecting masks.

Source: [D. Jacobs et al., *Communication Complexity of Equality and Error-Correcting Codes*
(§1, p. 37:2)][jacobsEtAl2025equality]. -/
theorem errorProb_eqInnerProductProtocol_of_ne {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    (eqInnerProductProtocol n).errorProb (eqFn n) x y = 1 / 2 := by
  classical
  let A := univ.filter fun r : Discrepancy.Bits n => innerProductBit x r = innerProductBit y r
  have hset : (univ.filter fun r : Discrepancy.Bits n =>
      ((eqInnerProductProtocol n).run r).eval x y ≠ eqFn n x y) = A := by
    ext r
    simp [A, eval_eqInnerProductProtocol, eqFn, hxy]
  have hcard : (A.card : ℚ) * 2 = Fintype.card (Discrepancy.Bits n) := by
    exact_mod_cast card_eqInnerProductBit hxy
  have hpos : (0 : ℚ) < Fintype.card (Discrepancy.Bits n) := by positivity
  rw [PublicCoinProtocol.errorProb, hset]
  apply (div_eq_iff hpos.ne').2
  linarith

end MathlibExt.Computability.CommunicationComplexity
