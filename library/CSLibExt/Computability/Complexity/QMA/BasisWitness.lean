/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Definitions
import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap

/-!
# Initial states with a classical witness

The initial state of a verifier whose witness register holds a computational basis state is
itself a computational basis state, and its index has the bits of the input, then those of the
witness, then zeros (`exists_initState_single`, and `exists_initState_basisState` for a witness
given as a bitstring).

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

theorem qNumOf_lt_two_pow (l : List Bool) : qNumOf l < 2 ^ l.length :=
  qNumOf_lt_two_pow_add l 0

/-- **Bits of the number of a bitstring.** Bit $i$ of $\sum_k b_k 2^k$ is $b_i$. -/
theorem qBit_qNumOf (l : List Bool) :
    ∀ (i : ℕ) (hi : i < l.length), qBit i (qNumOf l) = if l[i] then 1 else 0 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b l ih =>
    intro i hi
    cases i with
    | zero =>
      apply Fin.ext
      cases b <;> simp [qBit, qNumOf, Nat.add_mod]
    | succ i =>
      have h : qBit (i + 1) (qNumOf (b :: l)) = qBit i (qNumOf l) := by
        apply Fin.ext
        simp only [qBit, qNumOf]
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 2
        split_ifs <;> omega
      rw [h, ih i (by simpa using hi)]
      rfl

theorem basisState_eq_single (w : List Bool) :
    basisState w = Pi.single ⟨qNumOf w, qNumOf_lt_two_pow w⟩ 1 := by
  funext s
  simp only [basisState, Pi.single_apply, Fin.ext_iff]

/-- **Initial states with a basis witness are basis states.** For a bitstring $x$, an index $c$ on
$m$ qubits and a number $a$ of ancilla qubits, the initial state of a verifier on input $x$ whose
witness register holds the basis state of $c$ is the basis state of an index $s_0$. Bit $i$ of
$s_0$ is $x_i$ for $i < |x|$, bit $|x| + i$ is bit $i$ of $c$ for $i < m$, and the bits from
$|x| + m$ on are $0$.

Source: derived here. -/
theorem exists_initState_single (x : List Bool) {m : ℕ} (c : Fin (2 ^ m)) (a : ℕ) :
    ∃ s₀ : Fin (2 ^ (x.length + m + a)),
      initState x m a (Pi.single c 1) = Pi.single s₀ 1 ∧
      (∀ (i : ℕ) (hi : i < x.length), qBit i s₀.val = if x[i] then 1 else 0) ∧
      (∀ i < m, qBit (x.length + i) s₀.val = qBit i c.val) ∧
      ∀ q, x.length + m ≤ q → qBit q s₀.val = 0 := by
  have hx := qNumOf_lt_two_pow x
  have hlt : qNumOf x + 2 ^ x.length * c.val < 2 ^ (x.length + m) := by
    have := Nat.mul_le_mul_left (2 ^ x.length) (Nat.succ_le_of_lt c.isLt)
    rw [Nat.mul_succ] at this
    rw [pow_add]
    omega
  have hdiv : (qNumOf x + 2 ^ x.length * c.val) / 2 ^ x.length = c.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
  have hmod : (qNumOf x + 2 ^ x.length * c.val) % 2 ^ x.length = qNumOf x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  refine ⟨⟨qNumOf x + 2 ^ x.length * c.val, hlt.trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ a))⟩, ?_, fun i hi => ?_, fun i hi => ?_,
    fun q hq => ?_⟩
  · funext s
    simp only [initState, tensorProd, basisState, zeroState, Pi.single_apply, Fin.ext_iff,
      ← ite_and, mul_ite, mul_one, mul_zero]
    congr 1
    rw [eq_iff_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hs : s.val < 2 ^ (x.length + m) := by
        rwa [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at h0
      rw [Nat.mod_eq_of_lt hs] at h1 h2
      rw [← h1, ← h2]
      exact (Nat.mod_add_div s.val (2 ^ x.length)).symm
    · intro hs
      rw [hs, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
      exact ⟨rfl, hdiv, hmod⟩
  · rw [← qBit_qNumOf x i hi]
    apply Fin.ext
    have h : (qNumOf x + 2 ^ x.length * c.val) / 2 ^ i =
        qNumOf x / 2 ^ i + 2 * (2 ^ (x.length - i - 1) * c.val) := by
      have hp : 2 ^ x.length = 2 ^ i * (2 * 2 ^ (x.length - i - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mul_assoc]
    simp only [qBit, h, Nat.add_mul_mod_self_left]
  · simp only [qBit, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
  · apply Fin.ext
    have : qNumOf x + 2 ^ x.length * c.val < 2 ^ q :=
      hlt.trans_le (Nat.pow_le_pow_right two_pos hq)
    simp [qBit, Nat.div_eq_of_lt this]

-- The same for a witness given as a bitstring.
theorem exists_initState_basisState (x w : List Bool) (a : ℕ) :
    ∃ s₀ : Fin (2 ^ (x.length + w.length + a)),
      initState x w.length a (basisState w) = Pi.single s₀ 1 ∧
      (∀ (i : ℕ) (hi : i < w.length), qBit (x.length + i) s₀.val = if w[i] then 1 else 0) ∧
      ∀ q, x.length + w.length ≤ q → qBit q s₀.val = 0 := by
  obtain ⟨s₀, h1, -, h2, h3⟩ :=
    exists_initState_single x ⟨qNumOf w, qNumOf_lt_two_pow w⟩ a
  exact ⟨s₀, by rw [basisState_eq_single, h1], fun i hi => (h2 i hi).trans (qBit_qNumOf w i hi),
    h3⟩

end Cslib.Complexity.Classes.QMA
