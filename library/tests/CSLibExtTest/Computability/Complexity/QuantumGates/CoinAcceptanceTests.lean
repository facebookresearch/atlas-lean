/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.CoinAcceptance

/-!
# Tests: fair coins in front of a reversible circuit

One coin read directly accepts with probability $1/2$, and the conjunction of two coins, computed
by a Toffoli program, with probability $1/4$.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates.CoinAcceptanceTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

#print axioms normSq_applyCircuit_coinGates
#print axioms acceptProb_coinGates_perm

/-- One coin on wire `1` of three qubits, swapped to the output, accepts with probability `1/2`. -/
theorem acceptProb_one_coin :
    acceptProb (applyCircuit 3 (coinGates (List.range' 1 1) ++ ([] ++ [QMA.outputSwap 1]))
      (Pi.single 0 1)) = 1 / 2 := by
  rw [acceptProb_coinGates_perm (by decide) (by decide) (by decide) (ActsAsPerm.nil 3) 0
    (by decide)]
  have h : ∀ z : Fin (2 ^ 1), qBit 1 ((1 : Equiv.Perm (Fin (2 ^ 3)))
      (relabelInsert 1 (1 + ·) z 0)).val = 1 ↔ qBit 0 z.val = 1 := fun z => by
    rw [Equiv.Perm.one_apply]
    exact (qBit_relabelInsert_self (n := 1) (π := (1 + ·)) (by omega) (by omega) z 0
      Nat.zero_lt_one).congr_left
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h),
    show Fintype.card {z : Fin (2 ^ 1) // qBit 0 z.val = 1} = 1 by decide]
  norm_num

/-- The conjunction of two coins on wires `1` and `2`, written on wire `3` of five qubits, accepts
with probability `1/4`. -/
theorem acceptProb_two_coins_and :
    acceptProb (applyCircuit 5 (coinGates (List.range' 1 2) ++
      (programGates [(3, [(1, 2)])] ++ [QMA.outputSwap 3])) (Pi.single 0 1)) = 1 / 4 := by
  obtain ⟨σ, hσ, hbits⟩ := exists_perm_programGates (N := 5) (D := [(3, [(1, 2)])])
    (by simp [WireDef.Valid])
  rw [acceptProb_coinGates_perm (by decide) (by decide) (by decide) hσ 0 (by decide)]
  have hins : ∀ z : Fin (2 ^ 2), ∀ q < 2,
      wireBits (relabelInsert 2 (1 + ·) z (0 : Fin (2 ^ 5))).val (1 + q) = wireBits z.val q :=
    fun z q hq => wireBits_eq_iff.mpr
      (qBit_relabelInsert_self (n := 2) (π := (1 + ·)) (by omega) (by omega) z 0 hq)
  have h3 : ∀ z : Fin (2 ^ 2),
      wireBits (relabelInsert 2 (1 + ·) z (0 : Fin (2 ^ 5))).val 3 = 0 := fun z =>
    (wireBits_eq_iff (t := 0) (r := 3)).mpr
      (qBit_relabelInsert_of_forall_ne z (0 : Fin (2 ^ 5)) (by omega))
  have h : ∀ z : Fin (2 ^ 2), qBit 3 (σ (relabelInsert 2 (1 + ·) z 0)).val = 1 ↔
      wireBits z.val 0 * wireBits z.val 1 = 1 := fun z => by
    rw [← wireBits_eq_one_iff, hbits, ← hins z 0 (by decide), ← hins z 1 (by decide)]
    simp [runDefs, addProduct, h3 z]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h),
    show Fintype.card {z : Fin (2 ^ 2) // wireBits z.val 0 * wireBits z.val 1 = 1} = 1 by decide]
  norm_num

#print axioms acceptProb_two_coins_and

end Cslib.Complexity.Classes.QuantumGates.CoinAcceptanceTests
