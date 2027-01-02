/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.KFoldCircuit
import CSLibExt.Computability.Complexity.QMA.KFoldPolyTime
import CSLibExt.Computability.Complexity.QMA.FeynmanKitaev.PauliFormLocal

/-!
# Size of the amplified verifier

The $k$-fold threshold verifier runs $k$ copies of a verifier circuit with $T_0$ gates on inputs
of length $n$ and counts the accepting copies. It has $k n$ fan-out gates, $k T_0$ copy gates, at
most $8 (k + 1)^2$ counter gates and one output swap
(`Cslib.Complexity.Classes.QMA.kfoldGates_length_le`); in particular it has at least one gate
(`one_le_length_kfoldGates`).

When the number of copies is at most $2 Q (P + 1)$, as for parallel repetition with $Q = q(n)^2$
for a gap $1/q(n)$ and target error $2^{-P}$, the gate count is at most
$(2 Q (n + S) + 8 (2 Q + 1)^2 + 1)(P + 1)^2$ for a verifier of at most $S$ gates
(`length_kfoldGates_le_mul`): the dependence on $P$ is quadratic, with a coefficient that does not
depend on $P$. This is what makes the error exponent of the Feynman–Kitaev promise gap choosable
before the amplified circuit is built.

Source: C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14
(2005), 122-152 (arXiv:cs/0506068), Section 3 (parallel repetition with a threshold).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.Hardness

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.FeynmanKitaev.PauliForm (length_flatMap_const)

theorem length_kfoldFanoutGates (k n m a : ℕ) : (kfoldFanoutGates k n m a).length = k * n := by
  rw [kfoldFanoutGates, length_flatMap_const _ _ (c := n) (fun _ => by simp), List.length_range]

theorem length_kfoldCopyGates (k n m a : ℕ) (gs : List QGate) :
    (kfoldCopyGates k n m a gs).length = k * gs.length := by
  rw [kfoldCopyGates, length_flatMap_const _ _ (c := gs.length) (fun _ => by simp),
    List.length_range]

/-- **The amplified verifier has at least one gate.** -/
theorem one_le_length_kfoldGates (k T n m a : ℕ) (gs : List QGate) :
    1 ≤ (kfoldGates k T n m a gs).length := by
  simp only [kfoldGates, List.length_append, List.length_singleton]
  omega

/-- **Gate count quadratic in the error exponent.** If the number of copies is at most
$2 Q (P + 1)$ and the gate list has at most $S$ gates, the $k$-fold threshold verifier on inputs
of length $n$ has at most $(2 Q (n + S) + 8 (2 Q + 1)^2 + 1)(P + 1)^2$ gates. -/
theorem length_kfoldGates_le_mul {k T n m a Q P S : ℕ} {gs : List QGate}
    (hk : k ≤ 2 * Q * (P + 1)) (hS : gs.length ≤ S) :
    (kfoldGates k T n m a gs).length ≤
      (2 * Q * (n + S) + 8 * (2 * Q + 1) ^ 2 + 1) * (P + 1) ^ 2 := by
  have h := kfoldGates_length_le k T n m a gs
  have hP1 : 1 ≤ P + 1 := by omega
  have hsq : P + 1 ≤ (P + 1) ^ 2 := by nlinarith
  have h1 : k * n + k * gs.length ≤ 2 * Q * (n + S) * (P + 1) ^ 2 := by
    calc k * n + k * gs.length = k * (n + gs.length) := by ring
      _ ≤ (2 * Q * (P + 1)) * (n + S) := Nat.mul_le_mul hk (by omega)
      _ = 2 * Q * (n + S) * (P + 1) := by ring
      _ ≤ 2 * Q * (n + S) * (P + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
  have h2 : 8 * (k + 1) ^ 2 ≤ 8 * (2 * Q + 1) ^ 2 * (P + 1) ^ 2 := by
    have hk1 : k + 1 ≤ (2 * Q + 1) * (P + 1) := by nlinarith
    calc 8 * (k + 1) ^ 2 ≤ 8 * ((2 * Q + 1) * (P + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk1 2)
      _ = 8 * (2 * Q + 1) ^ 2 * (P + 1) ^ 2 := by ring
  have h3 : 1 ≤ (P + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc (kfoldGates k T n m a gs).length ≤ k * n + k * gs.length + 8 * (k + 1) ^ 2 + 1 := h
    _ ≤ 2 * Q * (n + S) * (P + 1) ^ 2 + 8 * (2 * Q + 1) ^ 2 * (P + 1) ^ 2 + (P + 1) ^ 2 := by
        omega
    _ = (2 * Q * (n + S) + 8 * (2 * Q + 1) ^ 2 + 1) * (P + 1) ^ 2 := by ring

end Cslib.Complexity.Classes.QMA.Hardness
