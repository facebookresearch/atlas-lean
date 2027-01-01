/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.HereditaryStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the scales for repeated sparsification

At scale `s`, use a sufficiently long pure blockade that the row-deleted pattern forces a
homogeneous index set of size `2s⁴`. The loss in width is polynomial in `s`.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- At each sufficiently large integer scale `s`, the one-row alternative on a subset
restricted at denominator `16s` yields a subset restricted at denominator `s⁴`, or a
monochromatic joined pair in which the second block omits at most `|S|/(4s)` vertices.
The relative loss in size of the restricted subset or first block is at most `s^e`. -/
public theorem scaled_step {J : Type} [Fintype J] {m a : ℕ} (H : Fin (m + 1) → J → Bool)
    (ih : PatternEH (fun i : Fin m => H i.succ) a) (ha : 0 < a) : ∃ e : ℕ,
    ∀ {V : Type} (R : V → V → Bool), (∀ x y, R x y = R y x) → ¬ BiCopy H R → ∀ S : Finset V,
    ∀ (s : ℕ) (c : Bool), 32 ≤ s → Fintype.card J < s → Restricted R c (16 * s) S →
      (∃ U ⊆ S, ∃ c', Restricted R c' (s ^ 4) U ∧ S.card ≤ U.card * s ^ e) ∨
      ∃ A ⊆ S, ∃ B ⊆ S, Joined R c A B ∧ S.card ≤ A.card * s ^ e ∧
        4 * s * (S.card - B.card) ≤ S.card := by
  obtain ⟨b, _, step⟩ := hereditary_step H ih ha
  let t := 2 + 5 * a
  refine ⟨t * b, ?_⟩
  intro V R sym hf S s c hs hj hr
  let k := s ^ t
  have sp : 0 < s := by omega
  have zle : 16 * s ≤ s ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right s (by omega : 16 ≤ s)
  have qle : 2 * s ^ 4 ≤ s ^ 5 := by
    rw [pow_succ s 4, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have sk : s ≤ k := by simpa [k, t] using Nat.pow_le_pow_right sp (by omega : 1 ≤ 2 + 5 * a)
  have zk := zle.trans (Nat.pow_le_pow_right sp (by dsimp [t]; omega : 2 ≤ t))
  have qk := qle.trans (Nat.pow_le_pow_right sp (by dsimp [t]; omega : 5 ≤ t))
  have powle : 16 * s * (2 * s ^ 4) ^ a ≤ k := calc
    _ ≤ s ^ 2 * (s ^ 5) ^ a := Nat.mul_le_mul zle (Nat.pow_le_pow_left qle _)
    _ = _ := by simp [k, t, pow_add, pow_mul]
  have h := step R sym hf S c (16 * s) (s ^ 4) k hr (by positivity) (by positivity)
    ((by omega : 2 ≤ s).trans sk) zk qk (hj.trans_le sk) powle
  rcases h with ⟨U, sub, c', hu, hsize⟩ | ⟨A, hA, B, hB, join, hsize, loss⟩
  · exact Or.inl ⟨U, sub, c', hu, by simpa only [k, pow_mul] using hsize⟩
  · refine Or.inr ⟨A, hA, B, hB, join, by simpa only [k, pow_mul] using hsize, ?_⟩
    have h' : 4 * (4 * s * (S.card - B.card)) ≤ 3 * S.card := by
      simpa only [← Nat.mul_assoc] using loss
    omega

end MathlibExt.Combinatorics.PureBlocks
