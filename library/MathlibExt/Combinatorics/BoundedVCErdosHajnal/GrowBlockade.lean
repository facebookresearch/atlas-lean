/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.ScaleStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growing a monochromatic blockade

Successive nearly spanning partners leave enough vertices to reapply the sparsification step.
Either the denominator squares, or we extract linearly many blocks at that scale, joined in
one common color.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem inherited_restriction {V : Type*} {R : V → V → Bool} {F B : Finset V}
    {s : ℕ} {c : Bool} (hf : Restricted R c (s ^ 2) F) (sub : B ⊆ F) (hs : 32 ≤ s)
    (hb : F.card ≤ 2 * B.card) : Restricted R c (16 * s) B := by
  intro x hx
  have h := hf x (sub hx)
  let cnt (S : Finset V) := (S.filter fun y => R x y ≠ c).card
  have le : cnt B ≤ cnt F := card_le_card (filter_subset_filter _ sub)
  change s ^ 2 * cnt F ≤ F.card at h
  have le' : 2 * (16 * s) ≤ s ^ 2 := by nlinarith [Nat.mul_le_mul_right s hs]
  have e := (Nat.mul_le_mul le' le).trans (h.trans hb)
  rw [Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (by decide)

/-- In a symmetric table omitting a one-row extension `H` of a pattern with polynomial-size
homogeneous sets, take `32 ≤ s` with `card J < s`, where `J` is the column side of `H`.
Each subset restricted at denominator `s²` either has a subset restricted at `s⁴` or contains
`s` disjoint blocks with all cross entries equal to the original restricted color. The new
subset or each block has at least `1/s^t` of the original size for a fixed exponent `t`. -/
public theorem refine_or_join {J : Type} [Fintype J] {m a : ℕ} (H : Fin (m + 1) → J → Bool)
    (ih : PatternEH (fun i : Fin m => H i.succ) a) (ha : 0 < a) : ∃ t : ℕ,
    ∀ {V : Type} (R : V → V → Bool), (∀ x y, R x y = R y x) → ¬ BiCopy H R →
    ∀ (F : Finset V) (s : ℕ) (c : Bool), 32 ≤ s → Fintype.card J < s → Restricted R c (s ^ 2) F →
      (∃ U ⊆ F, ∃ c', Restricted R c' (s ^ 4) U ∧ F.card ≤ U.card * s ^ t) ∨
      ∃ L : List (Finset V), L.length = s ∧ L.Pairwise (Joined R c) ∧
        ∀ A ∈ L, A ⊆ F ∧ F.card ≤ A.card * s ^ t := by
  obtain ⟨e, step⟩ := scaled_step H ih ha
  refine ⟨e + 1, ?_⟩
  intro V R sym hf F s c hs hj hr
  classical
  apply or_iff_not_imp_left.mpr
  intro hno
  have loop (i : ℕ) (hi : i ≤ s) : ∃ (L : List (Finset V)) (B : Finset V), B ⊆ F ∧
      L.length = i ∧ L.Pairwise (Joined R c) ∧ 4 * s * (F.card - B.card) ≤ i * F.card ∧
      ∀ A ∈ L, A ⊆ F ∧ F.card ≤ A.card * s ^ (e + 1) ∧ Joined R c A B := by
    induction i with
    | zero => exact ⟨[], F, Subset.rfl, rfl, by simp, by simp, by simp⟩
    | succ i it =>
      obtain ⟨L, B, hB, len, pair, loss, members⟩ := it (Nat.le_of_succ_le hi)
      have bl := loss.trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hi))
      rw [mul_comm 4 s, mul_assoc] at bl
      have bl' := Nat.le_of_mul_le_mul_left bl (by omega : 0 < s)
      have half : F.card ≤ 2 * B.card := by omega
      have width {v : ℕ} (h : B.card ≤ v * s ^ e) : F.card ≤ v * s ^ (e + 1) := calc
        _ ≤ 2 * B.card := half
        _ ≤ s * (v * s ^ e) := Nat.mul_le_mul (by omega) h
        _ = _ := by rw [pow_succ]; ring
      rcases step R sym hf B s c hs hj (inherited_restriction hr hB hs half) with
        ⟨U, hU, c', hu, wide⟩ | ⟨A, hA, T, hT, jAT, wide, little⟩
      · exact (hno ⟨U, hU.trans hB, c', hu, width wide⟩).elim
      refine ⟨A :: L, T, hT.trans hB, by simp [len], List.pairwise_cons.mpr ⟨?_, pair⟩, ?_, ?_⟩
      · intro Z hZ
        exact ((members Z hZ).2.2.mono Subset.rfl hA).symm sym
      · have eq : F.card - T.card = F.card - B.card + (B.card - T.card) := by
          have h₁ := card_le_card hB
          have h₂ := card_le_card hT
          omega
        rw [eq, Nat.mul_add, Nat.succ_mul i F.card]
        exact Nat.add_le_add loss (little.trans (card_le_card hB))
      · intro Z hZ
        rcases List.mem_cons.mp hZ with rfl | hZ
        · exact ⟨hA.trans hB, width wide, jAT⟩
        · obtain ⟨h₁, h₂, h₃⟩ := members Z hZ
          exact ⟨h₁, h₂, h₃.mono Subset.rfl hT⟩
  obtain ⟨L, _, _, len, pair, _, hL⟩ := loop s le_rfl
  exact ⟨L, len, pair, fun A hA => ⟨(hL A hA).1, (hL A hA).2.1⟩⟩

end MathlibExt.Combinatorics.PureBlocks
