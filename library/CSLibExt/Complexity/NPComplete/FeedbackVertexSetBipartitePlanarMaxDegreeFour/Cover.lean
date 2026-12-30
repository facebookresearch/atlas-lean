/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Saturating the ring and clause bounds

A cover pays for at least one endpoint in every variable pair, and all but at most one
active position in each clause. At equality the successor edges propagate the choice in a
pair around its whole cycle. The unpaid clause positions then certify the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board

open Sum Finset

variable {X C : Type} [Fintype X] [Fintype C] (B : Board X C)

/-- Twelve vertices per variable and one fewer than the number of active positions per clause. -/
@[expose] public def budget : ℕ := 12 * Fintype.card X + ∑ c, (B.last c).val

private def pay {A : Type} [Fintype A] (p : A → Bool) := #{i : A | p i}

private theorem clause_lower : ∀ (k : Fin 3) (p : Fin 3 → Bool),
    (∀ i, i ≤ k → i + 1 ≤ k → p i = true ∨ p (i + 1) = true) →
    k.val ≤ pay p ∧ (pay p = k.val → ∃ j ≤ k, p j = false) := by
  decide +kernel

private theorem clause_upper : ∀ (k j : Fin 3), j ≤ k →
    pay (fun i => decide (i ≤ k ∧ i ≠ j)) = k.val := by
  decide +kernel

private theorem total (p : Node X C → Bool) :
    pay p = (∑ z : X × Fin 12, pay (fun b => p (inl (z, b)))) +
      ∑ c : C, pay (fun j => p (inr (c, j))) := by
  simp only [pay, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem pair_lower (p : Bool → Bool) (h : p false = true ∨ p true = true) :
    1 ≤ pay p ∧ (pay p = 1 → ∀ b, p b = true ↔ p false ≠ b) := by
  revert p
  decide +kernel

private theorem constant (f : Fin 12 → Bool) (h : ∀ i, f i = true → f (i + 1) = true) :
    ∀ i, f i = f 0 := by
  have go (i j : Fin 12) (hi : f i = true) : f j = true := by
    have aux (n : Fin 12) : f (i + n) = true := by
      induction n using Fin.induction with
      | zero => simpa using hi
      | succ n ih =>
        have step : ∀ t : Fin 11, i + t.castSucc + 1 = i + t.succ := by
          intro t
          rw [add_assoc, Fin.coeSucc_eq_succ]
        rw [← step]
        exact h _ ih
    have hj : ∀ x y : Fin 12, x + (y - x) = y := by decide
    simpa only [hj] using aux (j - i)
  exact fun i => Bool.eq_iff_iff.mpr ⟨go i 0, go 0 i⟩

private theorem forward {a : X → Bool} (ha : B.Sat a) :
    ∃ p : Node X C → Bool, pay p = B.budget ∧ ∀ u v, B.Edge u v → p u = true ∨ p v = true := by
  choose j hj hs using ha
  let p : Node X C → Bool
    | inl ((x, _), b) => decide (a x ≠ b)
    | inr (c, i) => decide (i ≤ B.last c ∧ i ≠ j c)
  refine ⟨p, ?_, ?_⟩
  · have hc (z : X × Fin 12) : pay (fun b => p (inl (z, b))) = 1 := by
      change pay (fun b => decide (a z.1 ≠ b)) = 1
      cases a z.1 <;> decide
    have hd (c : C) : pay (fun i => p (inr (c, i))) = (B.last c).val :=
      clause_upper _ _ (hj c)
    rw [total]
    simp only [hc, hd, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one, budget, Nat.mul_comm]
  · intro u v h
    rcases h with ⟨hu, hv, rfl⟩ | h
    · rcases u with ⟨⟨x, i⟩, b⟩ | ⟨c, i⟩
      · cases b <;> cases h : a x <;> simp [p, next, h]
      · change i ≤ B.last c at hu
        change i + 1 ≤ B.last c at hv
        by_cases hi : i = j c
        · exact .inr (decide_eq_true ⟨hv, by rw [← hi]; simp⟩)
        · exact .inl (decide_eq_true ⟨hu, hi⟩)
    · rcases u with s | ⟨c, i⟩ <;> rcases v with ⟨⟨x, k⟩, b⟩ | t <;> try exact False.elim h
      change B.Uses c i x k b at h
      by_cases hi : i = j c
      · subst i
        exact .inr (decide_eq_true (hs c x k b h.2))
      · exact .inl (decide_eq_true ⟨h.1, hi⟩)

private theorem backward (p : Node X C → Bool) (hc : pay p ≤ B.budget)
    (he : ∀ u v, B.Edge u v → p u = true ∨ p v = true) : ∃ a, B.Sat a := by
  let P (z : X × Fin 12) (b : Bool) := p (inl (z, b))
  let Q (c : C) (j : Fin 3) := p (inr (c, j))
  have hl (z : X × Fin 12) := pair_lower (P z)
    (he (inl (z, false)) (inl (z, true)) (.inl ⟨trivial, trivial, rfl⟩))
  have hk (c : C) := clause_lower (B.last c) (Q c) fun i hi hj =>
    he (inr (c, i)) (inr (c, i + 1)) (.inl ⟨hi, hj, rfl⟩)
  have h₁ : ∀ z ∈ (univ : Finset (X × Fin 12)), 1 ≤ pay (P z) := fun z _ => (hl z).1
  have h₂ : ∀ c ∈ (univ : Finset C), (B.last c).val ≤ pay (Q c) := fun c _ => (hk c).1
  have h₃ : (∑ z, pay (P z)) + (∑ c, pay (Q c)) ≤
      (∑ _ : X × Fin 12, (1 : ℕ)) + (∑ c, (B.last c).val) := by
    rw [total] at hc
    simpa [budget, P, Q, Nat.mul_comm] using hc
  have ep := (sum_eq_sum_iff_of_le h₁).mp (by
    have := sum_le_sum h₁
    have := sum_le_sum h₂
    omega)
  have eq := (sum_eq_sum_iff_of_le h₂).mp (by
    have := sum_le_sum h₁
    have := sum_le_sum h₂
    omega)
  have pair (x : X) (i : Fin 12) (b : Bool) :=
    (hl (x, i)).2 (ep _ (mem_univ _)).symm b
  have all (x : X) (i : Fin 12) : P (x, i) false = P (x, 0) false := by
    refine constant (fun j => P (x, j) false) ?_ i
    intro j hj
    have h := he (inl ((x, j), true)) (inl ((x, j + 1), false))
      (.inl ⟨trivial, trivial, rfl⟩)
    exact h.resolve_left (fun e => (pair x j true).mp e hj)
  refine ⟨fun x => P (x, 0) false, fun c => ?_⟩
  obtain ⟨j, hj, hu⟩ := (hk c).2 (eq c (mem_univ _)).symm
  refine ⟨j, hj, fun x i b h => ?_⟩
  have hp := he (inr (c, j)) (inl ((x, i), b)) (.inr ⟨hj, h⟩)
  change P (x, 0) false ≠ b
  rw [← all x i]
  exact (pair x i b).mp (hp.resolve_left (by change Q c j ≠ true; simp [hu]))

/-- A board is satisfiable exactly when its ring and clause graph has a vertex cover within
its budget. Inactive clause positions count as vertices but have no incident edges. -/
public theorem cover_iff : (∃ a, B.Sat a) ↔ ∃ S : Finset (Node X C), S.card ≤ B.budget ∧
    ∀ u v, B.Edge u v → u ∈ S ∨ v ∈ S := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, he⟩ := B.forward ha
    exact ⟨univ.filter (fun x => p x = true), hp.le, fun u v h => by simpa using he u v h⟩
  · rintro ⟨S, hs, he⟩
    apply B.backward (fun x => decide (x ∈ S))
    · simpa [pay, filter_mem_eq_inter] using hs
    · simpa using he

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Board
