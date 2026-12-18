/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.QueryComplexity.Measures
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Minimum certificates for a complete alternating AND/OR tree

At an OR node a certificate for true fixes one true child, and a certificate for false fixes
both children. At an AND node the roles reverse. The lower bounds require the children to
have disjoint variables: two counterexamples on the child subcubes can then be joined.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Example 11.10, pp. 213–214, <https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

public section

namespace Cslib.QueryComplexity.AlternatingTree

open Finset

private def Leaf : ℕ → Type
  | 0 => Unit
  | k + 1 => Leaf k ⊕ Leaf k

private def index : (k : ℕ) → Leaf k ≃ Fin (2 ^ k)
  | 0 => (show Unit ≃ Fin 1 from Equiv.ofUnique _ _)
  | k + 1 => ((index k).sumCongr (index k)).trans (finSumFinEquiv.trans
      (finCongr (by rw [pow_succ, Nat.mul_two])))

private def gate (v a b : Bool) : Bool := if a = v ∨ b = v then v else !v

private def run : (k : ℕ) → Bool → (Leaf k → Bool) → Bool
  | 0, _, x => x ()
  | k + 1, v, x => gate v (run k (!v) (x ∘ Sum.inl)) (run k (!v) (x ∘ Sum.inr))

/-- **Complete alternating binary formula.**
With $k$ gate layers and $2^k$ distinct input bits, recursively split the leaves into two halves.
The flag $v$ is the absorbing bit of the root gate: true for OR and false for AND. Children use
the opposite gate. At height zero just read the one input; the flag has no effect.

Source: Arora and Barak, 8 January 2007 draft, Examples 11.6 and 11.10, pp. 212–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes a full tree on $2^k$
bits with alternating gate layers. We allow either root gate and count a leaf as height zero. -/
def formula (k : ℕ) (v : Bool) (x : BitString (2 ^ k)) : Bool := run k v (x ∘ index k)

private def pins {A : Type} (f : (A → Bool) → Bool) (x : A → Bool) (S : Finset A) (b : Bool) :=
  ∀ y, (∀ i ∈ S, y i = x i) → f y = b

private theorem gates {A : Type} (f : (A → Bool) → Bool) (x : A ⊕ A → Bool)
    (S : Finset (A ⊕ A)) (v b : Bool) :
    pins (fun y ↦ gate v (f (y ∘ Sum.inl)) (f (y ∘ Sum.inr))) x S b ↔
      if b = v then pins f (x ∘ Sum.inl) S.toLeft b ∨ pins f (x ∘ Sum.inr) S.toRight b
      else pins f (x ∘ Sum.inl) S.toLeft b ∧ pins f (x ∘ Sum.inr) S.toRight b := by
  have combine {l r : A → Bool} (hl : ∀ i ∈ S.toLeft, l i = x (.inl i))
      (hr : ∀ i ∈ S.toRight, r i = x (.inr i)) : ∀ i ∈ S, Sum.elim l r i = x i := by
    rintro (i | i) hi
    · exact hl i (mem_toLeft.mpr hi)
    · exact hr i (mem_toRight.mpr hi)
  have test {l r : A → Bool} : Sum.elim l r ∘ Sum.inl = l ∧ Sum.elim l r ∘ Sum.inr = r := ⟨rfl,rfl⟩
  constructor
  · intro h
    split
    · rename_i hb; subst b
      by_contra! hnone
      obtain ⟨hl, hr⟩ := hnone
      unfold pins at hl hr
      push Not at hl hr
      obtain ⟨l, ha, hn⟩ := hl; obtain ⟨r, hc, hm⟩ := hr
      have he := h _ (combine ha hc)
      simp only [test.1, test.2, gate, hn, hm] at he
      cases v <;> simp_all
    · rename_i hb
      have only {u w : Bool} (he : gate v u w = b) : u = b ∧ w = b := by
        cases b <;> cases v <;> cases u <;> cases w <;> simp_all [gate]
      exact ⟨fun l hl ↦ (only (h _ (combine hl (fun _ _ ↦ rfl)))).1,
        fun r hr ↦ (only (h _ (combine (fun _ _ ↦ rfl) hr))).2⟩
  · intro h y hy
    have left (hc : pins f (x ∘ Sum.inl) S.toLeft b) : f (y ∘ Sum.inl) = b :=
      hc _ (fun i hi ↦ hy _ (mem_toLeft.mp hi))
    have right (hc : pins f (x ∘ Sum.inr) S.toRight b) : f (y ∘ Sum.inr) = b :=
      hc _ (fun i hi ↦ hy _ (mem_toRight.mp hi))
    split at h
    · rename_i hb; subst b; rcases h with h | h <;> simp [gate, left, right, h]
    · obtain ⟨hl, hr⟩ := h; dsimp only; rw [left hl, right hr]; cases b <;> cases v <;> rfl

private def cost (k : ℕ) (v b : Bool) : ℕ := 2 ^ ((k + (if b = v then 0 else 1)) / 2)

private theorem cost_step (k : ℕ) (v b : Bool) : cost (k + 1) v b =
    if b = v then cost k (!v) b else cost k (!v) b + cost k (!v) b := by
  cases v <;> cases b <;> simp [cost, show (k + 1 + 1) / 2 = k / 2 + 1 by omega,
    pow_succ, Nat.mul_two]

private theorem exact_cost (k : ℕ) (v : Bool) (x : Leaf k → Bool) :
    (∃ S, pins (run k v) x S (run k v x) ∧ S.card = cost k v (run k v x)) ∧
    ∀ b S, pins (run k v) x S b → cost k v b ≤ S.card := by
  induction k generalizing v with
  | zero =>
    change (∃ S : Finset Unit, pins (fun y ↦ y ()) x S (x ()) ∧ S.card = cost 0 v (x ())) ∧ _
    constructor
    · refine ⟨{()}, fun _ h ↦ h () (by simp), ?_⟩; cases v <;> cases he : x () <;> decide
    · intro b S h
      have hn : S.Nonempty := by
        by_contra! he; subst S
        have hh := h (fun _ ↦ !b) (by simp); cases b <;> cases hh
      have hc : cost 0 v b = 1 := by cases v <;> cases b <;> decide
      rw [hc]; exact card_pos.mpr hn
  | succ k ih =>
    obtain ⟨⟨L,hL,eL⟩,lo⟩ := ih (!v) (x ∘ Sum.inl)
    obtain ⟨⟨R,hR,eR⟩,ro⟩ := ih (!v) (x ∘ Sum.inr)
    let u := run k (!v) (x ∘ Sum.inl)
    let w := run k (!v) (x ∘ Sum.inr)
    change pins _ _ L u at hL
    change L.card = cost k (!v) u at eL
    change pins _ _ R w at hR
    change R.card = cost k (!v) w at eR
    constructor
    · change ∃ S : Finset (Leaf k ⊕ Leaf k), pins _ x S (gate v u w) ∧
        S.card = cost (k + 1) v (gate v u w)
      by_cases hl : u = v
      · have hout : gate v u w = v := by simp [gate, hl]
        rw [hout]; refine ⟨L.disjSum ∅, (gates ..).2 ?_, ?_⟩
        · simp only [ite_true, toLeft_disjSum]; rw [hl] at hL; exact Or.inl hL
        · simp only [card_disjSum, card_empty, Nat.add_zero, eL, cost_step, ite_true]; rw [hl]
      · by_cases hr : w = v
        · have hout : gate v u w = v := by simp [gate, hr]
          rw [hout]; refine ⟨(∅ : Finset (Leaf k)).disjSum R, (gates ..).2 ?_, ?_⟩
          · simp only [ite_true, toRight_disjSum]; rw [hr] at hR; exact Or.inr hR
          · simp only [card_disjSum, card_empty, Nat.zero_add, eR, cost_step, ite_true]; rw [hr]
        · have both : gate v u w = u ∧ w = u := by
            exact (show ∀ a c z : Bool, a ≠ z → c ≠ z → gate z a c = a ∧ c = a by decide)
              u w v hl hr
          rw [both.1]; refine ⟨L.disjSum R, (gates ..).2 ?_, ?_⟩
          · simp only [hl, ite_false, toLeft_disjSum, toRight_disjSum]
            rw [both.2] at hR; exact ⟨hL, hR⟩
          · simp only [card_disjSum, eL, eR, cost_step, hl, ite_false, both.2]
    · intro b S hs
      have h := (gates ..).1 hs
      rw [cost_step]; split at h
      · rename_i he; rw [ite_eq_left he]; rcases h with h | h
        · exact (lo b _ h).trans card_toLeft_le
        · exact (ro b _ h).trans card_toRight_le
      · rename_i he; rw [ite_eq_right he]
        exact (Nat.add_le_add (lo b _ h.1) (ro b _ h.2)).trans_eq card_toLeft_add_card_toRight

private theorem run_constant (k : ℕ) (v b : Bool) : run k v (fun _ ↦ b) = b := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change gate v (run k (!v) (fun _ ↦ b)) (run k (!v) (fun _ ↦ b)) = b
    rw [ih]; cases v <;> cases b <;> rfl

/-- **Exact minimum certificate size at each input of the alternating tree.**
For a complete $k$-layer alternating binary formula, take any assignment $x$ to its $2^k$
leaves. When its output equals the root's absorbing bit $v$ (true for OR, false for AND),
exactly $2^{\lfloor k/2\rfloor}$ fixed bits are necessary and sufficient. For the opposite
output the minimum is $2^{\lceil k/2\rceil}$. A certificate must force the output for every
completion of the uninspected bits. At height zero both counts equal one.

Source: Arora and Barak, 8 January 2007 draft, Example 11.10, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text states the worst-input bound
$2^{\lceil k/2\rceil}$ for $k$ alternating layers. The exact input-specific result for either
choice of root gate is proved here. -/
theorem certificate_at (k : ℕ) (v : Bool) (x : BitString (2 ^ k)) :
    certificateComplexityAt (formula k v) x =
      2 ^ ((k + (if formula k v x = v then 0 else 1)) / 2) := by
  let e := index k
  obtain ⟨⟨S, hs, hc⟩, low⟩ := exact_cost k v (x ∘ e)
  apply le_antisymm
  · refine (certificateComplexityAt_le (S := S.map e.toEmbedding) ?_).trans_eq ?_
    · intro y hy; apply hs (y ∘ e)
      intro i hi; exact hy (e i) (mem_map.mpr ⟨i, hi, rfl⟩)
    · rw [card_map]; exact hc
  · apply le_certificateComplexityAt; intro T ht
    have h := low (formula k v x) (T.map e.symm.toEmbedding) (by
      intro y hy
      have hz := ht (y ∘ e.symm) (fun j hj ↦ by
        have hh := hy (e.symm j) (mem_map.mpr ⟨j,hj,rfl⟩)
        simpa [Function.comp_apply] using hh)
      simpa [formula, e, Function.comp_assoc] using hz)
    simpa only [card_map, cost] using h

/-- **Worst-input certificate complexity of a balanced alternating tree.**
With $k$ alternating AND/OR layers, independent leaf positions and $2^k$ input bits, the
maximum, over input assignments, of the least number of coordinates fixing the output is
$2^{\lceil k/2\rceil}$. Either gate may be placed at the root.

Source: Arora and Barak, 8 January 2007 draft, Example 11.10, pp. 213–214,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states the exact worst-case
count for the full alternating tree. Here height zero is a single input and either root
orientation is allowed. -/
theorem certificate_worst (k : ℕ) (v : Bool) :
    certificateComplexity (formula k v) = 2 ^ ((k + 1) / 2) := by
  apply le_antisymm
  · apply Finset.sup_le; intro x _; rw [certificate_at]; split
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact le_rfl
  · -- The constant assignment opposite to the absorbing bit attains the maximum, also at `k = 0`.
    let x : BitString (2 ^ k) := fun _ ↦ !v
    have hx : formula k v x = !v := run_constant k v (!v)
    have h := certificateComplexityAt_le_certificateComplexity (formula k v) x
    rwa [certificate_at, hx, ite_eq_right (by cases v <;> decide)] at h

end Cslib.QueryComplexity.AlternatingTree
