/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DyadicBlocks
import Mathlib.Tactic.Ring

/-!
# Assembling independently chosen balanced cuts in all branches
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def spliceKey {V : Type*} [DecidableEq V] (S : Finset V) (a b : V → ℕ) (v : V) :=
  if v ∈ S then 2 * a v else 2 * b v + 1

private theorem encoding (n q bit : ℕ) (hq : 0 < q) (small : bit < 2) :
    (2 * n + bit) % (2 * q) = 2 * (n % q) + bit := by
  have eq : 2 * n + bit = (2 * q) * (n / q) + (2 * (n % q) + bit) := by
    calc
      _ = 2 * (q * (n / q) + n % q) + bit := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have h := Nat.mod_lt n hq; omega)]

private theorem splice_blocks {V : Type*} [DecidableEq V] (B S : Finset V) (sb : S ⊆ B)
    (a b : V → ℕ) (j i : ℕ) :
    dyadicBlock B (spliceKey S a b) (j + 1) i = if i % 2 = 0 then dyadicBlock S a j (i / 2)
      else dyadicBlock (B \ S) b j (i / 2) := by
  have pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have odd (v : V) := encoding (b v) (2 ^ j) 1 pos (by decide)
  have even (v : V) := Nat.mul_mod_mul_left 2 (a v) (2 ^ j)
  ext v
  by_cases sv : v ∈ S
  · have inside := sb sv
    by_cases par : i % 2 = 0
    · rw [ite_eq_left par]
      simp only [dyadicBlock, Finset.mem_filter, inside, sv, true_and, spliceKey, ↓reduceIte,
        pow_succ, Nat.mul_comm (2 ^ j) 2, even]; omega
    · rw [ite_eq_right par]
      simp only [dyadicBlock, Finset.mem_filter, Finset.mem_sdiff, inside, sv, true_and,
        not_true_eq_false, false_and, iff_false, spliceKey, ↓reduceIte, pow_succ,
        Nat.mul_comm (2 ^ j) 2, even]; omega
  · by_cases par : i % 2 = 0
    · rw [ite_eq_left par]
      simp only [dyadicBlock, Finset.mem_filter, sv, false_and, iff_false, spliceKey,
        ↓reduceIte, pow_succ, Nat.mul_comm (2 ^ j) 2, odd]; omega
    · rw [ite_eq_right par]
      simp only [dyadicBlock, Finset.mem_filter, Finset.mem_sdiff, sv, not_false_eq_true, and_true,
        spliceKey, ↓reduceIte, pow_succ, Nat.mul_comm (2 ^ j) 2, odd]
      exact and_congr_right fun _ ↦ by omega

private theorem inherit_size {n m q x : ℕ} (hq : 0 < q) (small : n / 2 ≤ m) (big : m ≤ (n + 1) / 2)
    (below : m / q ≤ x) (above : x ≤ (m + q - 1) / q) :
    n / (2 * q) ≤ x ∧ x ≤ (n + 2 * q - 1) / (2 * q) := by
  constructor
  · rw [← Nat.div_div_eq_div_mul]; exact (Nat.div_le_div_right small).trans below
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have bound := (Nat.le_div_iff_mul_le hq).mp above
    rw [show x * (2 * q) = 2 * (x * q) by ring]; omega

private theorem root_block {K : Type*} (A : Finset K) (f : K → ℕ) : dyadicBlock A f 0 0 = A :=
  Finset.filter_eq_self.mpr fun x _ ↦ Nat.mod_one (f x)

/-- **Iterating a host-dependent balanced splitting rule.** Suppose a property of two
active populations at remaining height $l+1$ always passes to both matched children of
some balanced split, possibly chosen using the full parent data. The smaller child in
each population has the floor half-size. Then for an initial node of height $L$ with the
property, there are two numberings whose associated blocks at every depth $j\le L$ have
the property at height $L-j$. In each population the block sizes are between the floor
and ceiling of its original size divided by $2^j$. No simultaneous random choice or
probability estimate over the nodes of an entire level is required.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; local-to-tree balanced refinement)][glockKuhnLoOsthus2023]. -/
public theorem tree_of_balanced_splits {V I : Type*} [DecidableEq V] [DecidableEq I]
    (Good : ℕ → Finset V → Finset I → Prop) (split : ∀ l B P, Good (l + 1) B P →
      ∃ S ⊆ B, ∃ Q ⊆ P, S.card = B.card / 2 ∧ Q.card = P.card / 2 ∧
        Good l S Q ∧ Good l (B \ S) (P \ Q)) (L : ℕ) (B : Finset V) (P : Finset I)
    (initial : Good L B P) : ∃ (num : V → ℕ) (key : I → ℕ), ∀ j ≤ L, ∀ i < 2 ^ j,
      let S := dyadicBlock B num j i
      let Q := dyadicBlock P key j i
      Good (L - j) S Q ∧ B.card / 2 ^ j ≤ S.card ∧ S.card ≤ (B.card + 2 ^ j - 1) / 2 ^ j ∧
      P.card / 2 ^ j ≤ Q.card ∧ Q.card ≤ (P.card + 2 ^ j - 1) / 2 ^ j := by
  classical
  induction L generalizing B P with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun j small i valid ↦ ?_⟩
    have eq : j = 0 := by omega
    subst j; have eq : i = 0 := by simpa using valid
    subst i; simpa [root_block] using initial
  | succ L ih =>
    obtain ⟨S, sb, Q, qp, sc, qc, low, high⟩ := split L B P initial
    obtain ⟨a, b, first⟩ := ih S Q low
    obtain ⟨u, v, second⟩ := ih (B \ S) (P \ Q) high
    refine ⟨spliceKey S a u, spliceKey Q b v, fun j small i valid ↦ ?_⟩
    cases j with
    | zero =>
      have eq : i = 0 := by simpa using valid
      subst i; simpa [root_block] using initial
    | succ j =>
      dsimp only
      rw [splice_blocks _ _ sb, splice_blocks _ _ qp]; rw [pow_succ] at valid ⊢
      have hv : i / 2 < 2 ^ j := (Nat.div_lt_iff_lt_mul (by decide)).mpr valid
      have hj : j ≤ L := Nat.le_of_succ_le_succ small
      have pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      rw [Nat.mul_comm (2 ^ j) 2]; simp only [Nat.succ_sub_succ_eq_sub]
      by_cases par : i % 2 = 0
      · simp only [par, ↓reduceIte]; obtain ⟨g, lo, hi, lo', hi'⟩ := first j hj _ hv
        exact ⟨g, (inherit_size pos sc.ge (by omega) lo hi).1,
          (inherit_size pos sc.ge (by omega) lo hi).2, inherit_size pos qc.ge (by omega) lo' hi'⟩
      · simp only [par, ↓reduceIte]; obtain ⟨g, lo, hi, lo', hi'⟩ := second j hj _ hv
        have bs := Finset.card_sdiff_of_subset sb; have ps := Finset.card_sdiff_of_subset qp
        have cb := inherit_size (n := B.card) pos (by omega) (by omega) lo hi
        have cq := inherit_size (n := P.card) pos (by omega) (by omega) lo' hi'
        exact ⟨g, cb.1, cb.2, cq⟩

end MathlibExt.Combinatorics.UniversalCycles
