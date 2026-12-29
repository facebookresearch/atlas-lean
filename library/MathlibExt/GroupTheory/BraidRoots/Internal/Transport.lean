/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Conjugating two families transported by a permutation

Let `σ` permute a finite set and suppose equal `k`-th powers in a group imply conjugacy. If two
families `a, b` in this group have equal products of `k` successive terms along `σ` from every
starting point, there is a family `c` with `c i * a i = b i * c (σ i)` (`perm_transport`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

/-- The product `a j * a (j + 1) * ⋯` of `m` consecutive terms. -/
def seg {G : Type*} [Group G] (a : ℕ → G) (j : ℕ) : ℕ → G
  | 0 => 1
  | m + 1 => seg a j m * a (j + m)

private theorem seg_add {G : Type*} [Group G] (a : ℕ → G) (j m k : ℕ) :
    seg a j (m + k) = seg a j m * seg a (j + m) k := by
  induction k with
  | zero => simp [seg]
  | succ k ih => rw [← Nat.add_assoc, seg, ih, seg, Nat.add_assoc j, mul_assoc]

private theorem seg_period {G : Type*} [Group G] {a : ℕ → G} {d : ℕ} (h : ∀ j, a (j + d) = a j)
    (j k : ℕ) :
    seg a (j + d) k = seg a j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seg, ih, show j + d + k = j + k + d by omega, h, seg]

private theorem seg_mult {G : Type*} [Group G] {a : ℕ → G} {d : ℕ} (h : ∀ j, a (j + d) = a j)
    (k : ℕ) :
    seg a 0 (d * k) = seg a 0 d ^ k := by
  induction k with
  | zero => simp [seg]
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm, seg_add, seg_period h, ih, pow_succ']

private theorem seg_equal {G : Type*} [Group G] {a b : ℕ → G} {k : ℕ}
    (h : ∀ j, seg a j k = seg b j k)
    (d : ℕ) : seg a 0 (d * k) = seg b 0 (d * k) := by
  induction d with
  | zero => simp [seg]
  | succ d ih => rw [Nat.succ_mul, seg_add, seg_add, ih, h]

private theorem cycle_conjugator {G : Type*} [Group G] {d k : ℕ}
    (H : ∀ x y : G, x ^ k = y ^ k → IsConj x y)
    (a b : ℕ → G) (ha : ∀ j, a (j + d) = a j) (hb : ∀ j, b (j + d) = b j)
    (h : ∀ j, seg a j k = seg b j k) :
    ∃ c : ℕ → G, (∀ j, c (j + d) = c j) ∧ ∀ j, c j * a j = b j * c (j + 1) := by
  have he := seg_equal h d
  rw [seg_mult ha, seg_mult hb] at he
  obtain ⟨g, hg⟩ := isConj_iff.mp (H _ _ he)
  have heq : (seg b 0 d)⁻¹ * g * seg a 0 d = g := by
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp hg, inv_mul_cancel_left]
  refine ⟨fun j => (seg b 0 j)⁻¹ * g * seg a 0 j, ?_, ?_⟩
  · intro j
    dsimp only
    rw [Nat.add_comm j, seg_add, seg_add, seg_period hb, seg_period ha, mul_inv_rev]
    rw [← mul_assoc, mul_assoc _ _ g, mul_assoc _ _ (seg a 0 d), heq]
  · intro j
    dsimp only
    rw [seg, seg, Nat.zero_add, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]

private theorem repeat_eq {X G : Type*} [Finite X] (σ : Equiv.Perm X) (i : X) (u : ℕ → G)
    (h : ∀ l, u (l + Function.minimalPeriod σ i) = u l) (a b : ℕ) (he : (σ ^ a) i = (σ ^ b) i) :
    u a = u b := by
  classical
  cases nonempty_fintype X
  let d := Function.minimalPeriod σ i
  have hd : 0 < d := by
    have ht : Function.IsPeriodicPt σ (Fintype.card (Equiv.Perm X)) i := by
      change (σ ^ Fintype.card (Equiv.Perm X)) i = i
      rw [pow_card_eq_one]; rfl
    exact ht.minimalPeriod_pos Fintype.card_pos
  have mod_eq (j : ℕ) : u (j % d) = u j := by
    have hh (m : ℕ) : u (j % d + m * d) = u (j % d) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]
    have hv := hh (j / d)
    rw [Nat.mul_comm _ d, Nat.mod_add_div] at hv
    exact hv.symm
  have hab : a % d = b % d := by
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := σ) (x := i) (Nat.mod_lt a hd) (Nat.mod_lt b hd)).mp
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq]
    exact he
  rw [← mod_eq a, ← mod_eq b, hab]

/-- For a permutation of a finite set, if `k`-th roots are unique up to conjugacy and the two
families have equal length-`k` products from each index along the permutation, they are related by
`c i * a i = b i * c (σ i)` for some family `c`. -/
theorem perm_transport {X G : Type*} [Finite X] [Group G] {k : ℕ}
    (H : ∀ x y : G, x ^ k = y ^ k → IsConj x y) (σ : Equiv.Perm X) (a b : X → G)
    (h : ∀ i, seg (fun j => a ((σ ^ j) i)) 0 k = seg (fun j => b ((σ ^ j) i)) 0 k) :
    ∃ c : X → G, ∀ i, c i * a i = b i * c (σ i) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let q : X → Q := Quotient.mk _
  let base (i : X) := Quotient.out (q i)
  have hb (i : X) : σ.SameCycle (base i) i := Quotient.exact (Quotient.out_eq (q i))
  choose pos hpos using fun i => (hb i).exists_nat_pow_eq
  let seq (t : X → G) (i : X) (l : ℕ) := t ((σ ^ l) i)
  have periodic (t : X → G) (i : X) (j : ℕ) :
      seq t i (j + Function.minimalPeriod σ i) = seq t i j := by
    have h₀ : (σ ^ Function.minimalPeriod σ i) i = i := Function.iterate_minimalPeriod
    unfold seq
    rw [pow_add, Equiv.Perm.mul_apply, h₀]
  have he (t : X → G) (i : X) (j : ℕ) : seg (seq t i) j k = seg (seq t ((σ ^ j) i)) 0 k := by
    clear h H
    induction k with
    | zero => rfl
    | succ k ih' =>
      rw [seg, seg, ih', Nat.zero_add]
      unfold seq
      rw [Nat.add_comm j k, pow_add, Equiv.Perm.mul_apply]
  have hp (i : X) := cycle_conjugator H (seq a i) (seq b i) (periodic a i) (periodic b i)
    (fun j => by rw [he a, he b]; exact h _)
  choose c hc heq using hp
  refine ⟨fun i => c (base i) (pos i), ?_⟩
  intro i
  have hb' : base (σ i) = base i := by
    apply congrArg Quotient.out
    apply Quotient.sound
    change σ.SameCycle (σ i) i
    exact (show σ.SameCycle i (σ i) from ⟨1, by simp⟩).symm
  have h₁ : (σ ^ (pos (σ i))) (base i) = (σ ^ (pos i + 1)) (base i) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpos, ← hb', hpos]
  have h₂ := repeat_eq σ (base i) _ (hc (base i)) _ _ h₁
  have h₃ := heq (base i) (pos i)
  simp only [seq, hpos] at h₃
  dsimp only
  rw [hb', h₂, h₃]

end MathlibExt.GroupTheory.BraidRoots.Internal
