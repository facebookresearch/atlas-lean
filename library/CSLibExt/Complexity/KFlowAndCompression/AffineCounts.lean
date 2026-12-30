/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SparseHashCoverage
public import MathlibExt.Complexity.BlackBoxCoinFixing
import Mathlib.Tactic

/-!
# Simultaneous tests for the sizes of fibers

A ballot requires two independent affine maps to hit zero. The same finite roster of pairs
works at every promised input. No algorithm needs to count a fiber or to choose the roster.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open Finset MathlibExt.Complexity.AffineHash BlackBoxCoinFixing

/-- Roster for a family of at most `2 ^ n` sets, hashing `d` bits to `k` bits. -/
abbrev Roster (n d k : ℕ) := Fin (2 * (6 * (n + 1))) → Seed d k × Seed d k

variable {n d k : ℕ} {R : Type}

open Classical in
/-- A strict majority of the pairs hit zero on the set, possibly at different points. -/
noncomputable def accepts (e : R → Bits d) (h : Roster n d k) (S : Finset R) : Bool :=
  vote fun i => decide ((∃ r ∈ S, eval (h i).1 (e r) = 0) ∧
    (∃ r ∈ S, eval (h i).2 (e r) = 0))

/-- The two size promises at level `k`. At level zero all nonempty sets must pass. -/
def Accurate (k w : ℕ) (a : Bool) : Prop :=
  ((8 * 2 ^ k ≤ w ∨ (k = 0 ∧ 0 < w)) → a = true) ∧ (a = true → 2 ^ k ≤ 4 * w)

private theorem marginal (x : Bits d) :
    #{s : Seed d k | eval s x = 0} * 2 ^ k = Fintype.card (Seed d k) := by
  have he (A : Matrix (Fin k) (Fin d) (ZMod 2)) (b : Bits k) :
      eval (A, b) x = 0 ↔ b = -A.mulVec x := by
    change A.mulVec x + b = 0 ↔ _
    rw [add_comm, eq_neg_iff_add_eq_zero]
  simp only [Seed, card_filter, Fintype.sum_prod_type, he]
  simp [Fintype.card_prod, Bits, ZMod.card]

/-- The zero-target specialization of `AffineHash.jointProbability_eval`, cleared of
denominators. -/
private theorem pair_count {x y : Bits d} (hne : x ≠ y) :
    #{s : Seed d k | eval s x = 0 ∧ eval s y = 0} * (2 ^ k) ^ 2 =
      Fintype.card (Seed d k) := by
  have h := jointProbability_eval hne (0 : Bits k) 0
  rw [jointProbability, div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity)] at h
  rw [Nat.mul_comm 2 k, pow_mul] at h
  simp only [jointCount, Prod.mk.injEq] at h
  exact_mod_cast h

private def trials (S : Finset (Bits d)) (s : Seed d k) : ℕ :=
  #{x ∈ S | eval s x = 0}

private theorem moments (S : Finset (Bits d)) :
    (∑ s : Seed d k, trials S s) * 2 ^ k = S.card * Fintype.card (Seed d k) ∧
    (∑ s : Seed d k, (trials S s) ^ 2) * (2 ^ k) ^ 2 ≤
      S.card * (2 ^ k + S.card) * Fintype.card (Seed d k) := by
  have h (x : Bits d) : (∑ s : Seed d k, if eval s x = 0 then 1 else 0) * 2 ^ k =
      Fintype.card (Seed d k) := by simpa only [card_filter] using marginal (k := k) x
  constructor
  · simp only [trials, card_filter]
    rw [sum_comm, sum_mul]
    simp_rw [h]
    simp
  · let N := Fintype.card (Seed d k)
    let I (x : Bits d) (s : Seed d k) : ℕ := if eval s x = 0 then 1 else 0
    have bound (x y : Bits d) :
        (∑ s : Seed d k, I x s * I y s) * (2 ^ k) ^ 2 ≤
          (if y = x then 2 ^ k * N else 0) + N := by
      by_cases hy : y = x
      · subst y
        have hh : (∑ s, I x s * I x s) * (2 ^ k) ^ 2 = 2 ^ k * N := by
          rw [sq, ← mul_assoc, mul_comm _ (2 ^ k)]
          have hij (s : Seed d k) : I x s * I x s = I x s := by unfold I; split <;> simp
          simp_rw [hij]
          exact congrArg (2 ^ k * ·) (h x)
        simp only [hh, ↓reduceIte]
        exact Nat.le_add_right _ _
      · simp only [hy, ↓reduceIte, zero_add]
        refine le_of_eq ?_
        simpa [card_filter, I, ite_and, N] using pair_count (k := k) hy
    have he (s : Seed d k) : (trials S s) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, I x s * I y s := by
      simp only [sq, trials, card_filter, I, sum_mul_sum]
    simp_rw [he]
    rw [sum_comm, sum_mul]
    calc
      _ ≤ ∑ x ∈ S, (2 ^ k * N + S.card * N) := by
        apply sum_le_sum
        intro x hx
        rw [sum_comm, sum_mul]
        simpa [sum_add_distrib, hx] using sum_le_sum (s := S) (fun y _ => bound x y)
      _ = _ := by rw [sum_const, smul_eq_mul]; unfold N; ring

private def hits (S : Finset (Bits d)) (k : ℕ) : Finset (Seed d k) :=
  univ.filter fun s => ∃ x ∈ S, eval s x = 0

private theorem hit_bounds (S : Finset (Bits d)) (k : ℕ) :
    let N := Fintype.card (Seed d k)
    let H := (hits S k).card
    H * 2 ^ k ≤ S.card * N ∧ S.card * N ≤ H * (2 ^ k + S.card) := by
  intro N H
  obtain ⟨hm, hs⟩ := moments (k := k) S
  let T : Seed d k → ℕ := trials S
  let A := hits S k
  have ha (s : Seed d k) : s ∈ A ↔ 0 < T s := by
    simp [A, hits, T, trials, card_pos, Finset.Nonempty]
  have he : ∑ s ∈ A, T s = ∑ s, T s := by
    apply sum_subset (subset_univ _)
    exact fun s _ h => Nat.eq_zero_of_not_pos (mt (ha s).mpr h)
  constructor
  · rw [← hm]
    apply Nat.mul_le_mul_right
    rw [← he]
    have hsum : (∑ _i ∈ A, (1 : ℕ)) ≤ ∑ i ∈ A, T i :=
      sum_le_sum fun i hi => (ha i).mp hi
    simpa only [sum_const, smul_eq_mul, mul_one] using hsum
  · by_cases h0 : S.card = 0
    · simp [h0]
    have hc : (∑ s, T s) ^ 2 ≤ H * ∑ s, (T s) ^ 2 := by
      rw [← he]
      refine le_trans ?_ (Nat.mul_le_mul_left H
        (sum_le_univ_sum_of_nonneg (s := A) fun _ => Nat.zero_le _))
      simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
        sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) T
    have hn : 0 < N := Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero h0) hn)
    calc
      _ = (∑ s, T s) ^ 2 * (2 ^ k) ^ 2 := by rw [← mul_pow, sq (_ * _), hm]
      _ ≤ H * ((∑ s, T s ^ 2) * (2 ^ k) ^ 2) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hc
      _ ≤ H * (S.card * (2 ^ k + S.card) * N) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

private theorem large_hits {S : Finset (Bits d)}
    (hl : 8 * 2 ^ k ≤ S.card ∨ k = 0 ∧ 0 < S.card) :
    8 * Fintype.card (Seed d k) ≤ 9 * (hits S k).card := by
  rcases hl with hl | ⟨rfl, hs⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card by exact lt_of_lt_of_le (by positivity) hl)
    nlinarith [(hit_bounds S k).2, Nat.mul_le_mul_left (hits S k).card hl]
  · obtain ⟨x, hx⟩ := card_pos.mp hs
    have he : hits S 0 = univ := by
      refine eq_univ_of_forall fun s => mem_filter.mpr ⟨mem_univ _, x, hx, ?_⟩
      exact funext fun i => Fin.elim0 i
    rw [he, card_univ]
    omega

/-- One roster settles both size promises for a family of at most `2 ^ n` subsets,
provided `e` embeds the ground set into `d` bits. -/
theorem exists_roster {X : Type} [Fintype X] (hx : Fintype.card X ≤ 2 ^ n)
    {e : R → Bits d} (he : Function.Injective e) (S : X → Finset R) (k : ℕ) :
    ∃ h : Roster n d k, ∀ x, Accurate k (S x).card (accepts e h (S x)) := by
  classical
  let T := fun x => (S x).image e
  have hT (x) : (T x).card = (S x).card := card_image_of_injective _ he
  let big := fun x => 8 * 2 ^ k ≤ (T x).card ∨ k = 0 ∧ 0 < (T x).card
  let small := fun x => 4 * (T x).card < 2 ^ k
  let D := {x : X // big x ∨ small x}
  let ballot (x : X) (u : Seed d k × Seed d k) := decide
    ((∃ r ∈ S x, eval u.1 (e r) = 0) ∧ (∃ r ∈ S x, eval u.2 (e r) = 0))
  have hb (x : X) : #{u | ballot x u = true} = (hits (T x) k).card ^ 2 := by
    rw [sq, ← card_product]
    congr 1
    ext u
    simp [hits, ballot, T]
  have hp (x : D) : 2 * Fintype.card (Seed d k × Seed d k) ≤
      3 * #{u | ballot x.val u = decide (big x.val)} := by
    rw [Fintype.card_prod]
    by_cases hx' : big x.val
    · simp only [hx', decide_true, hb]
      have hsq := Nat.pow_le_pow_left (large_hits hx') 2
      nlinarith [sq_nonneg (hits (T x.val) k).card]
    · have hs : 4 * (T x.val).card < 2 ^ k := x.property.resolve_left hx'
      have hu : 4 * (hits (T x.val) k).card ≤ Fintype.card (Seed d k) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k by positivity)
        nlinarith [(hit_bounds (T x.val) k).1, Nat.mul_le_mul_right (Fintype.card (Seed d k)) hs.le]
      have hsum := card_filter_add_card_filter_not (s := univ) (fun u => ballot x.val u = true)
      rw [card_univ, Fintype.card_prod] at hsum
      simp only [Bool.not_eq_true, hb] at hsum
      simp only [hx', decide_false]
      nlinarith [Nat.pow_le_pow_left hu 2]
  have hc : Fintype.card D ≤ 2 ^ n := (Fintype.card_subtype_le _).trans hx
  obtain ⟨h, hh⟩ := common_roster (fun x : D => ballot x.val) (fun x => decide (big x.val)) hp
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) (repetitions n))
  refine ⟨h, fun x => ?_⟩
  rw [← hT]
  constructor
  · intro hbig
    exact (hh ⟨x, Or.inl hbig⟩).trans (decide_eq_true hbig)
  · intro ha
    by_contra! hs
    have hbig : big x := of_decide_eq_true ((hh ⟨x, Or.inr hs⟩).symm.trans ha)
    unfold big at hbig
    rcases hbig with hbig | ⟨rfl, hpos⟩
    · omega
    · rw [pow_zero] at hs
      omega

end Cslib.Complexity.AndCompression
