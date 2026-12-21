/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SetSeparatorCode
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import MathlibExt.InformationTheory.EliasOmega
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributional set-separator codes

Every probability distribution on disjoint pairs of subsets of a finite universe admits a
prefix-free separator code of expected length at most twice the expected total size plus seven.
-/

namespace MathlibExt.InformationTheory.SetSeparatorCode

open Finset

private theorem omega_length (n : ℕ+) :
    (EliasOmega.encode n).length ≤ 2 * Nat.log 2 n + 3 := by
  have linear (m : ℕ) : (EliasOmega.blocks m).length ≤ m + 1 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < 5
      · have h₁ : (EliasOmega.blocks 1).length = 0 := by
          rw [EliasOmega.blocks.eq_1]; norm_num
        have hlog : Nat.log 2 2 = 1 := by decide
        have h₂ : (EliasOmega.blocks 2).length = 2 := by
          rw [EliasOmega.blocks.eq_1]
          norm_num [Nat.length_toBitsBE, hlog, h₁]
        interval_cases m <;> rw [EliasOmega.blocks.eq_1] <;>
          norm_num [Nat.length_toBitsBE, hlog, show Nat.log 2 3 = 1 by decide,
            show Nat.log 2 4 = 2 by decide, h₁, h₂]
      let j := Nat.log 2 m
      have hj : 2 ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega : m ≠ 0)).2 (by
        norm_num; omega)
      have hstep : 2 * j + 1 ≤ m := by
        by_cases h : j = 2
        · omega
        have hexp (i : ℕ) (hi : 3 ≤ i) : 2 * i + 1 ≤ 2 ^ i := by
          induction i, hi using Nat.le_induction with
          | base => decide
          | succ i _ ih' => rw [pow_succ]; omega
        exact (hexp j (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
      have hrec := ih (Nat.log 2 m) (Nat.log_lt_self _ (by omega))
      rw [EliasOmega.blocks.eq_1, dite_eq_left (by omega : 2 ≤ m), List.length_append,
        List.length_cons, Nat.length_toBitsBE]
      omega
  rw [EliasOmega.encode, List.length_append, List.length_singleton, EliasOmega.blocks.eq_1]
  split
  · rw [List.length_append, List.length_cons, Nat.length_toBitsBE]
    have := linear (Nat.log 2 n)
    omega
  · simp

private theorem length_bound (n : ℕ+) (k : ℕ) :
    ((EliasOmega.encode n).length : ℝ) ≤ 2 * (k : ℝ) + 3 + 2 * ((n : ℕ) : ℝ) / 2 ^ k := by
  have hl : (Nat.log 2 n : ℝ) ≤ k + ((n : ℕ) : ℝ) / 2 ^ k := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    by_cases h : Nat.log 2 n ≤ k
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
        (by positivity)).trans (by positivity)
    have hd : (Nat.log 2 n - k) * 2 ^ k ≤ (n : ℕ) := calc
      _ ≤ 2 ^ (Nat.log 2 n - k) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
      _ = 2 ^ Nat.log 2 n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := Nat.pow_log_le_self 2 n.ne_zero
    rw [← Nat.cast_sub (by omega : k ≤ Nat.log 2 n)]
    exact_mod_cast hd
  have hc : ((EliasOmega.encode n).length : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) + 3 := by
    exact_mod_cast omega_length n
  rw [mul_div_assoc]
  linarith

variable {U : Type*} [Fintype U]

private abbrev PairOf (U : Type*) := {p : Finset U × Finset U // Disjoint p.1 p.2}

open Classical in
private noncomputable def choices (p : PairOf U) : Finset (Finset U) :=
  Icc p.val.1 p.val.2ᶜ

open Classical in
private theorem count_choices (p : PairOf U) :
    (choices p).card * 2 ^ (p.val.1.card + p.val.2.card) = Fintype.card (Finset U) := by
  have h := Finset.subset_compl_iff_disjoint_right.mpr p.property
  have hc := card_le_card h
  rw [choices, card_Icc_finset h, ← pow_add, Fintype.card_finset]
  have := card_compl_add_card p.val.2
  congr 1
  omega

-- Minimise the expected zero-based index up to an additive one. Inserting any subset at the
-- front can save at most two in expected one-based index on the pairs it separates.
open Classical in
private theorem exists_indices (μ : PairOf U → ℝ) (hμ : ∀ p, 0 ≤ μ p) (ht : ∑ p, μ p = 1) :
    ∃ (r : PairOf U → ℕ) (f : ℕ → Finset U), (∀ p, f (r p) ∈ choices p) ∧
      ∑ p, μ p * ((r p : ℝ) + 1) / 2 ^ (p.val.1.card + p.val.2.card) ≤ 2 := by
  let cost (r : PairOf U → ℕ) := ∑ p, μ p * (r p : ℝ)
  let C := {x : ℝ | ∃ (r : PairOf U → ℕ) (f : ℕ → Finset U),
    (∀ p, f (r p) ∈ choices p) ∧ cost r = x}
  have hC : C.Nonempty := by
    let e := Fintype.equivFin (Finset U)
    let g := fun s => (e s).val
    have hg : Function.Injective g := Fin.val_injective.comp e.injective
    refine ⟨_, fun p => g p.val.1, Function.invFun g, fun p => ?_, rfl⟩
    rw [Function.leftInverse_invFun hg _, choices, mem_Icc]
    exact ⟨le_rfl, Finset.subset_compl_iff_disjoint_right.mpr p.property⟩
  have hb : BddBelow C := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, _, _, rfl⟩
    exact sum_nonneg fun p _ => mul_nonneg (hμ p) (Nat.cast_nonneg _)
  obtain ⟨_, ⟨r, f, hf, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hC
    (show sInf C < sInf C + 1 by linarith)
  refine ⟨r, f, hf, ?_⟩
  let gain (s : Finset U) (p : PairOf U) := if s ∈ choices p then μ p * ((r p : ℝ) + 1) else 0
  have hgain (s : Finset U) : ∑ p, gain s p ≤ 2 := by
    let q := fun p => if s ∈ choices p then 0 else r p + 1
    have hq : cost q ∈ C := by
      refine ⟨q, (fun i => Nat.casesOn (motive := fun _ => Finset U) i s f), fun p => ?_, rfl⟩
      dsimp only [q]
      split
      · assumption
      · exact hf p
    have heq : cost q + ∑ p, gain s p = cost r + 1 := by
      unfold cost
      rw [← ht, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : s ∈ choices p <;> simp [q, gain, h, mul_add]
    linarith [csInf_le hb hq]
  have havg (p : PairOf U) : ∑ s, gain s p = (Fintype.card (Finset U) : ℝ) *
      (μ p * ((r p : ℝ) + 1) / 2 ^ (p.val.1.card + p.val.2.card)) := by
    simp only [gain, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [← count_choices p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card (Finset U) by
    rw [Fintype.card_finset]; positivity)
  rw [mul_sum]
  simp_rw [← havg]
  rw [sum_comm]
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun s _ => hgain s)

open Classical in
/-- **Distributional prefix-free set-separator code.** On a finite universe $U$, let $μ$ be
any nonnegative mass function of total mass one on ordered pairs $(A,B)$ of disjoint subsets.
There exists a deterministic binary code depending on $μ$ whose decoder accepts every element
of $A$ and rejects every element of $B$ for every such pair, including pairs of mass zero.
Distinct emitted words are prefix-incomparable. The expected word length is at most twice
the expectation of $|A|+|B|$ plus seven. Empty sets and the empty universe are allowed. -/
public theorem exists_prefixFree_expected_length_le
    (μ : {p : Finset U × Finset U // Disjoint p.1 p.2} → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (ht : ∑ p, μ p = 1) :
    ∃ c : SetSeparatorCode U, c.IsPrefixFree ∧
      ∑ p, μ p * ((c.enc p).length : ℝ) ≤
        2 * (∑ p, μ p * ((p.val.1.card + p.val.2.card : ℕ) : ℝ)) + 7 := by
  obtain ⟨r, f, hf, hr⟩ := exists_indices μ hμ ht
  let n (p : PairOf U) : ℕ+ := ⟨r p + 1, Nat.succ_pos _⟩
  let read := Function.invFun EliasOmega.encode
  have hread : Function.LeftInverse read EliasOmega.encode :=
    Function.leftInverse_invFun EliasOmega.prefixFree.injective
  let c : SetSeparatorCode U := {
    enc := fun p => EliasOmega.encode (n p)
    sep := fun w x => decide (x ∈ f ((read w).val - 1))
    correct := by
      intro p
      have hp := mem_Icc.mp (hf p)
      have he : {x | decide (x ∈ f ((read (EliasOmega.encode (n p))).val - 1)) = true} =
          (f (r p) : Set U) := by
        ext x
        simp [hread (n p), n]
      rw [he]
      exact ⟨coe_subset.mpr hp.1, disjoint_coe.mpr (subset_compl_iff_disjoint_right.mp hp.2)⟩ }
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ hne hp
    have he : n p = n q := EliasOmega.prefixFree.eq_of_isPrefix hp
    exact hne (Subtype.ext (congrArg EliasOmega.encode he))
  · let k (p : PairOf U) := p.val.1.card + p.val.2.card
    have hpoint (p : PairOf U) : μ p * ((c.enc p).length : ℝ) ≤
        2 * (μ p * (k p : ℝ)) + 3 * μ p + 2 * (μ p * ((r p : ℝ) + 1) / 2 ^ k p) := by
      apply (mul_le_mul_of_nonneg_left (length_bound (n p) (k p)) (hμ p)).trans
      rw [show (n p : ℕ) = r p + 1 from rfl, Nat.cast_add (r p) 1, Nat.cast_one]
      exact le_of_eq (by ring)
    have hs := sum_le_sum (s := univ) fun p _ => hpoint p
    simp only [sum_add_distrib, ← mul_sum, ht] at hs
    dsimp only [k] at hs
    linarith

end MathlibExt.InformationTheory.SetSeparatorCode
