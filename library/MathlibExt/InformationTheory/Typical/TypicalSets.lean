/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.Typical.AEP
public import MathlibExt.InformationTheory.RandomCodingBound
public import MathlibExt.InformationTheory.ConditionalMutualInformation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Typical sets and jointly typical sets of finite independent samples -/

@[expose] public section

namespace InformationTheory

open Finset Filter Real
open scoped Topology
open MathlibExt.InformationTheory.RandomCodingBound
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

variable {α β : Type*} [Fintype α] [Fintype β]

-- Expectation under the finite product law, split at the first letter.
private lemma sum_cons {n : ℕ} (p : PMF α) (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, blockInputProb p w * f w =
      ∑ a, (p a).toReal * ∑ w : Fin n → α, blockInputProb p w * f (Fin.cons a w) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp (fun w => blockInputProb p w * f w),
    Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  rw [mul_sum]
  apply sum_congr rfl; intro w _
  simp only [Fin.consEquiv_apply, blockInputProb, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private def score {n : ℕ} (g : α → ℝ) (w : Fin n → α) := ∑ i, g (w i)

private lemma moments (p : PMF α) (g : α → ℝ) (hg : ∑ a, (p a).toReal * g a = 0) (n : ℕ) :
    (∑ w : Fin n → α, blockInputProb p w * score g w) = 0 ∧
    (∑ w : Fin n → α, blockInputProb p w * (score g w) ^ 2) =
      n * ∑ a, (p a).toReal * (g a) ^ 2 := by
  classical
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have hs (a : α) (w : Fin n → α) : score g (Fin.cons a w) = g a + score g w := by
      simp [score, Fin.sum_univ_succ]
    constructor
    · rw [sum_cons p (score g)]; simp_rw [hs, mul_add, sum_add_distrib, ← sum_mul,
        sum_blockInputProb, one_mul, ih.1, add_zero]; exact hg
    · rw [sum_cons p (fun w => (score g w) ^ 2)]
      simp_rw [hs, show ∀ z a b : ℝ, z * (a + b) ^ 2 = z * a ^ 2 + (z * b) * (2 * a) + z * b ^ 2 by
        intros; ring, sum_add_distrib, ← sum_mul, sum_blockInputProb, one_mul, ih.1, zero_mul,
        add_zero, ih.2, mul_add, sum_add_distrib, ← sum_mul, sum_toReal_eq_one, one_mul]
      push_cast; ring

open Classical in
-- Only positive-mass strings have a finite sample information.
noncomputable def typicalWords (p : PMF α) (ε : ℝ) (n : ℕ) : Finset (Fin n → α) :=
  univ.filter fun w => 0 < blockInputProb p w ∧
    |-(logb 2 (blockInputProb p w)) / n - shannonEntropy p| ≤ ε

-- The probability of an event in the iid block law.
private noncomputable abbrev mass (p : PMF α) {n : ℕ} (S : Finset (Fin n → α)) :=
  ∑ w ∈ S, blockInputProb p w

private lemma mass_le_one {α : Type*} [Finite α] (p : PMF α) {n : ℕ} (S : Finset (Fin n → α)) :
    mass p S ≤ 1 := by
  let := Fintype.ofFinite α
  rw [← sum_blockInputProb p n]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

-- Concentration of the sample entropy after applying a map to every letter of a block.
open Classical in
private lemma typical_mapped (p : PMF α) (f : α → β) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => mass p (univ.filter fun w : Fin n → α =>
      f ∘ w ∈ typicalWords (p.map f) ε n)) atTop (𝓝 1) := by
  classical
  let q := p.map f
  let g (a : α) := -logb 2 (q (f a)).toReal - shannonEntropy q
  have hg : ∑ a, (p a).toReal * g a = 0 := by
    have hself (b : β) : selfInformationNatsZeroExtension q b = -log (q b).toReal := by
      by_cases h : (q b).toReal = 0 <;> simp [selfInformationNatsZeroExtension, h]
    have he := shannonEntropyNats_eq_sum_mul_selfInformation q
    simp only [shannonEntropyNats_eq_mul_log_two, hself, mul_neg, sum_neg_distrib] at he
    simp only [g, logb, mul_sub, mul_neg, mul_div_assoc', sum_sub_distrib, sum_neg_distrib,
      ← sum_div, ← sum_mul, sum_toReal_eq_one, one_mul]
    rw [sum_toReal_mul_comp p f (fun b => log (q b).toReal)]
    field_simp
    linarith
  let V := ∑ a, (p a).toReal * (g a) ^ 2
  let T (n : ℕ) := univ.filter fun w : Fin n → α => f ∘ w ∈ typicalWords q ε n
  have upper (n : ℕ) : mass p (T n) ≤ 1 := mass_le_one _ _
  have lower (n : ℕ) (hn : 0 < n) : 1 - (V / ε ^ 2) / n ≤ mass p (T n) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have he : 0 < ((n : ℝ) * ε) ^ 2 := by positivity
    have bad (w : Fin n → α) (hw : w ∉ T n) :
        blockInputProb p w ≤ blockInputProb p w * (score g w) ^ 2 / ((n : ℝ) * ε) ^ 2 := by
      by_cases hz : blockInputProb p w = 0
      · simp [hz]
      have hpos (i : Fin n) : 0 < (q (f (w i))).toReal := by
        have h : (p (w i)).toReal ≠ 0 := fun h0 => hz (Finset.prod_eq_zero (mem_univ i) h0)
        exact (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)).trans_le
          (toReal_le_map_apply _ _ _)
      have hprod : 0 < blockInputProb q (f ∘ w) := prod_pos fun i _ => hpos i
      have hnot : ε < |-(logb 2 (blockInputProb q (f ∘ w))) / n - shannonEntropy q| := by
        simpa [T, typicalWords, hprod] using hw
      have hs : score g w = -logb 2 (blockInputProb q (f ∘ w)) - n * shannonEntropy q := by
        simp [score, g, blockInputProb, Real.logb_prod _ _ (fun i _ => (hpos i).ne'),
          sum_sub_distrib]
      have hdev : (n : ℝ) * ε ≤ |score g w| := by
        rw [hs, show -(logb 2 (blockInputProb q (f ∘ w))) - n * shannonEntropy q =
          (-(logb 2 (blockInputProb q (f ∘ w))) / n - shannonEntropy q) * n by field_simp,
          abs_mul, abs_of_pos hn', mul_comm]
        exact mul_le_mul_of_nonneg_right hnot.le hn'.le
      apply (le_div_iff₀ he).2
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      simpa only [sq_abs] using pow_le_pow_left₀ (mul_nonneg hn'.le hε.le) hdev 2
    have hm : mass p ((T n)ᶜ) ≤ V / ε ^ 2 / n := by
      calc
        _ ≤ ∑ w ∈ (T n)ᶜ, blockInputProb p w * (score g w) ^ 2 / ((n : ℝ) * ε) ^ 2 :=
          sum_le_sum fun w hw => bad w (mem_compl.mp hw)
        _ ≤ ∑ w, blockInputProb p w * (score g w) ^ 2 / ((n : ℝ) * ε) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => by
            exact div_nonneg
              (mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (sq_nonneg _)) he.le
        _ = _ := by rw [← sum_div, (moments p g hg n).2]; dsimp [V]; field_simp
    have ht := sum_add_sum_compl (T n) (blockInputProb p)
    rw [sum_blockInputProb] at ht
    change mass p (T n) + mass p (T n)ᶜ = 1 at ht
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 - (V / ε ^ 2)/(n : ℝ))
      (h := fun _ => 1) _ tendsto_const_nhds _ (Eventually.of_forall upper)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (V / ε ^ 2))
  · filter_upwards [eventually_gt_atTop 0] with n hn using lower n hn

private lemma atom_bounds (p : PMF α) {ε : ℝ} {n : ℕ} (hn : 0 < n) {w : Fin n → α}
    (hw : w ∈ typicalWords p ε n) :
    ((2 : ℝ) ^ (n * (shannonEntropy p + ε)))⁻¹ ≤ blockInputProb p w ∧
      blockInputProb p w ≤ ((2 : ℝ) ^ (n * (shannonEntropy p - ε)))⁻¹ := by
  classical
  obtain ⟨hp, ht⟩ := (mem_filter.mp hw).2
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (div_le_iff₀ hn').mp
    (show -logb 2 (blockInputProb p w) / n ≤ shannonEntropy p + ε by linarith)
  have h2 := (le_div_iff₀ hn').mp
    (show shannonEntropy p - ε ≤ -logb 2 (blockInputProb p w) / n by linarith)
  simp only [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨(Real.le_logb_iff_rpow_le one_lt_two hp).mp (by linarith),
    (Real.logb_le_iff_le_rpow one_lt_two hp).mp (by linarith)⟩

/-- **Finite iid typical sets.** For a finite alphabet with law $p$, a word of length $n>0$
is typical with tolerance $ε>0$ if it has positive product probability and its negative
base-two log probability per symbol differs from the entropy $H(p)$ in bits by at most $ε$.
The typical set has probability tending to one as $n$ grows. Its size is at most
$2^{n(H(p)+ε)}$, and is at least $(1-ε)2^{n(H(p)-ε)}$ whenever its probability is at least
$1-ε$.

Source: M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8.
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §11.2, Proposition 11.6, pp. 217–218, gives the iid mass limit and upper
cardinality bound. The finite-block lower cardinality estimate under the stated mass premise
is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem finite_iid_typical_sets (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ w ∈ typicalWords p ε n, blockInputProb p w) atTop (𝓝 1) ∧
    ∀ n : ℕ, 0 < n →
      ((typicalWords p ε n).card : ℝ) ≤ 2 ^ (n * (shannonEntropy p + ε)) ∧
      (1 - ε ≤ ∑ w ∈ typicalWords p ε n, blockInputProb p w →
        (1 - ε) * 2 ^ (n * (shannonEntropy p - ε)) ≤ ((typicalWords p ε n).card : ℝ)) := by
  classical
  constructor
  · simpa [mass, PMF.map_id] using typical_mapped p id hε
  intro n hn
  let T := typicalWords p ε n
  constructor
  · apply (div_le_one (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp
    rw [div_eq_mul_inv]
    calc
      _ = ∑ _w ∈ T, ((2 : ℝ) ^ (n * (shannonEntropy p + ε)))⁻¹ := by simp [T]
      _ ≤ mass p T := sum_le_sum fun _ hw => (atom_bounds p hn hw).1
      _ ≤ 1 := mass_le_one _ _
  · intro hm
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp
    refine hm.trans ?_
    calc
      mass p T ≤ ∑ _w ∈ T, ((2 : ℝ) ^ (n * (shannonEntropy p - ε)))⁻¹ :=
        sum_le_sum fun _ hw => (atom_bounds p hn hw).2
      _ = _ := by simp [T, div_eq_mul_inv]

open Classical in
-- A word of ordered pairs encodes a pair of words without choosing an enumeration.
noncomputable def jointlyTypicalWords (p : PMF (α × β)) (ε : ℝ) (n : ℕ) :
    Finset (Fin n → α × β) :=
  (typicalWords p ε n ∩ univ.filter fun w => Prod.fst ∘ w ∈ typicalWords (p.map Prod.fst) ε n) ∩
    univ.filter fun w => Prod.snd ∘ w ∈ typicalWords (p.map Prod.snd) ε n

open Classical in
private lemma full_inter {α : Type*} [Finite α] [DecidableEq α] (p : PMF α)
    {S T : (n : ℕ) → Finset (Fin n → α)}
    (hS : Tendsto (fun n => mass p (S n)) atTop (𝓝 1))
    (hT : Tendsto (fun n => mass p (T n)) atTop (𝓝 1)) :
    Tendsto (fun n => mass p (S n ∩ T n)) atTop (𝓝 1) := by
  classical
  let := Fintype.ofFinite α
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => mass p (S n) + mass p (T n) - 1)
      (h := fun _ => 1) _ tendsto_const_nhds _ fun _ => mass_le_one _ _
  · simpa using (hS.add hT).sub (tendsto_const_nhds (x := (1 : ℝ)))
  · intro n
    have hm := sum_union_inter (s₁ := S n) (s₂ := T n) (f := blockInputProb p)
    have hu := mass_le_one p (S n ∪ T n)
    dsimp only [mass] at *
    linarith

/-- **Joint typicality for finite iid pairs.** With joint law $p$ and tolerance $ε>0$, a
pair of words is jointly typical if its two marginal words and its joint word all have
positive probability and each negative base-two log probability per symbol is within $ε$ of
its respective entropy. The probability of this set under the iid joint law tends to one.
For $n>0$ its size is at most $2^{n(H(X,Y)+ε)}$. Under independent draws of the two blocks
from their marginal product laws its probability is at most $2^{-n(I(X;Y)-3ε)}$, with
mutual information in bits.

Source: M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8.
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §18.2, Remark 18.2, p. 355, discusses entropic typicality for word pairs.
The three simultaneous tests, their cardinality bound, and the independent-block estimate
with exponent $I(X;Y)-3ε$ are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem finite_iid_joint_typicality (p : PMF (α × β)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ w ∈ jointlyTypicalWords p ε n, blockInputProb p w) atTop (𝓝 1) ∧
    ∀ n : ℕ, 0 < n →
      ((jointlyTypicalWords p ε n).card : ℝ) ≤ 2 ^ (n * (shannonEntropy p + ε)) ∧
      (∑ w ∈ jointlyTypicalWords p ε n, blockInputProb (p.map Prod.fst) (Prod.fst ∘ w) *
        blockInputProb (p.map Prod.snd) (Prod.snd ∘ w)) ≤
        2 ^ (-(n : ℝ) * (finiteMutualInformation p - 3 * ε)) := by
  classical
  constructor
  · let S := typicalWords p ε
    let U (n : ℕ) := univ.filter fun w : Fin n → α × β =>
      Prod.fst ∘ w ∈ typicalWords (p.map Prod.fst) ε n
    let V (n : ℕ) := univ.filter fun w : Fin n → α × β =>
      Prod.snd ∘ w ∈ typicalWords (p.map Prod.snd) ε n
    change Tendsto (fun n => mass p ((S n ∩ U n) ∩ V n)) atTop (𝓝 1)
    refine full_inter p (S := fun n => S n ∩ U n) (T := V) ?_ ?_
    · exact full_inter p (S := S) (T := U) (finite_iid_typical_sets p hε).1
        (typical_mapped p Prod.fst hε)
    · exact typical_mapped p Prod.snd hε
  intro n hn
  let T := jointlyTypicalWords p ε n
  have hsub : T ⊆ typicalWords p ε n := fun w hw => (mem_inter.mp (mem_inter.mp hw).1).1
  have hcard := (show (T.card : ℝ) ≤ (typicalWords p ε n).card by
    exact_mod_cast card_le_card hsub).trans
    ((finite_iid_typical_sets p hε).2 n hn).1
  refine ⟨hcard, ?_⟩
  let A := (2 : ℝ) ^ (n * (shannonEntropy (p.map Prod.fst) - ε))
  let B := (2 : ℝ) ^ (n * (shannonEntropy (p.map Prod.snd) - ε))
  calc
    _ ≤ ∑ _w ∈ T, A⁻¹ * B⁻¹ := by
      apply sum_le_sum; intro w hw
      have hx := (mem_filter.mp (mem_inter.mp (mem_inter.mp hw).1).2).2
      have hy := (mem_filter.mp (mem_inter.mp hw).2).2
      exact mul_le_mul (atom_bounds (p.map Prod.fst) hn hx).2
        (atom_bounds (p.map Prod.snd) hn hy).2 (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
    _ = (T.card : ℝ) * (A⁻¹ * B⁻¹) := by simp
    _ ≤ 2 ^ (n * (shannonEntropy p + ε)) * (A⁻¹ * B⁻¹) :=
      mul_le_mul_of_nonneg_right hcard (by dsimp [A, B]; positivity)
    _ = _ := by
      dsimp [A, B]
      rw [← rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← rpow_add (by norm_num : (0 : ℝ) < 2), ← rpow_add (by norm_num : (0 : ℝ) < 2),
        finiteMutualInformation_eq]; congr 1; ring

end InformationTheory
