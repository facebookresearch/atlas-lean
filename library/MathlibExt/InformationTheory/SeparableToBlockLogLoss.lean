/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! # Converting separable log loss to joint block log loss -/

namespace InformationTheory

open scoped BigOperators ENNReal

private theorem neg_logb_mass_nonneg {a : ℝ≥0∞} (ha : a ≤ 1) :
    0 ≤ -Real.logb 2 a.toReal := by
  apply neg_nonneg.mpr
  apply Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha

private theorem surprisal_mul_mass {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    surprisal (a * b) = surprisal a + surprisal b := by
  by_cases hza : a = 0
  · simp [hza, surprisal_zero]
  by_cases hzb : b = 0
  · simp [hzb, surprisal_zero]
  have har := ENNReal.toReal_ne_zero.mpr ⟨hza, ne_top_of_le_ne_top ENNReal.one_ne_top ha⟩
  have hbr := ENNReal.toReal_ne_zero.mpr ⟨hzb, ne_top_of_le_ne_top ENNReal.one_ne_top hb⟩
  rw [surprisal_of_ne_zero (mul_ne_zero hza hzb), surprisal_of_ne_zero hza,
    surprisal_of_ne_zero hzb, ENNReal.toReal_mul, Real.logb_mul har hbr, neg_add,
    ENNReal.ofReal_add (neg_logb_mass_nonneg ha) (neg_logb_mass_nonneg hb)]

private theorem surprisal_prod_mass {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≤ 1) :
    surprisal (∏ i ∈ s, w i) = ∑ i ∈ s, surprisal (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [surprisal]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      surprisal_mul_mass (hw i) (Finset.prod_le_one fun j _ => hw j), ih]

private theorem mass_eq_of_surprisal_eq {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : surprisal a = surprisal b) : a = b := by
  by_cases hza : a = 0
  · subst a
    exact (surprisal_eq_top_iff.mp (h.symm.trans surprisal_zero)).symm
  by_cases hzb : b = 0
  · subst b
    exact surprisal_eq_top_iff.mp (h.trans surprisal_zero)
  have hat := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hbt := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  rw [surprisal_of_ne_zero hza, surprisal_of_ne_zero hzb] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (neg_logb_mass_nonneg ha),
    ENNReal.toReal_ofReal (neg_logb_mass_nonneg hb)] at he
  have he' : Real.logb 2 a.toReal = Real.logb 2 b.toReal := by linarith only [he]
  have hl := congrArg (fun t : ℝ => t * Real.log 2) he'
  simp only [Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at hl
  apply (ENNReal.toReal_eq_toReal_iff' hat hbt).mp
  calc
    a.toReal = Real.exp (Real.log a.toReal) := (Real.exp_log (ENNReal.toReal_pos hza hat)).symm
    _ = Real.exp (Real.log b.toReal) := congrArg Real.exp hl
    _ = b.toReal := Real.exp_log (ENNReal.toReal_pos hzb hbt)

private noncomputable def productReport {α : Type*} [Fintype α] {n : ℕ}
    (p : Fin n → PMF α) : PMF (Fin n → α) :=
  PMF.ofFintype (fun x => ∏ i, p i (x i)) (by
    have hs (i : Fin n) : ∑ b, p i b = 1 := by
      simpa only [tsum_fintype] using (p i).tsum_coe
    rw [← Fintype.prod_sum]
    simp only [hs, Finset.prod_const_one])

private theorem productReport_marginal {α : Type*} [Fintype α] {n : ℕ}
    (p : Fin n → PMF α) (i : Fin n) :
    (productReport p).map (fun x => x i) = p i := by
  classical
  apply PMF.ext
  intro b
  let g := fun (j : Fin n) (v : α) =>
    if j = i ∧ v ≠ b then (0 : ℝ≥0∞) else p j v
  have hsum (j : Fin n) : (∑ v, g j v) = if j = i then p i b else 1 := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single b]
      · simp [g]
      · intro v _ hv
        simp [g, hv]
      · simp
    · have hm : ∑ v, p j v = 1 := by simpa only [tsum_fintype] using (p j).tsum_coe
      simpa [g, hj] using hm
  have hprod (x : Fin n → α) :
      (∏ j, g j (x j)) = if b = x i then ∏ j, p j (x j) else 0 := by
    by_cases he : b = x i
    · rw [ite_eq_left he]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, he]
      · simp [g, hj]
    · rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, Ne.symm he])
  calc
    ((productReport p).map (fun x => x i)) b =
        ∑ x : Fin n → α, if b = x i then ∏ j, p j (x j) else 0 := by
          simp only [PMF.map_apply, tsum_fintype, productReport, PMF.ofFintype_apply]
    _ = ∑ x : Fin n → α, ∏ j, g j (x j) :=
      Finset.sum_congr rfl fun x _ => (hprod x).symm
    _ = ∏ j, ∑ v, g j v := by rw [Fintype.prod_sum]
    _ = p i b := by simp [hsum]

/-- **Converting a separable log-loss code to a joint log-loss code keeps the encoder.**
Let the alphabet `α` and the message set `M` be finite and the block length `n` be positive.
Given the block report `Q m` for each message `m`, let `p m i` be its marginal at coordinate
`i`. There are block reports `R m` whose atom masses are the products of these marginals. They
retain each marginal, and for every message and every word their joint log loss per symbol
equals the old separable log loss, even when a predicted symbol has mass zero (both losses are
then infinite). Logarithms are to base 2, so losses are in bits. Consequently the expected
losses agree under every joint law of source words and messages. Only the decoder's report
changes, to the product of its old coordinate marginals: the encoder (deterministic or
randomized), the message set and the per-symbol distortion are unchanged. These are the unique
reports giving the indicated pointwise log losses on all words. No independence of the source
is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.19(a), p. 549, following (V.6), asks for the conversion from
separable to nonseparable block log loss with unchanged `(n,M,D)`. Base 2 gives the bits
specialisation of the source's common-base convention. The finite-alphabet pointwise identity,
preservation of marginals, and uniqueness are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem separable_to_block_log_loss {α M : Type*} [Fintype α] [Fintype M]
    {n : ℕ} (hn : 0 < n) (Q : M → PMF (Fin n → α)) :
    let p := fun m (i : Fin n) => (Q m).map (fun x => x i)
    let L := fun m (x : Fin n → α) =>
      (∑ i, surprisal (p m i (x i))) / (n : ℝ≥0∞)
    ∃ R : M → PMF (Fin n → α),
      (∀ m x, R m x = ∏ i, p m i (x i)) ∧
      (∀ m i, (R m).map (fun x => x i) = p m i) ∧
      (∀ m x, surprisal (R m x) / (n : ℝ≥0∞) = L m x) ∧
      (∀ π : PMF ((Fin n → α) × M),
        (∑ t, π t * (surprisal (R t.2 t.1) / (n : ℝ≥0∞))) =
          ∑ t, π t * L t.2 t.1) ∧
      ∀ S : M → PMF (Fin n → α),
        (∀ m x, surprisal (S m x) / (n : ℝ≥0∞) = L m x) → S = R := by
  classical
  intro p L
  let R := fun m => productReport (p m)
  have hm (m : M) (x : Fin n → α) : R m x = ∏ i, p m i (x i) := by
    simp only [R, productReport, PMF.ofFintype_apply]
  have hL (m : M) (x : Fin n → α) : surprisal (R m x) / (n : ℝ≥0∞) = L m x := by
    dsimp only [L]
    rw [hm, surprisal_prod_mass Finset.univ (fun i => p m i (x i))
      (fun i => (p m i).coe_le_one (x i))]
  refine ⟨R, hm, fun m i => productReport_marginal (p m) i, hL, ?_, ?_⟩
  · intro π
    exact Finset.sum_congr rfl fun t _ => congrArg (π t * ·) (hL t.2 t.1)
  · intro S hS
    funext m
    apply PMF.ext
    intro x
    apply mass_eq_of_surprisal_eq ((S m).coe_le_one x) ((R m).coe_le_one x)
    have he := congrArg (fun v : ℝ≥0∞ => v * (n : ℝ≥0∞)) ((hS m x).trans (hL m x).symm)
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    simpa only [ENNReal.div_mul_cancel hn0 (ENNReal.natCast_ne_top n)] using he

end InformationTheory
