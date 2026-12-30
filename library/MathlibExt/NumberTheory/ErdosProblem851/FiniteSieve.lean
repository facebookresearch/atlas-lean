/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.TruncTransfer
public import MathlibExt.NumberTheory.ErdosProblem851.BlockAccuracy
import MathlibExt.NumberTheory.ErdosProblem851.BlockProduct
import MathlibExt.NumberTheory.ErdosProblem851.AccumulatedError
import Mathlib.Tactic

/-! # A finite block sieve for arbitrary forbidden residue sets -/

namespace MathlibExt.NumberTheory.Brun

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private noncomputable def mainWeight (U D : ι → ℝ) : ℝ :=
  (∏ i, U i) - ∑ i, (U i - D i) * ∏ j ∈ univ.erase i, U j

private theorem mainWeight_eq (U D : ι → ℝ) : mainWeight U D =
    (∏ i, U i) - ∑ i, ((∏ j, U j) - ∏ j, Function.update U i (D i) j) := by
  unfold mainWeight
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, sub_mul,
    mul_prod_erase _ _ (mem_univ i)]

private theorem mainWeight_transfer (N : ℕ) (U D : ℕ → ι → ℝ) (u d : ι → ℝ) (E : ℝ)
    (hu : |(∑ n ∈ range N, ∏ i, U n i) - N * ∏ i, u i| ≤ E)
    (hd : ∀ i, |(∑ n ∈ range N, ∏ j, Function.update (U n) i (D n i) j) -
      N * ∏ j, Function.update u i (d i) j| ≤ E) :
    N * mainWeight u d - (2 * (Fintype.card ι : ℝ) + 1) * E ≤
      ∑ n ∈ range N, mainWeight (U n) (D n) := by
  simp only [mainWeight_eq, sum_sub_distrib, mul_sub, mul_sum]
  rw [sum_comm (s := range N) (t := univ)]
  have herr : (∑ i, ((∑ n ∈ range N, ∏ j, U n j) - ∑ n ∈ range N,
      ∏ j, Function.update (U n) i (D n i) j)) ≤
      (∑ i, (N * (∏ j, u j) - N * ∏ j, Function.update u i (d i) j)) + ∑ _i : ι, 2 * E := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith [(abs_le.mp hu).2, (abs_le.mp (hd i)).1]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at herr ⊢
  rw [sum_comm (s := univ) (t := range N)
    (f := fun i n ↦ ∏ j, Function.update (U n) i (D n i) j)] at herr
  linarith [(abs_le.mp hu).1]

private theorem trunc_update_prod (B : ι → Finset ℕ) (k : ι → ℕ) (i : ι) (v : ℕ) (g : ℕ → ℝ) :
    (∏ j, trunc (B j) (Function.update k i v j) g) =
      ∏ j, Function.update (fun a ↦ trunc (B a) (k a) g) i (trunc (B i) v g) j := by
  apply prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [h]

private theorem trunc_pred_bounds (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    trunc s (2 * k + 1) (fun p ↦ if P p then 1 else 0) ≤ (if ∀ p ∈ s, ¬ P p then (1 : ℝ) else 0) ∧
      (if ∀ p ∈ s, ¬ P p then (1 : ℝ) else 0) ≤
        trunc s (2 * k + 2) (fun p ↦ if P p then 1 else 0) := by
  let H := s.filter P
  have he (j : ℕ) : trunc s j (fun p ↦ if p ∈ H then 1 else 0) =
      trunc s j (fun p ↦ if P p then 1 else 0) := by
    apply sum_congr rfl
    intro t ht
    apply prod_congr rfl
    intro p hp
    have hs := mem_powerset.mp (mem_filter.mp ht).1 hp
    simp [H, hs]
  have hz : s ∩ H = ∅ ↔ ∀ p ∈ s, ¬ P p := by simp [H, Finset.ext_iff]
  simpa only [he, hz] using trunc_hits_bounds s H k

/-- **Finite block sieve with absolute remainder.** For disjoint finite blocks $B_i$ of primes
bounded by $z_i\ge1$, forbid residue sets $A_p$ of local densities $g_p=|A_p|/p\le2/3$ and
choose natural truncation parameters $t_i$. Write $V=\prod(1-g_p)$ over all blocks and
$E=(\prod_i z_i^{2t_i+2})^2$. If $\sum_i\exp(9\sum_{p\in B_i}g_p)/2^{2t_i+1}\le\delta\le1$,
the count of $0\le n<N$ avoiding all the forbidden residues lies between
$N(1-\delta-2\delta e^\delta)V-(2\#\{i\}+1)E$ and $Ne^\delta V+E$. -/
public theorem finite_sieve_bounds (N : ℕ) (B : ι → Finset ℕ) (t z : ι → ℕ)
    (A : (p : ℕ) → Finset (ZMod p)) (hB : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hz : ∀ i, 1 ≤ z i) (hp : ∀ i, ∀ p ∈ B i, p.Prime ∧ p ≤ z i) (δ : ℝ)
    (hg : ∀ i, ∀ p ∈ B i, ((A p).card : ℝ) / p ≤ 2 / 3)
    (hδ : (∑ i, Real.exp (9 * ∑ p ∈ B i, ((A p).card : ℝ) / p) / 2 ^ (2 * t i + 1)) ≤ δ)
    (hsmall : δ ≤ 1) :
    let V := ∏ i, ∏ p ∈ B i, (1 - ((A p).card : ℝ) / p)
    let E := (∏ i, (z i : ℝ) ^ (2 * t i + 2)) ^ 2
    let S := ((range N).filter fun n : ℕ ↦ ∀ i, ∀ p ∈ B i, (n : ZMod p) ∉ A p).card
    N * (1 - δ - 2 * δ * Real.exp δ) * V - (2 * (Fintype.card ι : ℝ) + 1) * E ≤ S ∧
      (S : ℝ) ≤ N * Real.exp δ * V + E := by
  classical
  let k (i : ι) := 2 * t i + 2
  let l (i : ι) := 2 * t i + 1
  let hit (n p : ℕ) : ℝ := if (n : ZMod p) ∈ A p then 1 else 0
  let g (p : ℕ) := ((A p).card : ℝ) / p
  let V (i : ι) := ∏ p ∈ B i, (1 - g p)
  let e (i : ι) := Real.exp (9 * ∑ p ∈ B i, g p) / 2 ^ l i
  let U (n : ℕ) (i : ι) := trunc (B i) (k i) (hit n)
  let D (n : ℕ) (i : ι) := trunc (B i) (l i) (hit n)
  let I (n : ℕ) (i : ι) : ℝ := if ∀ p ∈ B i, (n : ZMod p) ∉ A p then 1 else 0
  let u (i : ι) := trunc (B i) (k i) g
  let d (i : ι) := trunc (B i) (l i) g
  let E := (∏ i, (z i : ℝ) ^ k i) ^ 2
  have hpt n := block_prod_bounds univ (I n) (U n) (D n) fun i _ ↦ by
    have hb := trunc_pred_bounds (B i) (fun p ↦ (n : ZMod p) ∈ A p) (t i)
    exact ⟨by dsimp [I]; split <;> norm_num, hb.2, hb.1⟩
  have hv (i) : 0 ≤ V i := prod_nonneg fun p h ↦ by dsimp [g]; linarith [hg i p h]
  have ha i (j : ℕ) (hj : l i ≤ j) : |trunc (B i) j g - V i| ≤ e i * V i := by
    apply (abs_trunc_sub_le_relative (B i) j g fun p h ↦ ⟨by dsimp [g]; positivity, hg i p h⟩).trans
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (pow_right_mono₀ (by norm_num) hj)
  have hm := relative_block_bounds univ u d V e δ hδ hsmall fun i _ ↦
    ⟨hv i, by dsimp [e]; positivity, ha i _ (by dsimp [k, l]; omega), ha i _ le_rfl⟩
  have hu : |(∑ n ∈ range N, ∏ i, U n i) - N * ∏ i, u i| ≤ E :=
    trunc_transfer N B k z A hB hz hp
  have hdiff (i : ι) := trunc_transfer N B (Function.update k i (l i)) z A hB hz hp
  have hd i : |(∑ n ∈ range N, ∏ j, Function.update (U n) i (D n i) j) -
      N * ∏ j, Function.update u i (d i) j| ≤ E := by
    have hi := hdiff i
    simp only [trunc_update_prod] at hi
    apply hi.trans
    apply pow_le_pow_left₀ (by positivity) _
    apply prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro j _
    apply pow_right_mono₀ (by exact_mod_cast hz j)
    by_cases he : j = i
    · subst j; simp [k, l]
    · simp [he]
  have hmain := mainWeight_transfer N U D u d E hu hd
  have hs : (∑ n ∈ range N, ∏ i, I n i) =
      (((range N).filter fun n : ℕ ↦ ∀ i, ∀ p ∈ B i, (n : ZMod p) ∉ A p).card : ℝ) := by
    simp only [I, prod_boole, mem_univ, forall_const, sum_boole]
  dsimp only
  rw [← hs]
  constructor
  · apply le_trans _ (hmain.trans (sum_le_sum fun n _ ↦ (hpt n).1))
    rw [mul_assoc]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hm.1 (Nat.cast_nonneg N)) _
  · apply (sum_le_sum (fun n (_ : n ∈ range N) ↦ (hpt n).2)).trans
    have hu' := (abs_le.mp hu).2
    have hmodel := mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg N)
    linarith

end MathlibExt.NumberTheory.Brun
