/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated inclusion-exclusion on disjoint blocks

On pairwise disjoint finite blocks, even truncations of inclusion-exclusion bound
the product of complements from above for weights in `[0, 1]`. If the weights lie
in `[0, 1/2]` and their sum in each block is at most a common constant `C`, the
relative error is at most `loss C * (1/4)^K`, independently of the number of blocks.
Block `i` uses truncation degree `2 * (K + i)`.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Function

variable {α : Type*}

/-- The expansion of the product of the complements of the weights on `s`, retaining subsets of
size at most `m`. -/
def partialProduct (s : Finset α) (m : ℕ) (x : α → ℝ) : ℝ :=
  ∑ t ∈ s.powerset with t.card ≤ m, ∏ a ∈ t, -x a

/-- The sum of the products of the weights over all subsets of `s` of size `m`. -/
def layer (s : Finset α) (m : ℕ) (x : α → ℝ) : ℝ :=
  ∑ t ∈ s.powerset with t.card = m, ∏ a ∈ t, x a

/-- The product of `1 - x a` over all elements `a` of the finite set `s`. -/
def density (s : Finset α) (x : α → ℝ) : ℝ :=
  ∏ a ∈ s, (1 - x a)

private theorem insert_partialProduct [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (m : ℕ) (x : α → ℝ) :
    partialProduct (insert a s) m x =
      (1 - x a) * partialProduct s m x + x a * (-1) ^ m * layer s m x := by
  unfold partialProduct layer
  rw [sum_filter, sum_powerset_insert ha, sum_filter, sum_filter, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hat := notMem_mono (mem_powerset.mp ht) ha
  rw [card_insert_of_notMem hat, prod_insert hat]
  rcases lt_trichotomy t.card m with h | h | h
  · rw [ite_eq_left h.le, ite_eq_left (show t.card + 1 ≤ m from h), ite_eq_right h.ne]
    ring
  · rw [h, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), ite_eq_left rfl]
    have eq : ∏ b ∈ t, -x b = (-1) ^ m * ∏ b ∈ t, x b := by
      rw [← h, ← prod_const, ← prod_mul_distrib]
      simp
    rw [eq]
    ring
  · rw [ite_eq_right h.not_ge, ite_eq_right (not_le.mpr (Nat.lt_succ_of_lt h)), ite_eq_right h.ne']
    ring

/-- For weights in `[0,1]`, subtract the full product of complements from the
expansion through degree `m`. Multiplying the difference by `(-1)^m` gives a
value between zero and the unsigned layer of degree `m`. -/
theorem bonferroni (s : Finset α) (m : ℕ) (x : α → ℝ) (hx : ∀ a ∈ s, x a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (-1) ^ m * (partialProduct s m x - density s x) ∧
      (-1) ^ m * (partialProduct s m x - density s x) ≤ layer s m x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [partialProduct, density, layer, sum_filter]
    by_cases h : 0 = m <;> simp [h]
  | @insert a s ha ih =>
    obtain ⟨h₀, h₁⟩ := hx a (mem_insert_self ..)
    have hxs := fun b (hb : b ∈ s) => hx b (mem_insert_of_mem hb)
    obtain ⟨hl, hu⟩ := ih hxs
    have hmono : layer s m x ≤ layer (insert a s) m x := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (powerset_mono.mpr (subset_insert _ _))
      · intro t ht _
        exact prod_nonneg fun b hb => (hx b (mem_powerset.mp (mem_filter.mp ht).1 hb)).1
    have hh : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [insert_partialProduct ha,
      show density (insert a s) x = (1 - x a) * density s x from prod_insert ha]
    have he : (-1) ^ m * ((1 - x a) * partialProduct s m x +
        x a * (-1) ^ m * layer s m x - (1 - x a) * density s x) =
        (1 - x a) * ((-1) ^ m * (partialProduct s m x - density s x)) + x a * layer s m x := by
      linear_combination x a * layer s m x * hh
    rw [he]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hl)
      (mul_nonneg h₀ (hl.trans hu)), le_trans (by
        linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h₁)]) hmono⟩

/-- If every weight on `s` is at most one, the product of their complements is nonnegative. -/
theorem density_nonneg {s : Finset α} {x : α → ℝ} (hx : ∀ a ∈ s, x a ≤ 1) :
    0 ≤ density s x :=
  prod_nonneg fun i hi => sub_nonneg.mpr (hx i hi)

/-- If each weight on `s` is at most one, the product of their complements is at most the
exponential of the negative sum of the weights. -/
theorem density_le_exp {s : Finset α} {x : α → ℝ} (hx : ∀ a ∈ s, x a ≤ 1) :
    density s x ≤ Real.exp (-(∑ a ∈ s, x a)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun a h => sub_nonneg.mpr (hx a h))
    fun a _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x a)

private theorem exp_le_density {s : Finset α} {x : α → ℝ}
    (hx : ∀ a ∈ s, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 * ∑ a ∈ s, x a) ≤ density s x := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
  obtain ⟨hl, hu⟩ := hx i hi
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x i))
    (show 0 ≤ 1 - x i by linarith)
  nlinarith

private theorem layer_bound {s : Finset α} (m : ℕ) {x : α → ℝ} (hx : ∀ a ∈ s, 0 ≤ x a) :
    (2 : ℝ) ^ m * layer s m x ≤ Real.exp (2 * ∑ a ∈ s, x a) := by
  calc
    _ = ∑ t ∈ s.powerset with t.card = m, ∏ a ∈ t, 2 * x a := by
      rw [layer, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [prod_mul_distrib, prod_const, (mem_filter.mp ht).2]
    _ ≤ ∑ t ∈ s.powerset, ∏ a ∈ t, 2 * x a :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun t ht _ =>
        prod_nonneg fun a ha => mul_nonneg (by norm_num) (hx _ (mem_powerset.mp ht ha))
    _ ≤ _ := by
      rw [← prod_one_add, mul_sum, Real.exp_sum]
      exact prod_le_prod₀ (fun a h => add_nonneg zero_le_one
        (mul_nonneg (by norm_num) (hx a h)))
          fun a _ => by simpa [add_comm] using Real.add_one_le_exp (2 * x a)

private theorem product_gap {ι : Type*} [DecidableEq ι] (s : Finset ι) (U L B : ι → ℝ)
    (hn : ∀ i, 0 ≤ L i) (hu : ∀ i, L i ≤ U i) (hb : ∀ i, U i - L i ≤ B i) :
    ∏ i ∈ s, U i - ∏ i ∈ s, L i ≤ ∑ i ∈ s, B i * ∏ j ∈ s.erase i, U j := by
  have up : ∀ i, 0 ≤ U i := fun i => (hn i).trans (hu i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hle : ∏ i ∈ s, L i ≤ ∏ i ∈ s, U i := prod_le_prod₀ (fun i _ => hn i) (fun i _ => hu i)
    have he : ∑ i ∈ s, B i * ∏ j ∈ (insert a s).erase i, U j =
        U a * ∑ i ∈ s, B i * ∏ j ∈ s.erase i, U j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := by rintro rfl; exact ha hi
      rw [erase_insert_of_ne hne, prod_insert (by simp [ha])]
      ring
    rw [he]
    have hx := mul_le_mul_of_nonneg_right (hb a) (prod_nonneg (s := s) (fun i _ => up i))
    have hy := mul_le_mul_of_nonneg_left ih (up a)
    have hz := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hle) (sub_nonneg.mpr (hu a))
    linarith only [hx, hy, hz]

variable {J : ℕ} (s : Fin J → Finset α) (K : ℕ)

/-- The even truncation degree `2 * (K + i)` for block `i`. -/
def order (K : ℕ) (i : Fin J) := 2 * (K + i.val)

/-- Multiply the inclusion-exclusion sums over the blocks, truncating block `i` at degree
`2 * (K + i)`. -/
def upper (x : α → ℝ) : ℝ :=
  ∏ i, partialProduct (s i) (order K i) x

/-- The term of the remainder for block `i`, with its layer of degree `2 * (K + i)` multiplied by
the truncated sums for the other blocks. -/
def correction (i : Fin J) (x : α → ℝ) : ℝ :=
  layer (s i) (order K i) x *
    ∏ j ∈ univ.erase i, partialProduct (s j) (order K j) x

/-- Sum over blocks the products obtained from `upper` by retaining just the highest allowed
degree in the chosen block. -/
def remainder (x : α → ℝ) : ℝ := ∑ i, correction s K i x

private theorem even_bounds (i : Fin J) {x : α → ℝ} (hx : ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) 1) :
    density (s i) x ≤ partialProduct (s i) (order K i) x ∧
    partialProduct (s i) (order K i) x - density (s i) x ≤ layer (s i) (order K i) x := by
  simpa only [order, pow_mul, neg_sq, one_pow, one_mul, sub_nonneg] using
    bonferroni (s i) (order K i) x hx

variable [DecidableEq α]

/-- For finitely many pairwise disjoint blocks and weights in `[0,1]`, the product of
truncations at orders `2(K+i)` majorizes the product of all complements. The error is
at most the sum of products obtained by replacing one factor by its last layer. -/
theorem sandwich (hd : Pairwise (Disjoint on s)) {x : α → ℝ}
    (hx : ∀ i, ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) 1) :
    density (univ.biUnion s) x ≤ upper s K x ∧
      upper s K x - density (univ.biUnion s) x ≤ remainder s K x := by
  have hn : ∀ i, 0 ≤ density (s i) x := fun i => density_nonneg fun a h => (hx i a h).2
  have he := fun i => even_bounds s K i (hx i)
  have hv : density (univ.biUnion s) x = ∏ i, density (s i) x :=
    prod_biUnion (fun i _ j _ hij => hd hij)
  rw [hv]
  exact ⟨prod_le_prod₀ (fun i _ => hn i) (fun i _ => (he i).1),
    product_gap univ _ _ _ hn (fun i => (he i).1) (fun i => (he i).2)⟩

/-- Subsets of block `i` of size exactly `2 * (K + i)` if `e = some i`, and of at most that size
otherwise. -/
def choices (e : Option (Fin J)) (i : Fin J) : Finset (Finset α) :=
  (s i).powerset.filter fun t =>
    if e = some i then t.card = order K i else t.card ≤ order K i

/-- All choices of one subset per block, of size at most `2 * (K + i)` in block `i`, with equality
required there if `e = some i`. -/
def expansion (e : Option (Fin J)) :=
  Fintype.piFinset (choices s K e)

/-- For `none` take the upper polynomial. For `some i` keep only the terms of degree `2 * (K + i)`
in block `i`. -/
def blockTerm (e : Option (Fin J)) (x : α → ℝ) : ℝ :=
  match e with
  | none => upper s K x
  | some i => correction s K i x

omit [DecidableEq α] in
/-- For any selection in the expansion, its component at `i` is a subset of block `i` of size at
most `2 * (K + i)`. -/
theorem expansion_subset {e : Option (Fin J)} {t : Fin J → Finset α}
    (ht : t ∈ expansion s K e) (i : Fin J) : t i ⊆ s i ∧ (t i).card ≤ order K i := by
  obtain ⟨hsub, h⟩ := mem_filter.mp (Fintype.mem_piFinset.mp ht i)
  exact ⟨mem_powerset.mp hsub, by split at h <;> omega⟩

omit [DecidableEq α] in
private theorem blockTerm_eq (e : Option (Fin J)) (x : α → ℝ) :
    blockTerm s K e x =
      ∏ i, ∑ t ∈ choices s K e i, ∏ a ∈ t, -x a := by
  cases e with
  | none => simp [blockTerm, upper, choices, partialProduct]
  | some i =>
    rw [← mul_prod_erase univ _ (mem_univ i)]
    unfold blockTerm correction
    dsimp only
    congr 1
    · simp only [choices, ↓reduceIte, layer]
      refine sum_congr rfl fun t ht => ?_
      have h : t.card = 2 * (K + i.val) := (mem_filter.mp ht).2
      calc
        _ = ∏ a ∈ t, (-1 : ℝ) * x a := by
          rw [prod_mul_distrib, prod_const, h, pow_mul]
          norm_num
        _ = _ := by simp
    · refine prod_congr rfl fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      simp [choices, hij, partialProduct]

/-- Exact subset expansion for disjoint blocks. With `e = none` this expands the
upper bound. With `e = some i` it expands the correction at block `i`, requiring
exactly `2(K+i)` selected elements there. Each other block permits up to its cutoff. -/
theorem blockTerm_expansion (hd : Pairwise (Disjoint on s)) (e : Option (Fin J)) (x : α → ℝ) :
    blockTerm s K e x = ∑ t ∈ expansion s K e, ∏ a ∈ univ.biUnion t, -x a := by
  rw [blockTerm_eq, prod_univ_sum]
  refine sum_congr rfl fun t ht => (prod_biUnion ?_).symm
  exact fun i _ j _ hij => Disjoint.mono (expansion_subset s K ht i).1
    (expansion_subset s K ht j).1 (hd hij)

private def cost (C : ℝ) (K i : ℕ) : ℝ :=
  Real.exp (4 * C) * (1 / 4) ^ K * (1 / 2) ^ i

/-- The factor `exp (2 * exp (4 * C))` used to bound the upper polynomial relative to the product
of complements. -/
def majorant (C : ℝ) : ℝ := Real.exp (Real.exp (4 * C) * 2)

/-- The coefficient `2 * exp (4 * C) * majorant C` in the relative bound for the remainder. -/
def loss (C : ℝ) : ℝ := Real.exp (4 * C) * 2 * majorant C

private theorem sum_cost (C : ℝ) (K J : ℕ) :
    ∑ i : Fin J, cost C K i.val ≤ Real.exp (4 * C) * (1 / 4) ^ K * 2 := by
  rw [Fin.sum_univ_eq_sum_range (cost C K)]
  simp only [cost, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)

omit [DecidableEq α] in
private theorem relative_layer (i : Fin J) {x : α → ℝ} {C : ℝ}
    (hx : ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : ∑ a ∈ s i, x a ≤ C) :
    layer (s i) (order K i) x ≤ cost C K i.val * density (s i) x := by
  have hl : Real.exp (-(2 * C)) ≤ density (s i) x :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_le_density hx)
  have hu := (layer_bound (order K i) (fun a h => (hx a h).1)).trans
    (Real.exp_le_exp.mpr (show 2 * ∑ a ∈ s i, x a ≤ 2 * C by linarith))
  calc
    _ ≤ ((2 : ℝ) ^ order K i)⁻¹ * Real.exp (2 * C) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      exact hu
    _ = Real.exp (4 * C) * (1 / 4) ^ K * (1 / 4) ^ i.val * Real.exp (-(2 * C)) := by
      rw [show Real.exp (2 * C) = Real.exp (4 * C) * Real.exp (-(2 * C)) by
        rw [← Real.exp_add]; ring_nf, order, pow_mul,
        ← inv_pow, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num, pow_add]
      ring
    _ ≤ _ := by
      unfold cost
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)) hl
          (Real.exp_pos _).le (by positivity)

omit [DecidableEq α] in
private theorem upper_factor (i : Fin J) {x : α → ℝ} {C : ℝ}
    (hx : ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : ∑ a ∈ s i, x a ≤ C) :
    0 ≤ partialProduct (s i) (order K i) x ∧
    partialProduct (s i) (order K i) x ≤ Real.exp (cost C K i.val) * density (s i) x := by
  have h : ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) 1 := fun a ha =>
    ⟨(hx a ha).1, (hx a ha).2.trans (by norm_num)⟩
  obtain ⟨hl, hu⟩ := even_bounds s K i h
  have h0 := density_nonneg (fun a ha => (h a ha).2)
  refine ⟨h0.trans hl, ?_⟩
  have h1 := hu.trans (relative_layer s K i hx hc)
  exact le_trans (by linarith only [h1])
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (cost C K i.val)) h0)

omit [DecidableEq α] in
private theorem partial_bound (I : Finset (Fin J)) {x : α → ℝ} {C : ℝ}
    (hx : ∀ i, ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : ∀ i, ∑ a ∈ s i, x a ≤ C) :
    ∏ i ∈ I, partialProduct (s i) (order K i) x ≤ majorant C * ∏ i ∈ I, density (s i) x := by
  have hu := fun i => upper_factor s K i (hx i) (hc i)
  have hb : ∑ i ∈ I, cost C K i.val ≤ Real.exp (4 * C) * 2 := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i : Fin J => cost C K i.val)
      (subset_univ I) (fun i _ _ => by unfold cost; positivity)
    refine h.trans ((sum_cost C K J).trans ?_)
    gcongr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have he := prod_le_prod₀ (s := I) (fun i _ => (hu i).1) (fun i _ => (hu i).2)
  rw [prod_mul_distrib, ← Real.exp_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
    (prod_nonneg fun i _ => density_nonneg fun a ha => (hx i a ha).2.trans (by norm_num)))

/-- Suppose the blocks are pairwise disjoint, their weights are in `[0, 1/2]`,
and the sum in each block is at most `C`. For every natural `K`, the upper
polynomial has size at most `majorant C` times the product of the complements.
The sum of the corrections is bounded by `loss C * (1/4)^K` times that same
product, independently of the number of blocks. -/
theorem model_bounds (hd : Pairwise (Disjoint on s)) {x : α → ℝ} {C : ℝ}
    (hx : ∀ i, ∀ a ∈ s i, x a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hc : ∀ i, ∑ a ∈ s i, x a ≤ C) :
    upper s K x ≤ majorant C * density (univ.biUnion s) x ∧
    remainder s K x ≤ loss C * (1 / 4) ^ K * density (univ.biUnion s) x := by
  have hdens : density (univ.biUnion s) x = ∏ i, density (s i) x :=
    prod_biUnion (fun i _ j _ hij => hd hij)
  rw [hdens]
  have h0 : ∀ i, 0 ≤ density (s i) x :=
    fun i => density_nonneg fun a h => (hx i a h).2.trans (by norm_num)
  have hM : 0 ≤ majorant C := (Real.exp_pos _).le
  refine ⟨partial_bound s K univ hx hc, ?_⟩
  calc
    _ ≤ ∑ i : Fin J, cost C K i.val * (majorant C * ∏ j, density (s j) x) := by
      refine sum_le_sum fun i _ => ?_
      have he := mul_le_mul (relative_layer s K i (hx i) (hc i))
        (partial_bound s K (univ.erase i) hx hc)
        (prod_nonneg fun j _ => (upper_factor s K j (hx j) (hc j)).1)
        (mul_nonneg (by unfold cost; positivity) (h0 i))
      refine he.trans_eq ?_
      rw [← mul_prod_erase univ (fun j => density (s j) x) (mem_univ i)]
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (sum_cost C K J)
        (mul_nonneg hM (prod_nonneg fun i _ => h0 i))).trans_eq ?_
      unfold loss
      ring

end MetaMathlibExt.SemigroupPrimes
