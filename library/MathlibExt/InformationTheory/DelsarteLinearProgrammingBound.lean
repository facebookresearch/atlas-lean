/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
public import MathlibExt.InformationTheory.BinaryKrawtchouk
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
import Mathlib.Topology.Order.Compact

/-!
# The Delsarte linear program on the binary cube

The Krawtchouk transforms of a nonempty code's distance distribution are sums of squared
character sums divided by the code size, so the distribution is feasible. Weak duality with
all coefficients equal to one bounds the feasible region, so the objective attains a maximum.
-/

namespace MathlibExt.InformationTheory

open Finset MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

-- The real kernel used in both the primal and the dual constraints.
private noncomputable def kernel (n : ℕ) (k i : Fin (n + 1)) : ℝ :=
  Rat.castHom ℝ ((binaryKrawtchouk n k).eval (i : ℚ))

-- Index zero gives the constant polynomial one.
private theorem kernel_zero (n : ℕ) (i : Fin (n + 1)) : kernel n 0 i = 1 := by
  simp [kernel, binaryKrawtchouk_zero]

-- Orthogonality against the constant polynomial, followed by self-duality, sums a column.
private theorem sum_kernel (n : ℕ) (i : Fin (n + 1)) :
    ∑ k, kernel n k i = if i = 0 then (2 : ℝ) ^ n else 0 := by
  have h := sum_choose_mul_eval_binaryKrawtchouk_mul n i 0
  simp only [binaryKrawtchouk_zero, Polynomial.eval_one, mul_one] at h
  have hc : (n.choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  have hs : ∑ k ∈ range (n + 1), (binaryKrawtchouk n k).eval (i : ℚ) =
      if i.val = 0 then (2 : ℚ) ^ n else 0 := by
    apply mul_left_cancel₀ hc
    rw [mul_sum]
    simp_rw [choose_mul_eval_binaryKrawtchouk_comm n i]
    rw [h]
    split <;> simp_all [mul_comm]
  rw [← Fin.sum_univ_eq_sum_range] at hs
  unfold kernel
  rw [← map_sum, hs]
  by_cases hi : i = 0
  · subst i
    simp
  · simp [hi, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]

-- Record the distance as an index of the finite linear program.
private def distanceIndex {n : ℕ} (p : (Fin n → Bool) × (Fin n → Bool)) : Fin (n + 1) :=
  ⟨hammingDist p.1 p.2, Nat.lt_succ_of_le (by
    simpa using hammingDist_le_card_fintype (x := p.1) (y := p.2))⟩

open BooleanCube in
-- On a pair of words, a character of their difference factors into two characters.
private theorem kernel_distance {n : ℕ} (k : Fin (n + 1)) (x y : BoolCube n) :
    kernel n k (distanceIndex (x, y)) = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      cubeChi n S x * cubeChi n S y := by
  let D := univ.filter fun i ↦ x i ≠ y i
  change Rat.castHom ℝ ((binaryKrawtchouk n k).eval (D.card : ℚ)) = _
  rw [eval_binaryKrawtchouk_eq_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have coord (i : Fin n) : cubeVal (x i) * cubeVal (y i) = if i ∈ D then -1 else 1 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [D, hx, hy]
  simp only [cubeChi, ← prod_mul_distrib, coord, prod_ite_mem, prod_const, map_pow, map_neg,
    map_one]

open BooleanCube in
-- Summing a fixed character over ordered pairs gives the square of its sum over the code.
private theorem sum_kernel_pairs_nonneg {n : ℕ} (C : Finset (BoolCube n)) (k : Fin (n + 1)) :
    0 ≤ ∑ p ∈ C ×ˢ C, kernel n k (distanceIndex p) := by
  have expand (p : BoolCube n × BoolCube n) := kernel_distance k p.1 p.2
  simp_rw [expand]
  rw [sum_comm]
  refine sum_nonneg fun S _ ↦ ?_
  rw [sum_product]
  simpa only [sum_mul_sum] using mul_self_nonneg (∑ x ∈ C, cubeChi n S x)

-- The inner distribution counts ordered pairs by distance and divides by the code size.
private noncomputable def distribution {n : ℕ} (C : Finset (Fin n → Bool))
    (i : Fin (n + 1)) : ℝ :=
  (((C ×ˢ C).filter fun p ↦ distanceIndex p = i).card : ℝ) / C.card

-- A weighted sum over distances is the corresponding sum over pairs, normalized once.
private theorem distribution_sum {n : ℕ} (C : Finset (Fin n → Bool)) (g : Fin (n + 1) → ℝ) :
    ∑ i, distribution C i * g i = (∑ p ∈ C ×ˢ C, g (distanceIndex p)) / C.card := by
  simp only [distribution, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simpa only [sum_const, nsmul_eq_mul] using sum_fiberwise' (C ×ˢ C) distanceIndex g

-- The normalized distributions satisfying the distance and transform constraints.
private def feasibleSet (n d : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {a | a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < i.val → i.val < d → a i = 0) ∧
    (∀ k, 0 ≤ ∑ i, a i * kernel n k i)}

-- A largest code gives a feasible point whose objective is exactly its cardinality.
private theorem codeNumber_feasible (n d : ℕ) :
    ∃ a ∈ feasibleSet n d, ∑ i, a i = (codeNumber n d : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := (isGreatest_codeNumber n d).1
  have hpos : 0 < C.card := hcard ▸ (codeNumber_bounds n d).1
  have hc : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have zero_iff (p : (Fin n → Bool) × (Fin n → Bool)) : distanceIndex p = 0 ↔ p.1 = p.2 := by
    rw [Fin.ext_iff]
    exact hammingDist_eq_zero (x := p.1) (y := p.2)
  refine ⟨distribution C, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [distribution, zero_iff, ← diag_eq_filter, diag_card, div_self hc]
  · intro i
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro i hi hid
    have hempty : ((C ×ˢ C).filter fun p ↦ distanceIndex p = i) = ∅ := by
      refine filter_eq_empty_iff.mpr fun p hp he ↦ ?_
      have hd : hammingDist p.1 p.2 = i.val := congrArg Fin.val he
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      exact (not_lt_of_ge (hC hx hy (hammingDist_pos.mp (hd ▸ hi)))) (hd ▸ hid)
    simp [distribution, hempty]
  · intro k
    rw [distribution_sum]
    exact div_nonneg (sum_kernel_pairs_nonneg C k) (Nat.cast_nonneg _)
  · rw [← hcard]
    simpa [hc] using distribution_sum C (fun _ ↦ 1)

-- Pairing the two transforms bounds every primal objective by every dual certificate.
private theorem weak_duality {n d : ℕ} {a : Fin (n + 1) → ℝ} (ha : a ∈ feasibleSet n d)
    (b : Fin (n + 1) → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hf : ∀ i : Fin (n + 1), i ≠ 0 → d ≤ i.val → ∑ k, b k * kernel n k i ≤ 0) :
    (∑ i, a i) * b 0 ≤ ∑ k, b k * kernel n k 0 := by
  obtain ⟨ha0, hnonneg, hgap, htransform⟩ := ha
  calc
    _ = b 0 * ∑ i, a i * kernel n 0 i := by simp [kernel_zero, mul_comm]
    _ ≤ ∑ k, b k * ∑ i, a i * kernel n k i :=
      single_le_sum (fun k _ ↦ mul_nonneg (hb k) (htransform k)) (mem_univ _)
    _ = ∑ i, a i * ∑ k, b k * kernel n k i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ mul_left_comm ..
    _ ≤ _ := by
      rw [← sum_erase_add univ _ (mem_univ 0), ha0, one_mul]
      apply add_le_of_nonpos_left
      refine sum_nonpos fun i hi ↦ ?_
      have hne := ne_of_mem_erase hi
      by_cases hid : d ≤ i.val
      · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg i) (hf i hne hid)
      · rw [hgap i (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)) (lt_of_not_ge hid), zero_mul]

-- The constraints are closed, and the all-ones dual certificate bounds each coordinate.
private theorem isCompact_feasibleSet (n d : ℕ) : IsCompact (feasibleSet n d) := by
  have hclosed : IsClosed (feasibleSet n d) := by
    simp only [feasibleSet, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter <| ?_
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const).inter ?_
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
  apply (isCompact_Icc (a := (0 : Fin (n + 1) → ℝ)) (b := fun _ ↦ 2 ^ n)).of_isClosed_subset hclosed
  intro a ha
  have hbound := weak_duality ha (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun i hi _ ↦ by simp [sum_kernel, hi])
  simp only [mul_one, one_mul, sum_kernel] at hbound
  exact ⟨ha.2.1, fun i ↦ (single_le_sum (fun j _ ↦ ha.2.1 j) (mem_univ i)).trans hbound⟩

/-- **Delsarte's linear programming bound.** For natural $n,d$, let $A(n,d)$ be the greatest
size of a binary length-$n$ code with distinct words at Hamming distance at least $d$. With
$K_k$ the binary length-$n$ Krawtchouk polynomials, maximize $\sum_{i=0}^n a_i$ over nonnegative
real $a_i$ with $a_0=1$, $a_i=0$ for $0<i<d$, and $\sum_{i=0}^n a_iK_k(i)\ge0$ for each
$0\le k\le n$. The maximum exists and bounds $A(n,d)$ from above. In particular, for real
coefficients $b_0>0$ and $b_k\ge0$ for $1\le k\le n$, put $f(i)=\sum_{k=0}^n b_kK_k(i)$.
If $f(i)\le0$ at each integer $d\le i\le n$, then $A(n,d)\le f(0)/b_0$.

Source: R. J. McEliece, E. R. Rodemich, H. Rumsey and L. R. Welch, [*New upper bounds on the rate of a code via the Delsarte–MacWilliams inequalities*](https://doi.org/10.1109/TIT.1977.1055688), IEEE Transactions on Information Theory 23(2) (1977), §II, (2.2)–(2.4), p. 159, and §III, Theorem 1, p. 161. -/
public theorem delsarteLinearProgrammingBound (n d : ℕ) :
    let K := fun k i : Fin (n + 1) ↦ Rat.castHom ℝ ((binaryKrawtchouk n k).eval (i : ℚ))
    let values : Set ℝ := {s | ∃ a : Fin (n + 1) → ℝ, a 0 = 1 ∧ (∀ i, 0 ≤ a i) ∧
      (∀ i, 0 < i.val → i.val < d → a i = 0) ∧ (∀ k, 0 ≤ ∑ i, a i * K k i) ∧ s = ∑ i, a i}
    (∃ best : ℝ, IsGreatest values best ∧ (codeNumber n d : ℝ) ≤ best) ∧
      ∀ b : Fin (n + 1) → ℝ, 0 < b 0 → (∀ k, k ≠ 0 → 0 ≤ b k) →
        let f := fun i ↦ ∑ k, b k * K k i
        (∀ i, d ≤ i.val → f i ≤ 0) → (codeNumber n d : ℝ) ≤ f 0 / b 0 := by
  intro K values
  obtain ⟨c, hc, hsize⟩ := codeNumber_feasible n d
  constructor
  · obtain ⟨a, ha, hmax⟩ := (isCompact_feasibleSet n d).exists_isMaxOn ⟨c, hc⟩
      (f := fun v ↦ ∑ i, v i) (continuous_finsetSum _ fun i _ ↦ continuous_apply i).continuousOn
    have hopt := isMaxOn_iff.mp hmax
    refine ⟨∑ i, a i, ⟨⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩, ?_⟩, hsize ▸ hopt c hc⟩
    rintro _ ⟨v, hv0, hv, hgap, htrans, rfl⟩
    exact hopt v ⟨hv0, hv, hgap, htrans⟩
  · intro b hb0 hb f hf
    rw [le_div_iff₀ hb0, ← hsize]
    apply weak_duality hc b _ (fun i _ hi ↦ hf i hi)
    intro k
    rcases eq_or_ne k 0 with rfl | h
    · exact hb0.le
    · exact hb k h

end MathlibExt.InformationTheory
