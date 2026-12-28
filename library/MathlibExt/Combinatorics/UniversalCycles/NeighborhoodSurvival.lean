/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ProposalConcentration
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Avoidance of a union of neighborhoods with small common marking mass
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Weighted union bound for finite neighborhoods.** For weights $p_i\ge0$ on the
letters of a union, summing their weight once is bounded by summing over every individual
neighborhood, including repeated occurrences.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: union bound)][glockKuhnLoOsthus2023]. -/
public theorem neighborhood_mass_le {I E : Type*} [DecidableEq I] (p : I → ℝ)
    (pos : ∀ i, 0 ≤ p i) (T : Finset E) (A : E → Finset I) :
    (∑ i ∈ T.biUnion A, p i) ≤ ∑ e ∈ T, ∑ i ∈ A e, p i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T fresh ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert fresh]
    have split := Finset.sum_union_inter (s₁ := A e) (s₂ := T.biUnion A) (f := p)
    linarith [Finset.sum_nonneg (s := A e ∩ T.biUnion A) (fun i _ ↦ pos i)]

private theorem union_error {I E : Type*} [DecidableEq I] (p : I → ℝ) (pos : ∀ i, 0 ≤ p i)
    (T : Finset E) (A : E → Finset I) (η γ l : ℝ) (hl : 0 ≤ l)
    (load : ∀ e ∈ T, |(∑ i ∈ A e, p i) - η| ≤ γ)
    (pair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → (∑ i ∈ A e ∩ A f, p i) ≤ l) :
    |(∑ i ∈ T.biUnion A, p i) - T.card * η| ≤ T.card * γ + (T.card : ℝ)^2 * l := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T fresh ih =>
    have he := Finset.mem_insert_self e T
    have inT (f) (hf : f ∈ T) := Finset.mem_insert_of_mem (b := e) hf
    have old := ih (fun f hf ↦ load f (inT f hf)) (fun f hf g hg ↦ pair f (inT f hf) g (inT g hg))
    have inc : A e ∩ T.biUnion A ⊆ T.biUnion (fun f ↦ A e ∩ A f) := by
      intro i hi; obtain ⟨ie,used⟩ := Finset.mem_inter.mp hi
      obtain ⟨f,hf,h⟩ := Finset.mem_biUnion.mp used
      exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_inter.mpr ⟨ie,h⟩⟩
    have cross : (∑ i ∈ A e ∩ T.biUnion A, p i) ≤ T.card * l := calc
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ ↦ pos i)
      _ ≤ _ := neighborhood_mass_le p pos T (fun f ↦ A e ∩ A f)
      _ ≤ _ := by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun f hf ↦
                    pair e he f (inT f hf) (fun eq ↦ fresh (eq.symm ▸ hf))
    have split := Finset.sum_union_inter (s₁ := A e) (s₂ := T.biUnion A) (f := p)
    have nn := Finset.sum_nonneg (s := A e ∩ T.biUnion A) (fun i _ ↦ pos i)
    obtain ⟨lo,hi⟩ := abs_le.mp old; obtain ⟨el,eh⟩ := abs_le.mp (load e he)
    rw [Finset.biUnion_insert,Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) hl]

private theorem product_error {I : Type*} (p : I → ℝ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (U : Finset I) (a : ℝ) (cap : ∀ i ∈ U, p i ≤ a) :
    |(∏ i ∈ U, (1 - p i)) - Real.exp (-(∑ i ∈ U, p i))| ≤ a * ∑ i ∈ U, p i := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U fresh ih =>
    have step := ih fun j hj ↦ cap j (Finset.mem_insert_of_mem hj)
    let Q := ∏ j ∈ U, (1 - p j)
    let x := ∑ j ∈ U, p j
    have pos : 0 ≤ x := Finset.sum_nonneg fun j _ ↦ (valid j).1
    have en : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos)
    have pp := valid i
    have rem : |(1 - p i) - Real.exp (-p i)| ≤ (p i)^2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := -p i) (by
        rw [abs_neg,abs_of_nonneg pp.1]; exact pp.2)
      rw [abs_sub_comm,show Real.exp (-p i) - (1 - p i) = Real.exp (-p i) - 1 - -p i by ring]
      simpa only [neg_sq] using h
    have split : (1 - p i) * Q - Real.exp (-p i) * Real.exp (-x) =
        (1 - p i) * (Q - Real.exp (-x)) + ((1 - p i) - Real.exp (-p i)) * Real.exp (-x) := by ring
    rw [Finset.prod_insert fresh,Finset.sum_insert fresh,neg_add,Real.exp_add]
    change |(1 - p i) * Q - Real.exp (-p i) * Real.exp (-x)| ≤ a * (p i + x)
    rw [split]; apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr pp.2),abs_of_pos (Real.exp_pos _)]
    have one := mul_le_mul_of_nonneg_right (show 1 - p i ≤ 1 by linarith [pp.1])
      (abs_nonneg (Q - Real.exp (-x)))
    have two := mul_le_mul_of_nonneg_left en (abs_nonneg ((1 - p i) - Real.exp (-p i)))
    change |Q - Real.exp (-x)| ≤ a * x at step
    nlinarith [mul_le_mul_of_nonneg_right (cap i (Finset.mem_insert_self ..)) pp.1]

private theorem exp_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have ordered (a b : ℝ) (hp : 0 ≤ a) (le : a ≤ b) : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    have ex := Real.add_one_le_exp (a - b)
    have ef : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    have one : 0 ≤ 1 - Real.exp (a - b) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr le))
    rw [show -b = -a + (a - b) by ring,Real.exp_add,← mul_one_sub]
    exact (mul_le_mul_of_nonneg_right ef one).trans (by linarith)
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]; exact ordered x y hx h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]; exact ordered y x hy h

/-- **Product estimate for simultaneous avoidance.** For each $e\in T$ let $A_e$ be its proposal
indices. Suppose $p_i\in[0,1]$, $p_i\le a$, each sum over $A_e$ differs from $\eta$ by at most
$\gamma$, and every sum over $A_e\cap A_f$ for distinct $e,f\in T$ is at most $\lambda$, where
$a,\eta,\lambda\ge0$. Put $m=|T|$. The product $\prod_{i\in\bigcup_e A_e}(1-p_i)$ differs from
$e^{-m\eta}$ by at most $am(\eta+\gamma)+m\gamma+m^2\lambda$. This product is the probability of
no mark under independent marking. For fixed $\eta$ and bounded $m$, the error bound tends to
zero as $a,\gamma,\lambda$ tend to zero.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; overlap and Bernoulli product error)][glockKuhnLoOsthus2023]. -/
public theorem joint_avoidance_estimate {I E : Type*} [DecidableEq I] (p : I → ℝ)
    (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (T : Finset E) (A : E → Finset I) (η γ l a : ℝ)
    (hη : 0 ≤ η) (hl : 0 ≤ l) (ha : 0 ≤ a) (cap : ∀ i, p i ≤ a)
    (load : ∀ e ∈ T, |(∑ i ∈ A e, p i) - η| ≤ γ)
    (pair : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → (∑ i ∈ A e ∩ A f, p i) ≤ l) :
    |(∏ i ∈ T.biUnion A, (1 - p i)) - Real.exp (-(T.card * η))| ≤
      a * (T.card * (η + γ)) + (T.card * γ + (T.card : ℝ)^2 * l) := by
  let x := ∑ i ∈ T.biUnion A, p i
  have pos := fun i ↦ (valid i).1
  have up : x ≤ T.card * (η + γ) := (neighborhood_mass_le p pos T A).trans (by
    rw [← nsmul_eq_mul,← Finset.sum_const]; apply Finset.sum_le_sum; intro e he
    linarith [(abs_le.mp (load e he)).2])
  apply (abs_sub_le _ (Real.exp (-x)) _).trans; apply add_le_add
  · exact (product_error p valid _ a (fun i _ ↦ cap i)).trans (mul_le_mul_of_nonneg_left up ha)
  · exact (exp_gap (Finset.sum_nonneg (fun i _ ↦ pos i)) (mul_nonneg (Nat.cast_nonneg _) hη)).trans
      (union_error p pos T A η γ l hl load pair)

end MathlibExt.Combinatorics.UniversalCycles
