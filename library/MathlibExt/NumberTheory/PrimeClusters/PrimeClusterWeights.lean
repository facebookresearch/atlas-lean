/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClusters.ExpansionSum
public import MathlibExt.NumberTheory.PrimeClusters.ProductProfile
import Mathlib.Tactic

/-!
# Sieve weights on a fixed residue class

We first sum over the subsets of primes for each pair of scale choices and then over
the scales. This keeps the bound on the forced part of every modulus in both sums.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ} {W R : ℕ}

private noncomputable def subsetFactor (h : ι → ℕ) (A : ℕ → Finset ι) (s : Finset ℕ)
    (x : ℕ) : ℝ := ∏ p ∈ s, shiftFactor p (A p) (hitSlot h p x)

private noncomputable def subsetSum (P : Finset ℕ) (R : ℕ) (h : ι → ℕ)
    (A : ℕ → Finset ι) (x : ℕ) : ℝ := ∑ s ∈ shortSubsets P R, subsetFactor h A s x

/-- For each scale vector `u`, sum the products of the shift factors at `x` over subsets
of `P` with product at most `R`, using the active slots at each member of the subset.
Weight these sums by `profileWeight u`, add over `u` and square the result. -/
@[expose] public noncomputable def clusterWeight (P : Finset ℕ) (R Y r : ℕ)
    (h : ι → ℕ) (x : ℕ) : ℝ :=
  (∑ u : ι → Fin r, profileWeight u * ∑ s ∈ shortSubsets P R,
    ∏ p ∈ s, shiftFactor p (activeSlots Y u p) (hitSlot h p x)) ^ 2

/-- Each sieve weight is nonnegative. -/
public lemma clusterWeight_nonneg (P : Finset ℕ) (R Y r : ℕ) (h : ι → ℕ) (x : ℕ) :
    0 ≤ clusterWeight P R Y r h x := sq_nonneg _

private lemma subsetFactor_mul (h : ι → ℕ) (A B : ℕ → Finset ι) (s t : Finset ℕ) (x : ℕ) :
    subsetFactor h A s x * subsetFactor h B t x =
      ∏ p ∈ s ∪ t, pairFactor p (A p) (B p) (p ∈ s) (p ∈ t) (hitSlot h p x) := by
  classical
  simp only [pairFactor, prod_mul_distrib, subsetFactor]
  congr 1
  · rw [← prod_subset (subset_union_left : s ⊆ s ∪ t)]
    · exact prod_congr rfl fun p hp ↦ by simp [hp]
    · intro p _ hp; simp [hp]
  · rw [← prod_subset (subset_union_right : t ⊆ s ∪ t)]
    · exact prod_congr rfl fun p hp ↦ by simp [hp]
    · intro p _ hp; simp [hp]

private lemma mean_subset (P : Finset ℕ) (S : Finset ι) (A B : ℕ → Finset ι)
    {s t : Finset ℕ} (h : s ∪ t ⊆ P) :
    (∏ p ∈ s ∪ t, localMean p S (pairFactor p (A p) (B p) (p ∈ s) (p ∈ t))) =
      ∏ p ∈ P, localMean p S (pairFactor p (A p) (B p) (p ∈ s) (p ∈ t)) := by
  refine prod_subset h fun p _ hp ↦ ?_
  simp only [mem_union, not_or] at hp
  simp [localMean,pairFactor,hp.1,hp.2]

omit [Fintype ι] in
private lemma shiftFactor_abs {p : ℕ} (A : Finset ι) (hp : 0 < p) (ha : A.card ≤ p)
    (x : Option ι) : |shiftFactor p A x| ≤ 1 := by
  have h : A.card / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ha)
  have h' : 0 ≤ A.card / (p : ℝ) := by positivity
  cases x with
  | none => rw [shiftFactor, abs_of_nonneg h']; exact h
  | some i => rw [shiftFactor,abs_le]; split <;> constructor <;> linarith

private lemma pairFactor_bounds {p : ℕ} (A B : Finset ι) (hp : 0 < p)
    (hk : Fintype.card ι ≤ p) {a b : Prop} (hab : a ∨ b) :
    let f := pairFactor p A B a b
    |f none| ≤ ((2 * Fintype.card ι : ℕ) : ℝ) / p ∧
      ∑ i, |f (some i) - f none| ≤ ((2 * Fintype.card ι : ℕ) : ℝ) := by
  have h (C : Finset ι) := shiftFactor_abs C hp ((card_le_univ C).trans hk)
  have hn (C : Finset ι) : |shiftFactor p C none| ≤ ((2 * Fintype.card ι : ℕ) : ℝ) / p := by
    rw [shiftFactor, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ C).trans (by omega))) (by positivity)
  have hle (x : Option ι) : |pairFactor p A B a b x| ≤ 1 := by
    unfold pairFactor
    rw [abs_mul, ← one_mul (1:ℝ)]
    split_ifs <;> exact mul_le_mul (by first | exact h _ _ | simp) (by first | exact h _ _ | simp)
      (abs_nonneg _) zero_le_one
  constructor
  · unfold pairFactor
    rw [abs_mul]
    rcases hab with ha | hb
    · rw [ite_eq_left ha]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (by split <;> [exact h _ _; simp])).trans (hn A)
    rw [ite_eq_left hb]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by split <;> [exact h _ _; simp])).trans (hn B)
  calc
    _ ≤ ∑ _ : ι, (2 : ℝ) := sum_le_sum fun i _ ↦
      (abs_sub ..).trans (by linarith [hle (some i), hle none])
    _ = _ := by simp [mul_comm]

private lemma classSum_sum {β : Type*} (D : Finset β) (N : ℕ) (a : ZMod W) (f : β → ℕ → ℝ) :
    classSum N a (fun x ↦ ∑ i ∈ D, f i x) = ∑ i ∈ D, classSum N a (f i) := by
  unfold classSum
  rw [sum_comm (s := D)]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : a = (x : ZMod W) <;> simp [hx]

private lemma classSum_mul (N : ℕ) (a : ZMod W) (c : ℝ) (f : ℕ → ℝ) :
    classSum N a (fun x ↦ c * f x) = c * classSum N a f := by
  simp only [classSum, mul_sum, mul_ite_zero]

private lemma error_sum {β : Type*} (D : Finset β) (f g E : β → β → ℝ) (M : ℝ)
    (h : ∀ i ∈ D, ∀ j ∈ D, |f i j - M * g i j| ≤ E i j) :
    |(∑ i ∈ D, ∑ j ∈ D, f i j) - M * ∑ i ∈ D, ∑ j ∈ D, g i j| ≤
      ∑ i ∈ D, ∑ j ∈ D, E i j := by
  simp_rw [mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi ↦
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (h i hi)))

private lemma pair_transfer {S : Finset ι} (h : ι → ℕ) (N : ℕ) (ν : ℕ → ℝ)
    (M : (q : ℕ) → ZMod q → ℝ) (δ : ℕ → ℝ) (hW : 0 < W) (a : ZMod W)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ W.Coprime p ∧ Fintype.card ι ≤ p ∧
      Function.Injective (fun i ↦ (h i : ZMod p)))
    (hm : RespectsSlots P S h M)
    (he : ∀ q ∈ sieveModuli P W R, ∀ b : ZMod q, |classSum N b ν - M q b| ≤ δ q)
    (A B : ℕ → Finset ι) :
    |classSum N a (fun x ↦ ν x * (subsetSum P R h A x * subsetSum P R h B x)) -
      M W a * truncatedMoment P R S A B| ≤
      ∑ s ∈ shortSubsets P R, ∑ t ∈ shortSubsets P R,
        expansionBound (s ∪ t) W (2 * Fintype.card ι : ℕ) δ := by
  unfold subsetSum
  simp_rw [sum_mul_sum, mul_sum, classSum_sum]
  unfold truncatedMoment
  refine error_sum _ _ _ _ _ fun s hs t ht ↦ ?_
  have hu : s ∪ t ⊆ P := union_subset (mem_powerset.mp (mem_filter.mp hs).1)
    (mem_powerset.mp (mem_filter.mp ht).1)
  simp_rw [subsetFactor_mul, ← mean_subset P S A B hu]
  refine residue_expansion h N ν M δ _ (fun p ↦ pairFactor p (A p) (B p) (p ∈ s) (p ∈ t))
    hW a (by positivity) ?_ ?_ (fun p h ↦ hm p (hu h)) ?_
  · intro p h
    obtain ⟨hpr,hc,_,hi⟩ := hp p (hu h)
    exact ⟨hpr,hc,hi⟩
  · intro p h
    obtain ⟨hpr,_,hk,_⟩ := hp p (hu h)
    exact pairFactor_bounds _ _ hpr.pos hk (mem_union.mp h)
  intro d hd
  have hds := short_union_subsets (fun p h ↦ (hp p h).1) hs ht (mem_powerset.mpr hd)
  exact he _ (mem_image_of_mem _ hds)

private lemma weight_sum (P : Finset ℕ) (R Y r : ℕ) (h : ι → ℕ) (N : ℕ) (a : ZMod W)
    (ν : ℕ → ℝ) :
    classSum N a (fun x ↦ ν x * clusterWeight P R Y r h x) =
      ∑ u : ι → Fin r, ∑ v : ι → Fin r, profileWeight u * profileWeight v *
        classSum N a (fun x ↦ ν x * (subsetSum P R h (activeSlots Y u) x *
          subsetSum P R h (activeSlots Y v) x)) := by
  let g (u : ι → Fin r) := subsetSum P R h (activeSlots Y u)
  have he (x : ℕ) : ν x * clusterWeight P R Y r h x =
      ∑ u : ι → Fin r, ∑ v : ι → Fin r, profileWeight u * profileWeight v *
        (ν x * (g u x * g v x)) := by
    change ν x * (∑ u, profileWeight u * g u x) ^ 2 = _
    rw [sq, sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
  simp_rw [he, classSum_sum, classSum_mul]
  rfl

/-- Transfer from the model to the actual nonnegative weights. The sampling measure `ν`
has model counts `M` respecting the local means and discrepancies bounded by `δ` on the
sieve moduli. Assume `W > 0`. Each `p ∈ P` must be prime, coprime to `W` and at least as
large as the number of slots, and the shifts must be distinct modulo `p`. -/
public theorem clusterWeight_transfer {S : Finset ι} (h : ι → ℕ) (Y r N : ℕ) (ν : ℕ → ℝ)
    (M : (q : ℕ) → ZMod q → ℝ) (δ : ℕ → ℝ) (hW : 0 < W) (a : ZMod W)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ W.Coprime p ∧ Fintype.card ι ≤ p ∧
      Function.Injective (fun i ↦ (h i : ZMod p)))
    (hm : RespectsSlots P S h M)
    (he : ∀ q ∈ sieveModuli P W R, ∀ b : ZMod q, |classSum N b ν - M q b| ≤ δ q) :
    |classSum N a (fun x ↦ ν x * clusterWeight P R Y r h x) - M W a * profileMoment P R Y r S| ≤
      (∑ u : ι → Fin r, profileWeight u) ^ 2 *
      (Real.exp (6 * (Fintype.card ι : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) *
        ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * Fintype.card ι) * δ q) := by
  let K := 2 * Fintype.card ι
  have hd (q : ℕ) (hq : q ∈ sieveModuli P W R) : 0 ≤ δ q :=
    (abs_nonneg _).trans (he q hq 0)
  have hE := expansion_sum K hW (fun p h ↦ (hp p h).1) hd
  rw [show 4 * K = 8 * Fintype.card ι by unfold K; ring,
    show 3 * (K : ℝ) = 6 * Fintype.card ι by unfold K; push_cast; ring] at hE
  rw [weight_sum, profileMoment]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  rw [sq, sum_mul_sum]
  conv_rhs => simp only [sum_mul]
  refine error_sum _ _ _ _ _ fun u _ v _ ↦ ?_
  rw [mul_left_comm (M W a), ← mul_sub, abs_mul, abs_of_nonneg
    (mul_nonneg (profileWeight_nonneg u) (profileWeight_nonneg v))]
  exact mul_le_mul_of_nonneg_left (pair_transfer h N ν M δ hW a hp hm he _ _)
    (mul_nonneg (profileWeight_nonneg u) (profileWeight_nonneg v))

end MathlibExt.NumberTheory.PrimeClusters
