/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Rescaling
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.BigOperators.Expect
import MathlibExt.Analysis.MonotonePowerSumInequalities

/-!
# Residue classes and square budgets

We work with the square of the budget: add the squared critical norms of the terminal
classes. Regrouping at a coarser depth is exact. Two labelings with the same equivalence
relation on the indices give the same sum, even when their ambient moduli differ.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace VinogradovMeanValue

variable {ι Ω : Type*} {p a b k n h : ℕ} {c : ℤ} {t : ι → ℤ} {f : ι → Ω → ℂ} {A : Finset ι}

/-- The critical moment exponent in degree `k`. -/
public abbrev P (k : ℕ) := k * (k + 1)

/-- Half the critical moment exponent. -/
public abbrev q (k : ℕ) := P k / 2

/-- The critical exponent is even, by `Nat.even_mul_succ_self` and `Nat.mul_div_cancel'`. -/
public lemma two_q (k : ℕ) : 2 * q k = P k := by
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

/-- In positive degree half the critical exponent is positive. -/
public lemma q_pos (hk : 1 ≤ k) : 0 < q k := by
  have : 0 < P k := Nat.mul_pos hk (Nat.succ_pos k)
  have := two_q k
  omega

/-- The indices of `A` with label `r` modulo `p ^ n`. -/
@[expose] public def cap (p n : ℕ) (t : ι → ℤ) (A : Finset ι) (r : ZMod (p ^ n)) :=
  A.filter fun i ↦ (t i : ZMod (p ^ n)) = r

/-- Each residue class is contained in the original index set by `Finset.filter_subset`. -/
public lemma cap_subset (r : ZMod (p ^ n)) : cap p n t A r ⊆ A := filter_subset _ _

/-- Two labels have equal images modulo `p ^ n` if and only if the corresponding power
divides their difference, by `ZMod.intCast_eq_intCast_iff_dvd_sub`. -/
public lemma same_cap (x y : ℤ) :
    (x : ZMod (p ^ n)) = y ↔ (p : ℤ) ^ n ∣ x - y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natCast_pow, dvd_sub_comm]

variable [Fact p.Prime]

/-- At prime `p`, a class is supported on the progression centered at its least nonnegative
residue. -/
public lemma cap_center (r : ZMod (p ^ n)) : OnCap p n t (cap p n t A r) r.val := by
  intro i hi
  rw [← same_cap, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (mem_filter.mp hi).2

/-- At prime `p`, a depth-`n` class inside a fixed first digit has a center with that digit,
even if the class is empty. -/
public lemma OnCap.child (hA : OnCap p 1 t A c) (r : ZMod (p ^ n)) :
    ∃ d : ℤ, OnCap p n t (cap p n t A r) d ∧ (d : ZMod p) = c := by
  rcases (cap p n t A r).eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact ⟨c, by simp [he, OnCap], rfl⟩
  refine ⟨t i, ?_, ?_⟩
  · intro j hj
    exact (same_cap _ _).mp ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
    simpa only [pow_one] using hA i (cap_subset _ hi)

/-- At prime `p` the sum over all classes equals the original sum by `Finset.sum_fiberwise`. -/
public lemma sum_total (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ι → ℤ) (f : ι → Ω → ℂ)
    (A : Finset ι) (w : Ω) : ∑ r, total f (cap p n t A r) w = total f A w := by
  exact sum_fiberwise A (fun i ↦ (t i : ZMod (p ^ n))) (fun i ↦ f i w)

/-- If `A` lies in one class at depth `n` for prime `p`, summing a real statistic vanishing
on the empty set over the depth-`n` classes returns its value on `A`. -/
public lemma OnCap.sum (hA : OnCap p n t A c) (F : Finset ι → ℝ) (hF : F ∅ = 0) :
    ∑ r, F (cap p n t A r) = F A := by
  have he (i : ι) (hi : i ∈ A) : (t i : ZMod (p ^ n)) = c := (same_cap _ _).mpr (hA i hi)
  rw [sum_eq_single (c : ZMod (p ^ n))]
  · rw [cap, filter_true_of_mem he]
  · intro r _ hr
    rw [cap, filter_false_of_mem (fun i hi ↦ (he i hi).trans_ne hr.symm), hF]
  · simp

private lemma regroup {v : ι → ℤ} (F : Finset ι → ℝ) (hF : F ∅ = 0)
    (refines : ∀ i ∈ A, ∀ j ∈ A, (p : ℤ) ^ n ∣ t i - t j → (p : ℤ) ^ h ∣ v i - v j) :
    ∑ r, ∑ s, F (cap p n t (cap p h v A r) s) = ∑ s, F (cap p n t A s) := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  have ex : ∃ c, OnCap p h v (cap p n t A s) c := by
    rcases (cap p n t A s).eq_empty_or_nonempty with he | ⟨j, hj⟩
    · exact ⟨0, by simp [he, OnCap]⟩
    refine ⟨v j, fun i hi ↦ refines i (cap_subset _ hi) j (cap_subset _ hj) ?_⟩
    exact (same_cap _ _).mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  obtain ⟨c, hc⟩ := ex
  refine Eq.trans ?_ (hc.sum F hF)
  refine sum_congr rfl fun r _ ↦ congrArg F ?_
  ext i
  simp only [cap, mem_filter]
  exact and_right_comm

/-- For prime `p`, on a class at depth `a`, the zoomed classes at depth `h - a` give the same
sum of a real statistic vanishing on the empty set as the depth-`h` classes if `a ≤ h`. -/
public lemma OnCap.sum_zoom (hA : OnCap p a t A c) (hah : a ≤ h)
    (F : Finset ι → ℝ) (hF : F ∅ = 0) :
    ∑ s, F (cap p (h - a) (zoom p a t c) A s) = ∑ r, F (cap p h t A r) := by
  have he {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :=
    hA.zoom_iff (Fact.out : p.Prime).ne_zero hah hi hj
  refine (regroup (A := A) (p := p) (n := h - a) (t := zoom p a t c) (h := h) (v := t)
    F hF (fun _ hi _ hj ↦ (he hi hj).mp)).symm.trans ?_
  refine Eq.trans ?_ (regroup (A := A) (p := p) (n := h) (t := t) (h := h - a)
    (v := zoom p a t c) F hF (fun _ hi _ hj ↦ (he hi hj).mpr))
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ congrArg F ?_
  ext i
  simp only [cap, mem_filter]
  exact and_right_comm

variable [Fintype Ω]

/-- The average of the `P k`-th powers of the norms of the sums over `A` on the finite
sample space, with empty average zero. -/
@[expose] public def moment (k : ℕ) (f : ι → Ω → ℂ) (A : Finset ι) : ℝ :=
  𝔼 w, ‖total f A w‖ ^ P k

/-- The critical moment raised to `2 / P k`. This is the squared critical norm for
`k ≥ 1` on a nonempty sample space. For `k = 0` the exponent is zero and the value is one,
even for the empty sum. -/
@[expose] public def square (k : ℕ) (f : ι → Ω → ℂ) (A : Finset ι) : ℝ :=
  moment k f A ^ (2 / (P k : ℝ))

/-- The sum of `square k` over all classes modulo `p ^ n` for prime `p`, including
empty classes. For `k = 0` each class contributes one. -/
@[expose] public def budget (p : ℕ) [Fact p.Prime] (k n : ℕ) (t : ι → ℤ) (f : ι → Ω → ℂ)
    (A : Finset ι) : ℝ := ∑ r, square k f (cap p n t A r)

/-- Critical moments are nonnegative by `Finset.expect_nonneg`. -/
public lemma moment_nonneg : 0 ≤ moment k f A := expect_nonneg fun _ _ ↦ by positivity

/-- The quantity `square k` is nonnegative by `Real.rpow_nonneg`. -/
public lemma square_nonneg : 0 ≤ square k f A := Real.rpow_nonneg moment_nonneg _

/-- For prime `p` the budget is nonnegative by `Finset.sum_nonneg`. -/
public lemma budget_nonneg : 0 ≤ budget p k n t f A := sum_nonneg fun _ _ ↦ square_nonneg

/-- The squared norm vanishes for the empty sum in positive degree. -/
public lemma square_empty (hk : 1 ≤ k) (f : ι → Ω → ℂ) : square k f ∅ = 0 := by
  have hp : 0 < P k := Nat.mul_pos hk (Nat.succ_pos k)
  have he : 2 / (P k : ℝ) ≠ 0 := by positivity
  have hm : moment k f ∅ = 0 := by simp [moment, total, zero_pow hp.ne']
  rw [square, hm, Real.zero_rpow he]

/-- Raising the squared norm to `q k` recovers the moment in positive degree. -/
public lemma square_pow (hk : 1 ≤ k) : square k f A ^ q k = moment k f A := by
  have he : 2 / (P k : ℝ) = (q k : ℝ)⁻¹ := by
    rw [← two_q, Nat.cast_mul, Nat.cast_ofNat, ← one_div]
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (q k) (by norm_num : (2 : ℝ) ≠ 0)
  rw [square, he, Real.rpow_inv_natCast_pow moment_nonneg (q_pos hk).ne']

/-- At prime `p` and positive degree, grouping the terminal classes at depth `n` by
any depth `h ≤ n` preserves their total square budget. -/
public lemma sum_budget (hk : 1 ≤ k) (hh : h ≤ n) :
    ∑ r, budget p k n t f (cap p h t A r) = budget p k n t f A := by
  exact regroup (square k f) (square_empty hk f)
    (fun _ _ _ _ hd ↦ (pow_dvd_pow _ hh).trans hd)

/-- At prime `p` and positive degree, for a positive natural power the sum of the powered
budgets of classes at depth `h ≤ n` is at most the same power of the full budget. -/
public lemma sum_budget_pow (hk : 1 ≤ k) (hh : h ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    ∑ x, budget p k n t f (cap p h t A x) ^ r ≤ budget p k n t f A ^ r := by
  have hpow := MetaMathlibExt.Real.sum_rpow_le_rpow_sum univ
    (fun x ↦ budget p k n t f (cap p h t A x)) (fun _ _ ↦ budget_nonneg)
    (p := (r : ℝ)) (by exact_mod_cast hr)
  simpa only [Real.rpow_natCast, sum_budget hk hh] using hpow

end VinogradovMeanValue
