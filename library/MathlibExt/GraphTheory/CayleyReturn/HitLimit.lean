/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Hitting
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limits of finite hitting probabilities

On every regular Cayley graph, the first-return probabilities have a convergent sum. At each
vertex other than the identity the difference between the probability of hitting by time `n` and
its average over the neighbors tends to zero as `n` tends to infinity.
-/

@[expose] public section

open Finset Filter Topology MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k)

/-- The generating set of a regular Cayley graph with the identity adjoined for forming word
balls. -/
def alphabet := insert 1 Γ.gen

/-- **Symmetry of the alphabet.** Adjoining the identity to the generators of a regular Cayley
graph gives a set containing the identity and closed under inverses. -/
theorem alphabet_steps : Steps (alphabet Γ) := by
  refine ⟨mem_insert_self .., ?_⟩
  intro s hs
  rcases mem_insert.mp hs with rfl | h
  · simp [alphabet]
  · exact mem_insert_of_mem (Γ.symm_mem _ h)

/-- **Generation by the alphabet.** The generators of a regular Cayley graph together with the
identity generate the whole group. -/
theorem alphabet_span : spanSteps (alphabet Γ) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨l,hl,rfl⟩ := Γ.connected x
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact Subgroup.mul_mem _ (in_span (mem_insert_of_mem (hl a (by simp))))
      (ih (fun s hs ↦ hl s (by simp [hs])) (Subgroup.mem_top _))

/-- **First-step recurrence.** On a regular Cayley graph, the probability of hitting the
identity by time `n + 1` is one at the identity. Elsewhere it equals the average over neighbors
of the probability of hitting by time `n`. -/
theorem hit_succ (n : ℕ) (x : G) : hit Γ (n + 1) x =
    if x = 1 then 1 else avg Γ.gen (hit Γ n) x := rfl

/-- **A hit at time zero.** Starting at the identity of a regular Cayley graph, the probability
of hitting it by time `n` is one, even for `n = 0`. -/
theorem hit_one (n : ℕ) : hit Γ n 1 = 1 := by cases n <;> simp [hit, point]

/-- **Lower bound on hitting probabilities.** From any vertex of a regular Cayley graph, the
probability of hitting the identity by time `n` is nonnegative. -/
theorem hit_nonneg (n : ℕ) (x : G) : 0 ≤ hit Γ n x := by
  induction n generalizing x with
  | zero => exact (mass_point (alphabet_steps Γ).one).nonneg x
  | succ n ih =>
    rw [hit_succ]
    split
    · exact zero_le_one
    · exact div_nonneg (sum_nonneg fun _ _ ↦ ih _) (by positivity)

private theorem avg_le_one (f : G → ℝ) (hf : ∀ x, f x ≤ 1) (x : G) : avg Γ.gen f x ≤ 1 := by
  by_cases he : Γ.gen.card = 0
  · simp [avg, he]
  rw [avg, div_le_iff₀ (by positivity), one_mul]
  simpa using sum_le_card_nsmul Γ.gen (fun a ↦ f (x * a)) 1 (fun _ _ ↦ hf _)

/-- **Upper bound on hitting probabilities.** From any vertex of a regular Cayley graph, the
probability of hitting the identity by time `n` is at most one. -/
theorem hit_le (n : ℕ) (x : G) : hit Γ n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp [hit, point]; split <;> norm_num
  | succ n ih =>
    rw [hit_succ]
    split
    · exact le_rfl
    · exact avg_le_one Γ _ ih _

/-- **Monotonicity in time.** From any vertex of a regular Cayley graph, the probability of
hitting the identity by time `n` is at most the probability of hitting it by time `n + 1`. -/
theorem hit_step (n : ℕ) (x : G) : hit Γ n x ≤ hit Γ (n + 1) x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x = 1
    · simp [hx, hit_one]
    · simpa [show hit Γ 0 x = 0 by simp [hit,point,hx]] using hit_nonneg Γ 1 x
  | succ n ih =>
    by_cases hx : x = 1
    · simp [hx,hit_one]
    conv_rhs => rw [hit_succ, ite_eq_right hx]
    conv_lhs => rw [hit_succ, ite_eq_right hx]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ ih _) (by positivity)

/-- **Support of the hitting probability.** On a regular Cayley graph, the probability of
hitting the identity by time `n` vanishes outside the word ball of radius `n` about the
identity. -/
theorem hit_support (n : ℕ) : ∀ x ∉ alphabet Γ ^ n, hit Γ n x = 0 := by
  induction n with
  | zero => simp [hit,point]
  | succ n ih =>
    intro x hx
    have h : x ≠ 1 := by rintro rfl; exact hx ((alphabet_steps Γ).pow _).one
    rw [hit_succ, ite_eq_right h, avg, sum_eq_zero, zero_div]
    intro a ha
    apply ih
    intro hm
    apply hx
    rw [pow_succ]
    exact mem_mul.mpr ⟨_,hm,a⁻¹,mem_insert_of_mem (Γ.symm_mem _ ha),by simp⟩

/-- The first-return probabilities have a convergent sum for every regular Cayley graph. -/
theorem summable_firstReturn : Summable (firstReturnProb Γ) := by
  have hn (n : ℕ) : 0 ≤ firstReturnProb Γ n := by
    unfold firstReturnProb
    split <;> positivity
  refine summable_of_sum_range_le (c := 1) hn ?_
  rintro (_ | _ | n)
  · simp
  · simp [firstReturnProb]
  · rw [partial_return]
    exact avg_le_one Γ _ (hit_le Γ n) _

/-- **Return probability as a limit.** On a regular Cayley graph, the average over the
generators of the probability of hitting the identity by time `n` converges to the return
probability as `n` tends to infinity. The empty average is zero. -/
theorem avg_hit_tendsto :
    Tendsto (fun n ↦ avg Γ.gen (hit Γ n) 1) atTop (𝓝 (returnProb Γ)) := by
  have h := (summable_firstReturn Γ).hasSum.tendsto_sum_nat
  simpa only [Function.comp_def, partial_return, returnProb] using
    h.comp (tendsto_add_atTop_nat 2)

/-- **Limit of the averaging defect.** On a regular Cayley graph, subtract the average of
`hit Γ n` over the neighbors of `x` from `hit Γ n x`, taking the empty average to be zero. As
`n` tends to infinity, this difference tends to `1 - returnProb Γ` if `x = 1` and to zero
otherwise. -/
theorem hit_defect_tendsto (x : G) :
    Tendsto (fun n ↦ hit Γ n x - avg Γ.gen (hit Γ n) x) atTop
      (𝓝 (if x = 1 then 1 - returnProb Γ else 0)) := by
  by_cases hx : x = 1
  · simpa [hx, hit_one] using (tendsto_const_nhds (x := (1:ℝ))).sub (avg_hit_tendsto Γ)
  have hm : Monotone (fun n ↦ hit Γ n x) := monotone_nat_of_le_succ (fun n ↦ hit_step Γ n x)
  have ht := tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨n,rfl⟩; exact hit_le Γ n x⟩
  have he (n : ℕ) : avg Γ.gen (hit Γ n) x = hit Γ (n+1) x := by rw [hit_succ, ite_eq_right hx]
  simpa only [Function.comp_def, sub_self, hx, ite_false, he] using
    ht.sub (ht.comp (tendsto_add_atTop_nat 1))

end MathlibExt.GraphTheory.CayleyReturn
