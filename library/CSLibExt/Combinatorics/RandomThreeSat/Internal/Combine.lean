/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear combinations of the tube observables
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis

noncomputable section

open Finset Census Occupancy Rates

variable {n K : ℕ} {x y : Census n} {s : Slab} {u : ℝ} {i : Axis}

/-- Charge formed by adding the observables with specified coefficients. -/
def combine (K : ℕ) (p : Axis → ℝ) (c : ℝ) : Toll where
  base := c
  two := ∑ i ∈ axes K, p i * i.obs.two
  three := ∑ i ∈ axes K, p i * i.obs.three
  good := 0
  bad := 0
  dust := 0
  test := fun a b => ∑ i ∈ axes K, p i * i.obs.test a b

private theorem raw_obs (i : Axis) (x : Census n) : i.obs.eval x =
    i.obs.two*x.a + i.obs.three*x.b + x.score i.obs.test := by
  cases i <;> simp [Toll.eval,obs]

private theorem score_sum {ι : Type} (I : Finset ι) (p : ι → ℝ) (f : ι → TestFn) (x : Census n) :
    x.score (fun i j => ∑ a ∈ I, p a * f a i j) = ∑ a ∈ I, p a * x.score (f a) := by
  simp only [score,mul_sum]
  rw [sum_comm]

-- Evaluation commutes with linear combinations of the observables.
theorem eval_combine (K : ℕ) (p : Axis → ℝ) (c : ℝ) (x : Census n) :
    (combine K p c).eval x = c + ∑ i ∈ axes K, p i * i.obs.eval x := by
  have he := score_sum (axes K) p (fun i => i.obs.test) x
  simp_rw [raw_obs]
  simp only [Toll.eval,combine,zero_mul,add_zero,he,sum_mul,
    mul_add,sum_add_distrib,mul_assoc,add_assoc]

private theorem degree_sum (q : Quotas) (x : Census n) (K : ℕ) (p : Axis → ℝ) (c : ℝ) :
    q.degrees x (combine K p c).test = ∑ a ∈ axes K, p a * q.degrees x a.obs.test := by
  have hr : removal (combine K p c).test =
      fun i j => ∑ a ∈ axes K, p a * removal a.obs.test i j := by
    funext i j
    simp only [removal,combine,mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have ht : transfer (combine K p c).test =
      fun i j => ∑ a ∈ axes K, p a * transfer a.obs.test i j := by
    funext i j
    simp only [transfer,combine,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [Quotas.degrees,hr,ht,score_sum _ p (fun a => transfer a.obs.test),
    score_sum _ p (fun a => removal a.obs.test),mul_sum,mul_sum,
      ← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold Quotas.degrees; ring

private theorem sched_sum (w : TestFn) (K : ℕ) (p : Axis → ℝ) (c : ℝ) :
    schedule w (combine K p c).test = ∑ a ∈ axes K, p a * schedule w a.obs.test := by
  simp only [schedule,combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

-- Linear combinations transport the deterministic first-order changes exactly.
theorem fluid_combine (q : Quotas) (x : Census n) (w : TestFn) (K : ℕ) (p : Axis → ℝ) (c : ℝ) :
    fluid q x w (combine K p c) = ∑ i ∈ axes K, p i * fluid q x w i.obs := by
  rw [fluid,degree_sum,sched_sum]
  simp only [fluid,combine,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem norm_sum (K : ℕ) (p f : Axis → ℝ) {D : ℝ}
    (hp : ∀ i ∈ axes K, |p i| ≤ D) (hf : ∀ i, |f i| ≤ 1) :
    |∑ i ∈ axes K, p i * f i| ≤ (axes K).card * D := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := axes K) (f := fun i => |p i * f i|)
    (g := fun _ => D) (fun i hi => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf i)).trans (hp i hi)))

-- A coordinate bound `D` gives the input bound `B` when `card (axes K) * D ≤ B`.
theorem bound_combine (K : ℕ) (p : Axis → ℝ) (c : ℝ) {D B : ℝ}
    (hp : ∀ i ∈ axes K, |p i| ≤ D) (hb : (axes K).card * D ≤ B) :
    InputBound (combine K p c) B :=
  ⟨(norm_sum K p (fun i => i.obs.two) hp (fun i => (obs_bound i).two)).trans hb,
    (norm_sum K p (fun i => i.obs.three) hp (fun i => (obs_bound i).three)).trans hb,
    fun a b => (norm_sum K p (fun i => i.obs.test a b) hp
      (fun i => (obs_bound i).test _ _)).trans hb⟩

-- Combinations on the specified axes ignore pure variables.
theorem mixed_combine (K : ℕ) (p : Axis → ℝ) (c : ℝ) : Mixed (combine K p c).test := by
  constructor
  · exact fun j => sum_eq_zero fun i hi => by rw [(mixed hi).1,mul_zero]
  · exact fun j => sum_eq_zero fun i hi => by rw [(mixed hi).2,mul_zero]

-- It suffices to check support on axes with nonzero coefficients.
theorem supp_combine (K : ℕ) (p : Axis → ℝ) (c : ℝ)
    (hp : ∀ i ∈ axes K, p i ≠ 0 → Supported x i.obs.test) : Supported x (combine K p c).test := by
  intro a b h
  refine sum_eq_zero fun i hi => ?_
  by_cases he : p i = 0
  · rw [he,zero_mul]
  · rw [hp i hi he a b h,mul_zero]

-- Clause coordinates have no degree contribution.
private theorem blank (q : Quotas) (x : Census n) (w : TestFn) (f : TestFn)
    (hf : ∀ i j, f i j = 0) : q.degrees x f = 0 ∧ schedule w f = 0 := by
  simp [Quotas.degrees,score,transfer,removal,hf,schedule]

-- A clause coordinate has the corresponding signed fluid velocity.
theorem fluid_clause (q : Quotas) (x : Census n) (w : TestFn) :
    fluid q x w moreTwo.obs = q.two x ∧ fluid q x w lessTwo.obs = -q.two x ∧
    fluid q x w moreThree.obs = q.three x ∧ fluid q x w lessThree.obs = -q.three x := by
  obtain ⟨hd,hf⟩ := blank q x w (fun _ _ => 0) (fun _ _ => rfl)
  simp [fluid,obs,hd,hf]

-- For a cell in the square and the slab schedule, subtract its free rate from the degree
-- velocity.
theorem fluid_pair (q : Quotas) (x : Census n) {ij : ℕ × ℕ} (hi : ij ∈ square K)
    (s : Slab) (u : ℝ) :
    fluid q x (s.free u) (pair ij).obs = q.degrees x (cell ij.1 ij.2) - s.free u ij.1 ij.2 := by
  simp only [square,mem_product,mem_Ico] at hi
  simp [fluid,obs,cell_schedule s u hi.1.1 hi.2.1]

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Axis
