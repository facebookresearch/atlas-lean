/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AsymmetricESS
public import Domains.Biology.Dynamics.MichaelisMenten
import Mathlib.Algebra.BigOperators.Field

/-!
# Recruitment in central-place foraging

The deterministic recruitment map preserves the simplex of allocations among finitely many
sites. With some uniform exploration the next allocation has full support. Under full
communication the per-capita success at every occupied site of a fixed allocation equals
the total reward. The fixed-point condition places no restriction on per-capita returns
at empty sites.

The model is taken from the ATLAS page on the finite-population gap in social foraging.
Its reference for the deterministic model is H. Kim, Y. Mori and J. B. Plotkin,
*Finite Population Size Effects on Optimal Communication for Social Foragers*, SIAM Journal
on Applied Mathematics 84 (2024), 915–939, preprint §2 (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.Biology.Dynamics.SocialForaging

open AsymmetricESS (IsMixed)
open MichaelisMenten (mmRate)
open Finset

variable {ι : Type*}

/-- The response bounds used here: an empty site contributes nothing, and at each positive
allocation up to one, some but not all of the allocated fraction succeeds. -/
def IsResponse (f : ι → ℝ → ℝ) : Prop :=
  ∀ i, f i 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f i x ∈ Set.Ioo 0 x

/-- The Michaelis–Menten responses with both parameters equal to the positive resource
abundance of the site satisfy the response bounds. -/
theorem isResponse_mmRate {K : ι → ℝ} (hK : ∀ i, 0 < K i) :
    IsResponse (fun i => mmRate (K i) (K i)) := by
  intro i
  refine ⟨by simp [mmRate], fun x hx => ?_⟩
  have h := add_pos (hK i) hx.1
  refine ⟨div_pos (mul_pos (hK i) hx.1) h, (div_lt_iff₀ h).2 ?_⟩
  nlinarith [hx.1]

/-- At a site of abundance `K` with positive lower bound `k`, the Michaelis–Menten failure
probability for an allocation `x` between zero and one is at most `1 / (1 + k)`. At zero
allocation the success probability is extended by `K / (K + 0) = 1`. -/
theorem failure_le {K k x : ℝ} (hk : 0 < k) (hle : k ≤ K) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - K / (K + x) ≤ 1 / (1 + k) := by
  have h := add_pos_of_pos_of_nonneg (hk.trans_le hle) hx.1
  have heq : 1 - K / (K + x) = x / (K + x) := by
    field_simp
    ring
  rw [heq, div_le_div_iff₀ h (by positivity)]
  nlinarith [hx.2]

variable [Fintype ι]

/-- The fraction of all foragers that succeed in one round, summing the contributions
of the sites at allocation `u`. -/
def reward (f : ι → ℝ → ℝ) (u : ι → ℝ) : ℝ := ∑ i, f i (u i)

/-- Successful foragers return to their site. The rest choose in proportion to site successes
with probability `ρ`, and uniformly otherwise. This deterministic update is intended for
positive reward and `0 ≤ ρ ≤ 1`; division by zero in the formula gives zero. -/
def recruit (f : ι → ℝ → ℝ) (ρ : ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  f i (u i) + (1 - reward f u) *
    (ρ * f i (u i) / reward f u + (1 - ρ) / Fintype.card ι)

variable {f : ι → ℝ → ℝ} {u : ι → ℝ} {ρ : ℝ}

private theorem bounds (hf : IsResponse f) (hu : IsMixed u) :
    (∀ i, 0 ≤ f i (u i)) ∧ reward f u ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < (Fintype.card ι : ℝ) := by
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero (hu.2.trans_ne one_ne_zero)
  have hocc (i : ι) (hi : 0 < u i) := (hf i).2 (u i)
    ⟨hi, (single_le_sum (fun k _ => hu.1 k) (mem_univ i)).trans_eq hu.2⟩
  have hb (i : ι) : f i (u i) ∈ Set.Icc 0 (u i) := by
    rcases (hu.1 i).eq_or_lt with hi | hi
    · simp [← hi, (hf i).1]
    · exact ⟨(hocc i hi).1.le, (hocc i hi).2.le⟩
  have hj' := hocc j (lt_of_le_of_ne (hu.1 j) (Ne.symm hne))
  refine ⟨fun i => (hb i).1, ⟨?_, ?_⟩, ?_⟩
  · exact hj'.1.trans_le (single_le_sum (fun i _ => (hb i).1) hj)
  · exact (sum_lt_sum (fun i _ => (hb i).2) ⟨j, hj, hj'.2⟩).trans_eq hu.2
  · exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩

/-- For site responses satisfying the response bounds and communication probability in
`[0,1]`, recruitment takes a nonnegative allocation of total mass one to another such allocation. -/
theorem isMixed_recruit (hf : IsResponse f) (hu : IsMixed u) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsMixed (recruit f ρ u) := by
  obtain ⟨h, ⟨hr, hr'⟩, hm⟩ := bounds hf hu
  constructor
  · intro i
    exact add_nonneg (h i) (mul_nonneg (sub_nonneg.2 hr'.le)
      (add_nonneg (div_nonneg (mul_nonneg hρ.1 (h i)) hr.le)
        (div_nonneg (sub_nonneg.2 hρ.2) hm.le)))
  · unfold recruit
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
    change reward f u + (1 - reward f u) *
      (ρ * reward f u / reward f u + Fintype.card ι * ((1 - ρ) / Fintype.card ι)) = 1
    rw [mul_div_cancel_right₀ _ hr.ne', mul_div_cancel₀ _ hm.ne']
    ring

/-- With the response bounds, any simplex allocation and `0 ≤ ρ < 1`, every site has
positive mass after a single round. -/
theorem recruit_pos (hf : IsResponse f) (hu : IsMixed u) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (i : ι) : 0 < recruit f ρ u i := by
  obtain ⟨h, ⟨hr, hr'⟩, hm⟩ := bounds hf hu
  exact add_pos_of_nonneg_of_pos (h i) (mul_pos (sub_pos.2 hr')
    (add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hρ.1 (h i)) hr.le)
      (div_pos (sub_pos.2 hρ.2) hm)))

/-- Under the response bounds, a simplex allocation is fixed by full communication exactly
when the success fraction per visitor at each occupied site equals the total reward. -/
theorem recruit_one_eq_self_iff (hf : IsResponse f) (hu : IsMixed u) :
    recruit f 1 u = u ↔ ∀ i, 0 < u i → f i (u i) / u i = reward f u := by
  have hr := (bounds hf hu).2.1.1
  have step (i : ι) : recruit f 1 u i = f i (u i) / reward f u := by
    simp only [recruit, sub_self, zero_div, add_zero, one_mul]
    field_simp
    ring
  constructor
  · intro h i hi
    have he := (step i).symm.trans (congrFun h i)
    rw [div_eq_iff hi.ne', (div_eq_iff hr.ne').mp he, mul_comm]
  · intro h
    funext i
    rw [step]
    rcases (hu.1 i).eq_or_lt with hi | hi
    · simp [← hi, (hf i).1]
    · rw [div_eq_iff hr.ne', (div_eq_iff hi.ne').mp (h i hi), mul_comm]

/-- For Michaelis–Menten sites of positive abundance, at any simplex fixed point under
full communication the squared per-visitor success probability on each occupied site equals
the square of the population reward. -/
theorem sq_return_eq_of_mmRate_fixed {K : ι → ℝ} (hK : ∀ i, 0 < K i) (hu : IsMixed u)
    (hfix : recruit (fun i => mmRate (K i) (K i)) 1 u = u) {i : ι} (hi : 0 < u i) :
    (K i / (K i + u i)) ^ 2 = (reward (fun i => mmRate (K i) (K i)) u) ^ 2 := by
  have he := (recruit_one_eq_self_iff (isResponse_mmRate hK) hu).mp hfix i hi
  rw [← he, mmRate, div_right_comm, mul_div_cancel_right₀ _ hi.ne']

end MathlibExt.Biology.Dynamics.SocialForaging
