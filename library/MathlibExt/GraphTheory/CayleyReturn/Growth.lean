/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Capacity
public import MathlibExt.GraphTheory.CayleyReturn.Scale
import MathlibExt.GraphTheory.CayleyReturn.Tents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume lower bounds for transient Cayley walks

For transient regular Cayley graphs of positive degree, nested cutoffs rule out quadratic upper
growth. There are natural numbers `T ≥ 1` and `u ≥ 2` common to all these graphs such that the
word ball of radius `(T * u^i)^12` contains at least `(T * u^i)^30` elements for every natural
`i`.
-/

public section

open Finset MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {k : ℕ}

/-- A transient regular Cayley walk of positive degree cannot have quadratic
upper growth. This includes bounded growth as a special case. -/
theorem not_quadratic (Γ : RegularCayleyGraph G k) (hk : 0 < k) (hr : returnProb Γ < 1) :
    ¬Quadratic (alphabet Γ) := by
  rintro ⟨K,hK⟩
  let e := (2 * (k:ℝ) * (1 - returnProb Γ))^2
  let C := 2 * (k:ℝ) * (9 * K * Γ.gen.card)
  have he : 0 < e := by unfold e; have := sub_pos.mpr hr; positivity
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (C / e)
  have hp : 0 < (m:ℝ) := (div_nonneg hc he.le).trans_lt hm
  obtain ⟨f,hf,ho,hb⟩ := nested_tents (alphabet_steps Γ) (T := Γ.gen)
    (fun _ h ↦ mem_insert_of_mem h) hK m
  have h := capacity_bound Γ hk ((alphabet_steps Γ).pow _).one ho hb
  rw [hf] at h
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hm) hp
  unfold e C at hl
  linarith only [h,hl]

/-- There exist natural numbers `T ≥ 1` and `u ≥ 2` such that, for every regular Cayley graph
`Γ` of degree `k > 0` with `returnProb Γ < 1` and every natural `i`, the word ball
`alphabet Γ ^ ((T * u^i)^12)` has cardinality at least `(T * u^i)^30`. -/
theorem transient_growth : ∃ T u : ℕ, 1 ≤ T ∧ 2 ≤ u ∧ ∀ {G : Type*} [Group G] [DecidableEq G]
    {k : ℕ} (Γ : RegularCayleyGraph G k), 0 < k → returnProb Γ < 1 →
      ∀ i : ℕ, (T * u ^ i) ^ 30 ≤ #(alphabet Γ ^ ((T * u ^ i) ^ 12)) := by
  obtain ⟨p,n₀,hp,h⟩ := one_scale
  refine ⟨2 ^ (n₀*p), 2 ^ p, one_le_pow₀ (by decide), Nat.le_self_pow hp.ne' _, ?_⟩
  intro G _ _ k Γ hk hr i
  have hv := h (n₀+i) (by omega) (alphabet Γ) (alphabet_steps Γ) (alphabet_span Γ)
  have hh := lt_of_not_ge (fun he ↦ not_quadratic Γ hk hr (hv he))
  rw [add_mul, pow_add, mul_comm i p, pow_mul 2 p i] at hh
  exact hh.le

end MathlibExt.GraphTheory.CayleyReturn
