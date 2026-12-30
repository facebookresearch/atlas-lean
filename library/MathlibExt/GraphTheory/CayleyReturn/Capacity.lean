/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Energy
public import MathlibExt.GraphTheory.CayleyReturn.HitLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Energy and the probability of escape

On a regular Cayley graph of degree `k > 0`, the energy of `hit Γ n` on any finite set is at
most twice the degree times the probability of no return in the first `n + 1` steps. The escape
estimate uses a test function supported on a finite set containing the identity and a common
upper bound for its energy on all finite sets.
-/

public section

open Finset Filter Topology MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k)

private lemma neighbors (C : Finset G) (x : G) (hx : x ∈ C) (s : G) (hs : s ∈ Γ.gen) :
    x * s ∈ C * alphabet Γ := mul_mem_mul hx (mem_insert_of_mem hs)

/-- **Energy of a finite hitting probability.** For a regular Cayley graph of degree `k > 0`,
the energy of `hit Γ n` on any finite vertex set is at most
`2 * k * (1 - avg Γ.gen (hit Γ n) 1)`. -/
theorem hit_energy (hk : 0 < k) (n : ℕ) (B : Finset G) :
    energy Γ.gen B (hit Γ n) ≤ 2 * k * (1 - avg Γ.gen (hit Γ n) 1) := by
  let C := alphabet Γ ^ n
  let F := B ∪ C * alphabet Γ
  have hc : C ⊆ F := fun x hx ↦ mem_union_right _
    (mem_mul.mpr ⟨x,hx,1,(alphabet_steps Γ).one,mul_one _⟩)
  have he := edge_identity Γ.symm_mem (by rwa [Γ.regular]) (hit_support Γ n) hc
    (fun x hx s hs ↦ mem_union_right _ (neighbors Γ C x hx s hs)) (hit Γ n)
  simp only [← sq, Γ.regular] at he
  refine (energy_mono Γ.gen (show B ⊆ F from subset_union_left) _).trans (he.le.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ x ∈ C, if x = 1 then 1 - avg Γ.gen (hit Γ n) 1 else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x = 1
      · simp [hx, hit_one]
      · rw [ite_eq_right hx]
        have hl := hit_step Γ n x
        rw [hit_succ, ite_eq_right hx] at hl
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (hit_nonneg Γ n _)
    _ = _ := by simp [C, ((alphabet_steps Γ).pow n).one]

/-- Let `Γ` be a regular Cayley graph of degree `k > 0`. Suppose `h` vanishes outside a finite
set `C` containing the identity and `energy Γ.gen B h ≤ M` for every finite set `B`. Then
`(2 * k * (1 - returnProb Γ) * h 1)^2 ≤ 2 * k * M`. -/
theorem capacity_bound (hk : 0 < k) {C : Finset G} {h : G → ℝ} (hc : 1 ∈ C)
    (hf : ∀ x ∉ C, h x = 0) {M : ℝ} (hM : ∀ B, energy Γ.gen B h ≤ M) :
    (2 * k * ((1 - returnProb Γ) * h 1)) ^ 2 ≤ 2 * k * M := by
  let B := C * alphabet Γ
  have hb : C ⊆ B := fun x hx ↦ mem_mul.mpr ⟨x,hx,1,(alphabet_steps Γ).one,mul_one _⟩
  have ht : Tendsto (fun n ↦ ∑ x ∈ C, (hit Γ n x - avg Γ.gen (hit Γ n) x) * h x)
      atTop (𝓝 ((1 - returnProb Γ) * h 1)) := by
    have ht' := tendsto_finsetSum C (fun x _ ↦ (hit_defect_tendsto Γ x).mul_const (h x))
    simpa only [ite_mul, zero_mul, sum_ite_eq', ite_eq_left hc] using ht'
  apply le_of_tendsto ((ht.const_mul (2 * k : ℝ)).pow 2)
  filter_upwards with n
  have hv := pairing_sq_le Γ.symm_mem (by rwa [Γ.regular]) hf hb (neighbors Γ C) (hit Γ n)
  rw [Γ.regular] at hv
  refine hv.trans ?_
  have havg : 0 ≤ avg Γ.gen (hit Γ n) 1 :=
    div_nonneg (sum_nonneg fun _ _ ↦ hit_nonneg Γ _ _) (by positivity)
  have hu : energy Γ.gen B (hit Γ n) ≤ 2 * k :=
    (hit_energy Γ hk n B).trans (mul_le_of_le_one_right (by positivity) (by linarith))
  exact mul_le_mul hu (hM B) (energy_nonneg ..) (by positivity)

end MathlibExt.GraphTheory.CayleyReturn
