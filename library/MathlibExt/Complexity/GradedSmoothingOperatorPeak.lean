/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Analysis
open Finset

/-- **Generator smoothing has an attained sharp bound at an explicit integer degree.**
For $0<z<1$ and integer order $m\ge1$, damp degree $k$ by $(z^m)^k$ and then multiply
by $k^m$. The largest coefficient multiplier occurs at $K=\lceil z/(1-z)\rceil$. Its square
is the least uniform factor bounding the output squared energy by the input squared energy
on finite spectral sums. Degree $K+1$ ties with $K$ precisely when $z/(1-z)=K$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.18(c), p. 373, which asks whether Gaussian noise maps
square-integrable functions into the generator domain. The sharp coefficient multiplier for each
positive integer derivative order and its maximizing integer degree are proved here in a
degree-indexed sequence model at positive correlation, not as a Gaussian-space domain
identification. -/
theorem graded_smoothing_operator_peak (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (hm : 0 < m) :
    let K := ⌈z/(1-z)⌉₊
    let g := fun k : ℕ => (k:ℝ)^m*(z^m)^k
    IsGreatest (Set.range g) (g K) ∧ (∀ C : ℝ,
      (∀ (s : Finset ℕ) (x : ℕ → ℝ), (∑ k ∈ s,(g k*x k)^2) ≤ C*∑ k ∈ s,x k^2) ↔ g K^2 ≤ C) ∧
      (g (K+1)=g K ↔ (K:ℝ)=z/(1-z)) := by
  intro K g
  let f (k : ℕ) := (k:ℝ)*z^k
  have gp k : g k = f k^m := by dsimp [g,f]; rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  have f0 k : 0 ≤ f k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1.le _)
  have step k : f (k+1)-f k = z^k*(z-k*(1-z)) := by dsimp [f]; rw [pow_succ]; push_cast; ring
  have denom := sub_pos.mpr hz.2
  have bound k : f k ≤ f K := by
    rcases le_total k K with hk|hk
    · have inc : ∀ j ≤ K, k ≤ j → f k ≤ f j := by
        intro j hj kj; induction j, kj using Nat.le_induction with
        | base => rfl
        | succ j kj ih =>
          apply (ih (by omega)).trans; apply sub_nonneg.mp; rw [step]
          have less : (j:ℝ) < z/(1-z) := Nat.lt_ceil.mp (by omega : j < K)
          exact mul_nonneg (pow_nonneg hz.1.le _) (sub_nonneg.mpr ((lt_div_iff₀ denom).mp less).le)
      exact inc _ le_rfl hk
    · apply (antitoneOn_nat_Ici_of_succ_le (f := f) (k := K) ?_)
        (show K ≤ K from le_rfl) (show K ≤ k from hk) hk
      intro j hj; apply sub_nonpos.mp; rw [step]
      have lower : z/(1-z) ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hz.1.le _)
        (sub_nonpos.mpr ((div_le_iff₀ denom).mp lower))
  have gn k : 0 ≤ g k := gp k ▸ pow_nonneg (f0 _) _
  have maxG k : g k ≤ g K := by rw [gp,gp]; exact pow_le_pow_left₀ (f0 _) (bound k) _
  refine ⟨⟨⟨K,rfl⟩, fun _ ⟨k,e⟩ => e ▸ maxG k⟩, ?_, ?_⟩
  · intro C; constructor
    · intro all; simpa using all {K} (fun _ => 1)
    · intro lo s x; rw [mul_sum]; apply sum_le_sum; intro k _; rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_pow_left₀ (gn k) (maxG k) 2).trans lo
  · simp_rw [gp]; rw [pow_left_inj₀ (f0 _) (f0 _) hm.ne',←sub_eq_zero,step,mul_eq_zero]
    simp only [(pow_pos hz.1 K).ne',false_or,sub_eq_zero]; rw [eq_div_iff denom.ne']; exact eq_comm

end MathlibExt.Analysis
