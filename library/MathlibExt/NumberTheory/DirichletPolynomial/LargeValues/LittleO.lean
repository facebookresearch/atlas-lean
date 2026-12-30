/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From bounds with every power $T^{\varepsilon}$ to a single factor $T^{o(1)}$

Estimates in analytic number theory are often proved in the form where for every
$\varepsilon > 0$ there is $C_\varepsilon$ with $X \le C_\varepsilon T^{\varepsilon} Y$, and
stated in the form $X \le T^{o(1)} Y$. This file proves that the first form implies the second,
for any property monotone in the constant: a diagonal choice of $\varepsilon$ depending on $T$
gives a single function $o(T) \to 0$.
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Filter Topology

/-- **Bounds with every power $T^{\varepsilon}$ give a factor $T^{o(1)}$.** Let $Q(T, c)$ be a
property of reals $T$ and $c$ that is monotone in $c$: if $Q(T, c)$ and $c \le c'$ then
$Q(T, c')$. Suppose that for every $\varepsilon > 0$ there is a constant $C$ such that
$Q(T, C T^{\varepsilon})$ holds for all $T > 1$. Then there is a function $o$ with
$o(T) \to 0$ as $T \to \infty$ such that $Q(T, T^{o(T)})$ holds for all $T > 1$. -/
public theorem exists_isLittleO_of_forall_pos {Q : ℝ → ℝ → Prop}
    (hmono : ∀ T c c', Q T c → c ≤ c' → Q T c')
    (h : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ T > (1 : ℝ), Q T (C * T ^ ε)) :
    ∃ o : ℝ → ℝ, o =o[Filter.atTop] (1 : ℝ → ℝ) ∧ ∀ T > (1 : ℝ), Q T (T ^ (o T)) := by
  choose C hC using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  -- The exponent obtained from the bound with $\varepsilon = 1/(k+1)$ and constant
  -- $\max(C_k, 1)$: $T^{f_k(T)} = \max(C_k, 1) T^{1/(k+1)}$ for $T > 1$.
  set f : ℕ → ℝ → ℝ := fun k T => 1 / ((k : ℝ) + 1) + Real.log (max (C k) 1) / Real.log T
    with hf
  have hD : ∀ k, 0 < max (C k) 1 := fun k => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hf0 : ∀ k, ∀ T > (1 : ℝ), 0 ≤ f k T := fun k T hT =>
    add_nonneg (by positivity)
      (div_nonneg (Real.log_nonneg (le_max_right _ _)) (Real.log_pos hT).le)
  have hQ : ∀ k, ∀ T > (1 : ℝ), Q T (T ^ f k T) := by
    intro k T hT
    refine hmono T _ _ (hC k T hT) ?_
    have hT0 : 0 < T := by linarith
    have hlogT : 0 < Real.log T := Real.log_pos hT
    have hpow : T ^ f k T = max (C k) 1 * T ^ (1 / ((k : ℝ) + 1)) := by
      rw [hf, Real.rpow_add hT0, mul_comm]
      congr 1
      rw [Real.rpow_def_of_pos hT0, mul_div_cancel₀ _ hlogT.ne', Real.exp_log (hD k)]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Take the best of the first $\lfloor T \rfloor + 1$ exponents.
  set o : ℝ → ℝ := fun T =>
    (Finset.range (⌊T⌋₊ + 1)).inf' Finset.nonempty_range_add_one (fun k => f k T) with ho
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_gt_atTop 1] with T hT
      exact lt_of_lt_of_le ha (Finset.le_inf' _ _ fun k _ => hf0 k T hT)
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
      have hlim : Tendsto (f k) atTop (𝓝 (1 / ((k : ℝ) + 1) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      rw [add_zero] at hlim
      filter_upwards [hlim.eventually (gt_mem_nhds hk), eventually_ge_atTop (k : ℝ)]
        with T hfT hkT
      refine lt_of_le_of_lt (Finset.inf'_le _ ?_) hfT
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hkT))
  · intro T hT
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one (fun k => f k T)
    simp only [ho]
    rw [hk]
    exact hQ k T hT

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
