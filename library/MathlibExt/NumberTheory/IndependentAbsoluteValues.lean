/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AbsoluteValue.WeakApproximation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Independence of pairwise inequivalent absolute values

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Corollary 7.21.
-/

namespace AbsoluteValue
open Filter
open scoped Topology

/-- **No finite product formula for inequivalent nontrivial absolute values.**
Let $v_i$ be a finite family of pairwise inequivalent, nontrivial real-valued absolute
values on a field $K$. If real exponents $r_i$ satisfy $\prod_i v_i(a)^{r_i}=1$ for every
nonzero $a\in K$, then all of the exponents vanish.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Corollary 7.21, p. 114. -/
public theorem inequivalent_absolute_values_no_finite_product {K ι : Type*} [Field K] [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (hv : ∀ i, (v i).IsNontrivial)
    (hne : Pairwise fun i j => ¬ (v i).IsEquiv (v j)) (r : ι → ℝ)
    (h : ∀ a : K, a ≠ 0 → ∏ i, v i a ^ r i = 1) : ∀ i, r i = 0 := by
  classical
  intro i; obtain ⟨b,hb,hb1⟩ := hv i
  let t (j : ι) := if j=i then b else 1
  have nz (j : ι) : t j ≠ 0 := by dsimp [t]; split <;> simp_all
  let T (j : ι) := WithAbs.toAbs (v j) (t j)
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_algebraMap_pi hv hne) T)
  choose x hx using hs
  have lim (j : ι) : Tendsto (fun n => v j (x n)) atTop (𝓝 (v j (t j))) := by
    have H := (tendsto_pi_nhds.mp ht j).norm
    convert H using 1
    · funext n; rw [←hx n]; rfl
    · rw [show ‖T j‖ = v j (t j) from WithAbs.norm_toAbs_eq ..]
  have limP := tendsto_finsetProd Finset.univ (fun j _ => (lim j).rpow_const
    (p := r j) (Or.inl ((v j).pos (nz j)).ne'))
  have ev : ∀ᶠ n in atTop, x n ≠ 0 := by
    filter_upwards [(lim i).eventually_ne ((v i).pos (nz i)).ne'] with n hn
    exact fun e => hn (by rw [e,map_zero])
  have ident : ∏ j, v j (t j) ^ r j = 1 := tendsto_nhds_unique limP
    (tendsto_congr' (ev.mono (fun n hn => (h (x n) hn).symm)) |>.mp tendsto_const_nhds)
  rw [Finset.prod_eq_single i] at ident
  · apply (Real.rpow_right_inj ((v i).pos hb) hb1).mp
    simpa [t] using ident
  · intro j _ hj; simp [t,hj]
  · simp

end AbsoluteValue
