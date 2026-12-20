/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

/-- **The global quadratic tangent remainder for an absolute power has best coefficient q/2.**
For $q\ge2$, subtract $1+qx$ from $|1+x|^q$. The result is at least $(q/2)x^2$,
with equality at $x=-2$ for every such $q$. If $q>2$, only $0$ and $-2$ give equality.
The ratio of the remainder to $x^2$ has limit $q(q-1)/2$ near zero, not in general its
global minimum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.13(f), p. 316, which asks for a positive uniform quadratic
lower bound in (10.32). The sharp fixed-exponent constant q/2, equality cases, and the
continuous value of the quotient at zero from part (c) are proved here. No comparison with the
reflected power at a scaled input is claimed. -/
theorem absolute_power_tangent_remainder (q : ℝ) (hq : 2 ≤ q) :
    let F := fun x : ℝ => |1+x|^q - 1 - q*x
    (∀ x, (q/2)*x^2 ≤ F x) ∧ (∀ c : ℝ, (∀ x, c*x^2 ≤ F x) → c ≤ q/2) ∧
      (∀ x, F x = (q/2)*x^2 ↔ q=2 ∨ x=0 ∨ x= -2) ∧
        Tendsto (fun x => F x / x^2) (𝓝[≠] 0) (𝓝 (q*(q-1)/2)) := by
  intro F
  have idPow (x : ℝ) : (1+((1+x)^2-1))^(q/2) = |1+x|^q := by
    rw [show 1+((1+x)^2-1)=(1+x)^2 by ring,← sq_abs,← rpow_natCast_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have lower x := one_add_mul_self_le_rpow_one_add (s := (1+x)^2-1) (p := q/2)
    (by nlinarith [sq_nonneg (1+x)]) (by linarith)
  have value : F (-2)=2*q := by dsimp [F]; norm_num; ring
  refine ⟨fun x => by have h := lower x; rw [idPow] at h; dsimp [F]; linarith only [h],?_,?_,?_⟩
  · intro c h; have t := h (-2); rw [value] at t; linarith
  · intro x; constructor
    · intro h; by_contra! bad; have qq : 1<q/2 := by rcases bad with ⟨a,_,_⟩; grind
      have ne : (1+x)^2-1≠0 := by
        intro eq; rcases bad with ⟨_,b,c⟩
        have := (mul_eq_zero.mp (show x*(x+2)=0 by nlinarith only [eq])).resolve_left b
        exact c (by linarith)
      have t := one_add_mul_self_lt_rpow_one_add (s := (1+x)^2-1)
        (by nlinarith [sq_nonneg (1+x)]) ne qq
      rw [idPow] at t; dsimp [F] at h; linarith only [t,h]
    · rintro (rfl|rfl|rfl) <;> dsimp [F] <;> norm_num [sq_abs] <;> ring
  · let d x := q*(1+x)^(q-1)-q
    have df : ∀ᶠ x in 𝓝[≠] (0:ℝ), HasDerivAt F (d x) x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1:ℝ)<0))] with x hx
      have pos : 1+id x≠0 := by dsimp; linarith
      have t := (((hasDerivAt_id x).const_add 1).rpow_const (p := q) (Or.inl pos)).sub_const 1
      have h := t.sub ((hasDerivAt_id x).const_mul q)
      apply (h.congr_of_eventuallyEq _).congr_deriv
      · dsimp [d]; ring
      · filter_upwards [lt_mem_nhds hx] with y hy
        simp [F,Pi.sub_apply,abs_of_pos (by linarith : 0<1+y)]
    have dd : HasDerivAt d (q*(q-1)) 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).const_add 1).rpow_const (p := q-1) (Or.inl (by norm_num))
      have t := (h.const_mul q).sub_const q
      simpa [d] using t
    have slope := dd.tendsto_slope
    have lim : Tendsto (fun x => d x/(2*x)) (𝓝[≠] (0:ℝ)) (𝓝 (q*(q-1)/2)) := by
      have t := slope.div_const 2; apply t.congr'; apply Eventually.of_forall; intro x
      change _root_.slope d 0 x / 2=d x/(2*x); rw [slope_def_field]; simp [d]; ring
    apply HasDerivAt.lhopital_zero_nhdsNE df (g' := fun x => 2*x)
    · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_ne_zero (by norm_num) hx
    · have c : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
      simpa [F] using (c.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · simpa using ((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · exact lim

end MathlibExt.Complexity
