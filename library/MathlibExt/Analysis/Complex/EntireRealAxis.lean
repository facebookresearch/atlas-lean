/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Propagating real values of an entire function

Compare the function with its conjugate reflection. Agreement at real points accumulating at a
finite point forces the two entire functions to coincide by the identity theorem.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Complex

/-- **Accumulating real values of an entire function force conjugation symmetry.**
Suppose $f$ is entire and that real inputs at which $f$ takes real values accumulate at a finite
real point $c$. Then $f(\overline z)=\overline{f(z)}$ for every $z\in\mathbb C$.

Source: Propagation from a nonempty open interval to the whole real axis is posed as an exercise
in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3,
Exercise 11.3.10, p. 162. The accumulation hypothesis and conjugation symmetry are derived here. -/
theorem conj_symm_of_frequently_real {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) {c : ℝ}
    (h : ∃ᶠ x : ℝ in 𝓝[≠] c, (f x).im = 0) : ∀ z : ℂ, f (conj z) = conj (f z) := by
  let g := conj ∘ f ∘ conj
  have hg : Differentiable ℂ g := by
    intro z
    simpa only [conj_conj] using ((hf (conj z) (mem_univ _)).differentiableAt.conj_conj)
  have ht : Tendsto ofReal (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.inf (tendsto_principal_principal.mpr (fun x hx => by
      simpa using hx))
  have hag : f = g := hf.eq_of_frequently_eq (hg.differentiableOn.analyticOnNhd isOpen_univ)
    (ht.frequently (h.mono (fun x hx => by
      change f x = conj (f (conj (x : ℂ)))
      rw [conj_ofReal, conj_eq_iff_im.mpr hx])))
  intro z
  simpa only [g, Function.comp_apply, conj_conj] using congrFun hag (conj z)

/-- **An entire function real on an open interval is real on the real axis.**
If $f:\mathbb C\to\mathbb C$ is entire and takes real values at every point of a nonempty
open interval of the real axis, then $f(x)$ is real for every $x\in\mathbb R$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.10,
p. 162. -/
theorem real_on_real_of_real_on_interval {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Ioo a b, (f (x : ℂ)).im = 0) :
    ∀ x : ℝ, (f x).im = 0 := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hi : ∀ᶠ x : ℝ in 𝓝[≠] c, x ∈ Ioo a b := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hac hcb)
  have hall := hi.mono (fun x hx => h x hx)
  intro x
  exact conj_eq_iff_im.mp (by simpa only [conj_ofReal] using
    (conj_symm_of_frequently_real hf hall.frequently (x : ℂ)).symm)

end Complex
