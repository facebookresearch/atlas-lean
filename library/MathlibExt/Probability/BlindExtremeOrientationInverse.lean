/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unlabeled maximum-or-minimum batch reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent numerical samples. The
unknown extreme selector and the inversion from two batch sizes are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BlindExtremeOrientationInverse

/-- **Unmarked extremum probability at a cut.** For $k \ge 1$ independent scores with
common cut probability $u$, report the maximum with probability $a \in [0,1]$ and the
minimum otherwise. The choice is independent, and the output does not identify the chosen extreme.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan studies independent oracle observations.
This hidden choice of sample extreme is defined here. -/
def report (a u : ℝ) (k : ℕ) := a*u^k+(1-a)*(1-(1-u)^k)

/-- **Two and three draws identify a blind extremum selector.** The same orientation
chance is used at both batch sizes and all cuts. The two reported CDFs determine each source
CDF value and then the orientation chance whenever at least one cut has mass strictly between
zero and one. With binary CDF values only, the chance is entirely invisible. The two-draw
readout alone can agree at different interior source and orientation parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite samples, pp. 24–25. Vadhan uses independent samples of finite
quantities. The cancellation across two batch sizes and complete ambiguity criterion are proved
here. -/
theorem identify {I : Type*} (u v : I → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    ((∀ i,report a (u i) 2=report b (v i) 2 ∧ report a (u i) 3=report b (v i) 3) ↔
      u=v ∧ (a=b ∨ ∀ i,u i=0 ∨ u i=1)) ∧
      ∃ x y c d : ℝ,x∈Set.Ioo (0:ℝ) 1 ∧ y∈Set.Ioo (0:ℝ) 1 ∧
        c∈Set.Ioo (0:ℝ) 1 ∧ d∈Set.Ioo (0:ℝ) 1 ∧
        x≠y ∧ c≠d ∧ report c x 2=report d y 2 := by
  have cancel (t x : ℝ) : 2*report t x 3-3*report t x 2=2*x^3-3*x^2 := by dsimp [report]; ring
  have strict (x y : ℝ) (lo : 0 ≤ x) (hi : y ≤ 1) (lt : x < y) :
      2*y^3-3*y^2 < 2*x^3-3*x^2 := by
    have e : 0 < y*(1-x) := mul_pos (by linarith) (by linarith)
    have ex := mul_nonneg lo (sub_nonneg.mpr hi)
    have exx := mul_nonneg lo (show 0 ≤ 1-x by linarith)
    have eyy := mul_nonneg (lo.trans lt.le) (sub_nonneg.mpr hi)
    have pos : 0 < 3*x+3*y-2*x^2-2*x*y-2*y^2 := by nlinarith only [e,ex,exx,eyy]
    nlinarith only [mul_pos (sub_pos.mpr lt) pos]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro pair; have eq i : u i=v i := by
      have poly := cancel a (u i); rw [(pair i).1,(pair i).2,cancel] at poly
      rcases lt_trichotomy (u i) (v i) with lt|e|gt
      · exact ((strict _ _ (hu i).1 (hv i).2 lt).ne poly).elim
      · exact e
      · exact ((strict _ _ (hv i).1 (hu i).2 gt).ne poly.symm).elim
    refine ⟨funext eq,?_⟩; by_cases ab : a=b
    · exact Or.inl ab
    · right; intro i; have e := (pair i).1; rw [← eq i] at e
      have zero : (a-b)*(u i*(u i-1))=0 := by dsimp [report] at e; linear_combination e/2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ab)) with h|h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
  · rintro ⟨rfl,ab|ends⟩ i
    · subst b; exact ⟨rfl,rfl⟩
    · rcases ends i with h|h <;> simp [report,h]
  · refine ⟨1/2,2/5,1/2,7/24,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [report]

end MathlibExt.Probability.BlindExtremeOrientationInverse
