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
# Range-only readings of windowed quadratic symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents words by polynomial evaluations over finite
fields. The real convex quadratic range meter, its two-dose comparison and resolution boundary are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuadraticRangeWindowAlias

private noncomputable def extra (w d : ℝ) :=
  if 2*w≤d then 0 else if w≤d then (2*w-d)^2/w else 3*w-2*d

/-- **Difference between double-width and single-width range readings of a quadratic.**
For the word $a(x-c)^2+b$ let $d=|x-c|$. Its range at radius $w$ is
$a(4wd+\max(0,w-d)^2)$. Subtract the reading at $w$ from the one at $2w$ at
the same key, cancelling any common additive pedestal there. The constant $b$
also never enters. This is the resulting paired reading in three distance regimes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents words by polynomial evaluations. This real
quadratic range-difference readout is defined here. -/
noncomputable def reading (a c w x : ℝ) :=
  let d := |x-c|
  a*w*(4*d+(if 2*w≤d then 0 else if w≤d then (2*w-d)^2/w else 3*w-2*d))

private theorem strict (u w d : ℝ) (pu : 0 < u) (uw : u < w) (live : d < 2 * w) :
    extra u d < extra w d := by
  have pw := pu.trans uw; dsimp only [extra]; rw [ite_eq_right (not_le.mpr live)]
  by_cases asleep : 2*u≤d
  · rw [ite_eq_left asleep]; split_ifs with h
    · exact div_pos (sq_pos_of_pos (sub_pos.mpr live)) pw
    · linarith
  · rw [ite_eq_right asleep]; by_cases hi : w≤d
    · rw [ite_eq_left hi,ite_eq_left (uw.le.trans hi)]; apply (div_lt_div_iff₀ pu pw).mpr
      have prod : 0<4*w*u-d^2 := by
        nlinarith only [mul_pos (sub_pos.mpr (lt_of_not_ge asleep)) (by linarith : 0<2*u+d),
          mul_pos (sub_pos.mpr uw) pu]
      nlinarith only [mul_pos (sub_pos.mpr uw) prod]
    · rw [ite_eq_right hi]; split_ifs with lo
      · apply (div_lt_iff₀ pu).mpr
        have bd := mul_nonneg (sub_nonneg.mpr lo) (show 0≤4*u-d by linarith)
        nlinarith only [bd,mul_pos (show 0<w-d by linarith) pu]
      · linarith

/-- **Two distant flanks and a probe set classify every invisible change of radius.**
The vertex of each candidate lies between the flanks, at least twice its own radius
from either flank. Matching paired readings there fixes the vertex and the product
of curvature with radius. An unequal pair of widths can then match all other probes
exactly when every such key stays at least twice the larger width from the vertex.
Equality at the edge of that blind interval is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluation codes over finite fields. This exact
resolution boundary for positive real quadratic range meters is derived here. -/
theorem aliases (l h a c w A C W : ℝ) (S : Set ℝ) (pa : 0 < a) (pw : 0 < w) (pW : 0 < W)
    (flank : l + 2 * w ≤ c ∧ c + 2 * w ≤ h) (other : l + 2 * W ≤ C ∧ C + 2 * W ≤ h) :
    (reading a c w l=reading A C W l ∧ reading a c w h=reading A C W h ∧
        ∀ x∈S,reading a c w x=reading A C W x) ↔
      c=C ∧ a*w=A*W ∧ (w=W ∨ ∀ x∈S,2*max w W≤|x-c|) := by
  have outside a c w x (e : 2*w≤|x-c|) : reading a c w x=a*w*(4*|x-c|) := by simp [reading,e]
  have sides a c w (p : 0<w) (left : l+2*w≤c) (right : c+2*w≤h) :
      reading a c w l=a*w*(4*(c-l)) ∧ reading a c w h=a*w*(4*(h-c)) := by
    have L : |l-c|=c-l := by rw [abs_of_nonpos (by linarith : l-c≤0)]; ring
    have H : |h-c|=h-c := abs_of_nonneg (by linarith)
    exact ⟨by rw [outside _ _ _ _ (by rw [L]; linarith),L],
      by rw [outside _ _ _ _ (by rw [H]; linarith),H]⟩
  obtain ⟨l1,h1⟩ := sides a c w pw flank.1 flank.2; obtain ⟨l2,h2⟩ := sides A C W pW other.1 other.2
  rw [l1,h1,l2,h2]; constructor
  · rintro ⟨le,he,seen⟩
    have prod : a*w=A*W := by
      apply mul_right_cancel₀ (show h-l≠0 by linarith [flank.1,flank.2])
      linear_combination (le+he)/4
    have pos := mul_pos pa pw
    have eq : c=C := by apply mul_left_cancel₀ pos.ne'; rw [←prod] at le; linear_combination le/4
    subst C; refine ⟨rfl,prod,?_⟩; by_cases same : w=W
    · exact .inl same
    · right; intro x hx; by_contra! small
      have e := seen x hx; change a*w*(_+extra w _) = A*W*(_+extra W _) at e
      rw [←prod] at e; have ol := add_left_cancel (mul_left_cancel₀ pos.ne' e)
      rcases lt_or_gt_of_ne same with v|v
      · rw [max_eq_right v.le] at small; exact (strict _ _ _ pw v small).ne ol
      · rw [max_eq_left v.le] at small; exact (strict _ _ _ pW v small).ne ol.symm
  · rintro ⟨rfl,prod,cond⟩; refine ⟨by rw [prod],by rw [prod],?_⟩
    intro x hx; rcases cond with rfl|cond
    · dsimp only [reading]; rw [prod]
    · have e := cond x hx; rw [outside _ _ _ _ (by linarith [le_max_left w W]),
        outside _ _ _ _ (by linarith [le_max_right w W]),prod]

end MathlibExt.InformationTheory.QuadraticRangeWindowAlias
