/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# The hidden scale between movement and holding records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, two-step walks, pp. 105–106. Vadhan composes
finite walk transitions. The three separately normalized stationary observation arms and their
exceptional scale ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SeparateStayJumpClockScale
open Finset

/-- **Double-hold profile for a stationary time-homogeneous Markov chain.** For a site with
mass $a$ among holds and $b$ among jump origins, its stationary mass is $sa+(1-s)b$ when
$s$ is the hold fraction. Given the current site, the probability of the next hold is
independent of whether the previous step was a hold. Thus the double-hold weight is
$(sa)^2/(sa+(1-s)b)$. The profile omits $s^2$ because the histogram is normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, two-step walks, pp. 105–106. Vadhan composes
walk transitions. The double-hold profile under separately normalized stay and move records is
defined here. -/
noncomputable def profile (a b s : ℝ) := a^2/(s*a+(1-s)*b)

/-- **The stationary scale between holds and jumps is determined unless their profiles coincide.**
Assume the two profiles on finitely many sites are strictly positive and separately sum to one,
and both proposed hold fractions lie strictly between zero and one. The double-hold label
weights are proportional by a positive scalar exactly when the fractions agree or the profiles
are identical. In either case the profiles after removing the respective factors $s^2$ and
$t^2$ agree exactly. Once known, the scale combines the conditional jump-edge and hold weights into the original
stationary traffic table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.3.2, two-step walks, pp. 105–106. Vadhan defines
the one-step walk matrix. The exceptional case for these three conditional observation classes is
proved here. -/
theorem identify {I : Type*} [Fintype I] (a b : I → ℝ) (s t : ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (an : ∑ i, a i = 1) (bn : ∑ i, b i = 1)
    (ps : 0 < s ∧ s < 1) (pt : 0 < t ∧ t < 1) :
    let P := fun r i ↦ profile (a i) (b i) r
    (∀ c : ℝ,0 < c → (∀ i,P s i=c*P t i) → c=1) ∧
      ((∃ c : ℝ,0 < c ∧ ∀ i,P s i=c*P t i) ↔ s=t ∨ a=b) := by
  intro P
  let m := fun r i ↦ r*a i+(1-r)*b i
  have pos r (pr : 0 < r ∧ r < 1) i : 0 < m r i :=
    add_pos (mul_pos pr.1 (pa i)) (mul_pos (sub_pos.mpr pr.2) (pb i))
  have total r : (∑ i,m r i)=1 := by dsimp [m]; rw [sum_add_distrib,← mul_sum,← mul_sum,an,bn]; ring
  have relation c (fit : ∀ i,P s i=c*P t i) i : m t i=c*m s i := by
    have h := fit i; change (a i)^2/m s i=c*((a i)^2/m t i) at h
    field_simp [(pos s ps i).ne',(pos t pt i).ne'] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 (pa i).ne'); linear_combination h
  have scale c (fit : ∀ i,P s i=c*P t i) : c=1 := by
    have z := sum_congr (s₁ := univ) rfl (fun i _ ↦ relation c fit i)
    rw [← mul_sum,total,total,mul_one] at z; exact z.symm
  refine ⟨fun c _ h ↦ scale c h,?_⟩; constructor
  · rintro ⟨c,_,fit⟩; by_cases eq : s=t; · exact Or.inl eq
    right; funext i; have h := relation c fit i; rw [scale c fit,one_mul] at h
    dsimp only [m] at h; apply mul_left_cancel₀ (sub_ne_zero.mpr eq); linear_combination -h
  · intro h; refine ⟨1,by norm_num,?_⟩; intro i; rw [one_mul]
    rcases h with rfl|rfl; · rfl
    dsimp only [P,profile]; congr 1; ring

end MathlibExt.Probability.SeparateStayJumpClockScale
