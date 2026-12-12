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
# First confirmations under dependent repetitions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, p. 22. Vadhan analyzes repetition with independent outcomes. The
correlated transition model and its stopping-bin ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstConfirmationClockGauge

/-- **First repeated-left stopping masses, indexed by the number of switches.** Start
on the left with probability $u$. Given any positive-probability history before stopping,
the next switch probability is $a$ if currently left and $b$ if currently right. Before
the first equal adjacent pair the verdicts must alternate;
the terminal repeat given the left state has probability $1-a$. Exchanging left and
right gives the repeat-right masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, p. 22. Vadhan analyzes independent repetition. The two-state
first-confirmation experiment is defined here. -/
def bin (u a b : ℝ) (n : ℕ) := (a*b)^(n/2)*(if n%2=0 then u else (1-u)*b)*(1-a)

/-- **Normalized confirmation clocks and the first total leave one exceptional family.**
Suppose both candidate initial probabilities and all four switch probabilities are
strictly between zero and one. In each output label divide its stopping masses by
its own first bin. Their next-bin ratios plus the total first-bin mass determine every
normalized stopping mass. They identify all parameters unless both labels have equal
next-bin ratios; at common ratio $h$ the other initial weight $U$ is unrestricted
except that $A(1-U)^{-1}U=B U^{-1}(1-U)=h$ and both rates must stay interior. Distinct
interior parameters can therefore give indistinguishable normalized clocks at all lags.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, p. 22. Vadhan studies repetition at a fixed horizon. The data
requirements and ambiguity under stopping and label-specific normalization are proved here. -/
theorem classify (u a b U A B : ℝ) (hu : u ∈ Set.Ioo 0 1) (hU : U ∈ Set.Ioo 0 1)
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hA : A ∈ Set.Ioo 0 1) (hB : B ∈ Set.Ioo 0 1) :
    let ratios := fun x s t ↦ (bin x s t 1/bin x s t 0,bin (1-x) t s 1/bin (1-x) t s 0)
    let total := fun x s t ↦ bin x s t 0+bin (1-x) t s 0
    let norm := fun x s t n ↦ bin x s t n/bin x s t 0
    (ratios u a b=ratios U A B ∧ total u a b=total U A B ↔
      (u=U ∧ a=A ∧ b=B) ∨ ∃ h : ℝ, (1-u)*b=h*u ∧ u*a=h*(1-u) ∧
        (1-U)*B=h*U ∧ U*A=h*(1-U)) ∧
    (ratios u a b=ratios U A B ↔ ∀ n, norm u a b n=norm U A B n ∧
      norm (1-u) b a n=norm (1-U) B A n) := by
  intro ratios total norm
  have formula x s t (nz : x≠0) (hs : s≠1) n :
      norm x s t n=(s*t)^(n/2)*(if n%2=0 then 1 else (1-x)*t/x) := by
    have z : bin x s t 0=x*(1-s) := by simp [bin]
    dsimp only [norm]; rw [z]; simp only [bin]
    split_ifs <;> field_simp [nz,sub_ne_zero.mpr hs.symm]
  have rat x s t (hx : x ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) :
      ratios x s t=((1-x)*t/x,x*s/(1-x)) := by
    apply Prod.ext
    · simpa [ratios,norm] using formula x s t hx.1.ne' hs.2.ne 1
    · simpa [ratios,norm] using formula (1-x) t s (sub_pos.mpr hx.2).ne' ht.2.ne 1
  let l := (1-u)*b/u; let r := u*a/(1-u)
  have lu : (1-u)*b=l*u := (div_mul_cancel₀ _ hu.1.ne').symm
  have ru : u*a=r*(1-u) := (div_mul_cancel₀ _ (sub_pos.mpr hu.2).ne').symm
  have base : ratios u a b=ratios U A B ↔ (1-U)*B=l*U ∧ U*A=r*(1-U) := by
    rw [rat _ _ _ hu ha hb,rat _ _ _ hU hA hB,Prod.mk.injEq]
    constructor
    · rintro ⟨L,R⟩; exact ⟨(eq_div_iff hU.1.ne').mp L |>.symm,
        (eq_div_iff (sub_pos.mpr hU.2).ne').mp R |>.symm⟩
    · rintro ⟨L,R⟩; exact ⟨(eq_div_iff hU.1.ne').mpr L.symm,
        (eq_div_iff (sub_pos.mpr hU.2).ne').mpr R.symm⟩
  have totalEq (x s t : ℝ) : total x s t=1-x*s-(1-x)*t := by simp [total,bin]; ring
  constructor
  · rw [base,totalEq,totalEq]; constructor
    · rintro ⟨⟨L,R⟩,eq⟩; have z : (l-r)*(u-U)=0 := by linear_combination -eq-lu-ru+L+R
      rcases mul_eq_zero.mp z with h|h
      · right; have e := sub_eq_zero.mp h; exact ⟨l,lu,e ▸ ru,L,e ▸ R⟩
      · left; have e := sub_eq_zero.mp h; subst U
        exact ⟨rfl,mul_left_cancel₀ hu.1.ne' (ru.trans R.symm),
          mul_left_cancel₀ (sub_pos.mpr hu.2).ne' (lu.trans L.symm)⟩
    · rintro (⟨rfl,rfl,rfl⟩|⟨h,h₁,h₂,h₃,h₄⟩)
      · exact ⟨⟨lu,ru⟩,rfl⟩
      · have el : l=h := mul_right_cancel₀ hu.1.ne' (lu.symm.trans h₁)
        have er : r=h := mul_right_cancel₀ (sub_pos.mpr hu.2).ne' (ru.symm.trans h₂)
        rw [el,er]; exact ⟨⟨h₃,h₄⟩,by linear_combination -h₁-h₂+h₃+h₄⟩
  · constructor
    · intro eq; obtain ⟨L,R⟩ := base.mp eq
      have prod (x s t l r : ℝ) (X : x≠0) (Y : 1-x≠0) (e : (1-x)*t=l*x) (f : x*s=r*(1-x)) :
          s*t=l*r := by
        apply mul_left_cancel₀ (mul_ne_zero X Y); linear_combination x*s*e+l*x*f
      have same := (prod u a b l r hu.1.ne' (sub_pos.mpr hu.2).ne' lu ru).trans
        (prod U A B l r hU.1.ne' (sub_pos.mpr hU.2).ne' L R).symm
      intro n; rw [rat _ _ _ hu ha hb,rat _ _ _ hU hA hB,Prod.mk.injEq] at eq
      constructor
      · rw [formula _ _ _ hu.1.ne' ha.2.ne,formula _ _ _ hU.1.ne' hA.2.ne,same,eq.1]
      · rw [formula _ _ _ (sub_pos.mpr hu.2).ne' hb.2.ne,
            formula _ _ _ (sub_pos.mpr hU.2).ne' hB.2.ne, mul_comm b a,same,mul_comm A B]
        simp only [sub_sub_cancel,eq.2]
    · intro all; exact Prod.ext (all 1).1 (all 1).2

end MathlibExt.Probability.FirstConfirmationClockGauge
