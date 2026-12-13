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
# Unknown launch age in concordance-selected retry curves

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction by repetition, p. 19. Vadhan amplifies one-sided tests by
repetition. Here class reuse and an agreement-selected second cohort calibrate an unknown retry
origin.
-/

@[expose] public section
namespace MathlibExt.Probability.ConcordantRetryHiddenAge

/-- **Two independently calibrated failure tails at the same hidden age.** Within
a trial the class is persistent and, conditional on it, attempts fail independently with
the same class-specific rate; the concordance draw is an independent copy of that class
draw, independent of attempts. The two per-attempt failure rates are $a<b$ and
the initial high-to-low class odds are $o$. The second arm selects concordance
with an independent class draw, so its initial odds are $o^2$. Normalizers of
each arm are absorbed into its gain. The index $j$ counts extra attempts after
the hidden initial count $h$; the two row floors are unconstrained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction by repetition, p. 19. Vadhan repeats one-sided randomized tests.
The persistent-class retry tails with concordance selection and an unobserved time origin are
defined here. -/
def pair (a b o : ℝ) (h : ℕ) (g f t e : ℝ) (j : ℕ) :=
  (f+g*(a^(h+j)+o*b^(h+j)),e+t*(a^(h+j)+o^2*b^(h+j)))

private theorem poles (a b A B u v U V : ℝ) (ab : a < b) (AB : A < B) (nz : u ≠ 0 ∧ v ≠ 0)
    (h : ∀ j < 4, u * a ^ j + v * b ^ j = U * A ^ j + V * B ^ j) : a = A ∧ b = B := by
  have l := h 0 (by decide); have m := h 1 (by decide)
  have n := h 2 (by decide); have p := h 3 (by decide)
  have one : u*(a-A)*(a-B)+v*(b-A)*(b-B)=0 := by linear_combination n-(A+B)*m+A*B*l
  have two : a*u*(a-A)*(a-B)+b*v*(b-A)*(b-B)=0 := by linear_combination p-(A+B)*n+A*B*m
  have ea : (a-A)*(a-B)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ab.ne) nz.1); linear_combination two-b*one
  have eb : (b-A)*(b-B)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ab.ne) nz.2); linear_combination a*one-two
  rcases mul_eq_zero.mp ea with h|h <;> rcases mul_eq_zero.mp eb with k|k <;>
    constructor <;> linarith only [h,k,ab,AB]

private theorem amp (a b u v U V : ℝ) (ab : a ≠ b)
    (p : u + v = U + V)
    (q : u * a + v * b = U * a + V * b) : u = U ∧ v = V := by
  have e : u=U := by apply mul_right_cancel₀ (sub_ne_zero.mpr ab); linear_combination q-b*p
  exact ⟨e,by linarith only [p,e]⟩

/-- **The concordance arm disentangles the initial odds from a missing number of retries.**
Failure rates are positive, ordered, and below one in both fits. Compare five
consecutive records in both arms; all initial odds and gains are positive.
The records identify both rates, the initial odds, the hidden count (including
zero), and the two gains and offsets. Neither arm is calibrated against the other.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2, one-sided error reduction by repetition, p. 19. Vadhan discusses independent error
reduction. The two masked cohort measurements use the same clock but different initial class
odds; the resulting clock inverse is derived here. -/
theorem identify (a b o A B O : ℝ) (h H : ℕ) (g f t e G F T E : ℝ)
    (rates : 0 < a ∧ a < b ∧ b < 1 ∧ 0 < A ∧ A < B ∧ B < 1)
    (positive : 0 < o ∧ 0 < O ∧ 0 < g ∧ 0 < G ∧ 0 < t ∧ 0 < T) :
    (∀ j<5,pair a b o h g f t e j=pair A B O H G F T E j) ↔
      a=A ∧ b=B ∧ o=O ∧ h=H ∧ g=G ∧ f=F ∧ t=T ∧ e=E := by
  constructor
  · intro obs; obtain ⟨pa,ab,ub,pA,AB,uB⟩ := rates; obtain ⟨po,pO,pg,pG,pt,pT⟩ := positive
    have pb := pa.trans ab; have pB := pA.trans AB
    let low := fun (a g : ℝ) (h : ℕ) ↦ g*a^h*(1-a)
    let high := fun (b o g : ℝ) (h : ℕ) ↦ o*low b g h
    have dif (j : ℕ) (hj : j < 4) :
        low a g h*a^j+high b o g h*b^j=low A G H*A^j+high B O G H*B^j ∧
        low a t h*a^j+high b (o^2) t h*b^j=low A T H*A^j+high B (O^2) T H*B^j := by
      have l := obs j (by omega); have r := obs (j+1) (by omega)
      have p := congrArg Prod.fst l; have q := congrArg Prod.fst r
      have v := congrArg Prod.snd l; have w := congrArg Prod.snd r
      dsimp only [low,high,pair] at *; simp only [pow_add,pow_one] at p q v w
      exact ⟨by linear_combination p-q,by linear_combination v-w⟩
    have lpos (x g : ℝ) (n : ℕ) (p : 0<x) (pg : 0<g) (lt : x<1) : 0<low x g n :=
      mul_pos (mul_pos pg (pow_pos p n)) (sub_pos.mpr lt)
    obtain ⟨rfl,rfl⟩ := poles _ _ _ _ _ _ _ _ ab AB
      ⟨(lpos a g h pa pg (ab.trans ub)).ne',(mul_pos po (lpos b g h pb pg ub)).ne'⟩
      (fun j hj ↦ (dif j hj).1)
    have eqs (v V k K : ℝ) (vv : v ≠ 0) (l : low a v h=low a V H) (r : high b k v h=high b K V H) :
        k*(b/a)^h=K*(b/a)^H := by
      have ha := mul_right_cancel₀ (sub_pos.mpr (ab.trans ub)).ne' l
      have hb : k*v*b^h=K*V*b^H := by
        apply mul_right_cancel₀ (sub_pos.mpr ub).ne'
        dsimp only [high,low] at r; linear_combination r
      rw [div_pow,div_pow]; field_simp [pa.ne']; apply mul_left_cancel₀ vv
      linear_combination a^H*hb-K*b^H*ha
    have both := amp _ _ _ _ _ _ ab.ne (by simpa using (dif 0 (by decide)).1)
      (by simpa using (dif 1 (by decide)).1)
    have late := amp _ _ _ _ _ _ ab.ne (by simpa using (dif 0 (by decide)).2)
      (by simpa using (dif 1 (by decide)).2)
    have first := eqs _ _ _ _ pg.ne' both.1 both.2; have second := eqs _ _ _ _ pt.ne' late.1 late.2
    have zero : o=O := by
      apply mul_right_cancel₀ (mul_pos po (pow_pos (div_pos pb pa) h)).ne'
      linear_combination second-O*first
    subst O; have age := (pow_right_strictMono₀ ((one_lt_div pa).mpr ab)).injective
      (mul_left_cancel₀ po.ne' first)
    subst H; have lg : g=G := by
      apply mul_right_cancel₀ (mul_pos (pow_pos pa h) (sub_pos.mpr (ab.trans ub))).ne'
      have z := both.1; dsimp only [low] at z; linear_combination z
    have hg : t=T := by
      apply mul_right_cancel₀ (mul_pos (pow_pos pa h) (sub_pos.mpr (ab.trans ub))).ne'
      have z := late.1; dsimp only [low] at z; linear_combination z
    subst G; subst T; have z := obs 0 (by decide)
    exact ⟨rfl,rfl,rfl,rfl,rfl,add_right_cancel (congrArg Prod.fst z),rfl,
      add_right_cancel (congrArg Prod.snd z)⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Probability.ConcordantRetryHiddenAge
