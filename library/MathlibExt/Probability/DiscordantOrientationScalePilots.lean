/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Conditional pair orientations and raw discordance pilots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §2.3.1, independent samples, p. 24. Vadhan studies
independent trials. The censored pair comparisons and the scale calibration from raw discordance
readings are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscordantOrientationScalePilots

/-- **Unconditional probability of a discordant pair from two independent tosses
with positive coin odds, including separate tosses for a repeated index.**
Either coin may supply the single success. Conditioning on that event makes the chance
that the first coin succeeded equal to its odds divided by the sum of the two odds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §2.3.1, independent samples, p. 24. Vadhan uses
independent trials. The discordance audit for heterogeneous pairs is defined here. -/
noncomputable def raw (x y : ℝ) := (x+y)/((1+x)*(1+y))

/-- **A raw pilot pair leaves at most two common odds scales.** Positive coin
odds are compared by all pair orientations conditional on discordance. These data alone
identify the odds only up to a common positive scale. A raw discordance reading on a pilot pair
restricts that scale to one or the reciprocal of the product of its original odds. Two pilots with
unequal products remove the nontrivial alternative. On a constant-odds panel all pilots
can fail to distinguish two different biases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §2.3.1, independent samples, p. 24. Vadhan describes
independent finite samples. The scale fiber and calibration using two raw pair readings are
proved here. -/
theorem calibrate {I : Type*} (o : I) (x y : I → ℝ) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    let dir := fun a b : ℝ ↦ a/(a+b)
    let same := ∀ i j,dir (x i) (x j)=dir (y i) (y j)
    (same ↔ ∃ t : ℝ,0 < t ∧ ∀ i,y i=t*x i) ∧
      (∀ t : ℝ,0 < t → ∀ i j,raw (t*x i) (t*x j)=raw (x i) (x j) ↔ t=1 ∨ t*x i*x j=1) ∧
      (same → ∀ i j k l,x i*x j ≠ x k*x l → raw (y i) (y j)=raw (x i) (x j) →
        raw (y k) (y l)=raw (x k) (x l) → x=y) ∧
      (dir 2 2=dir (1/2) (1/2) ∧ raw 2 2=raw (1/2) (1/2)) := by
  intro dir same
  have fiber : same ↔ ∃ t : ℝ,0 < t ∧ ∀ i,y i=t*x i := by
    constructor
    · intro obs; refine ⟨y o/x o,div_pos (py o) (px o),?_⟩; intro i
      have h := obs i o; dsimp [dir] at h
      rw [div_eq_div_iff (add_pos (px i) (px o)).ne' (add_pos (py i) (py o)).ne'] at h
      field_simp [(px o).ne']; linear_combination -h
    · rintro ⟨t,pt,eq⟩ i j; dsimp [dir]; rw [eq,eq,← mul_add]; field_simp
  have pilot t (p : 0 < t) i j : raw (t*x i) (t*x j)=raw (x i) (x j) ↔ t=1 ∨ t*x i*x j=1 := by
    dsimp [raw]; rw [div_eq_div_iff (by positivity [px i,px j]) (by positivity [px i,px j])]
    have fac : (t*x i+t*x j)*((1+x i)*(1+x j))-(x i+x j)*((1+t*x i)*(1+t*x j))=
        -(x i+x j)*(t-1)*(t*x i*x j-1) := by ring
    have nz : -(x i+x j) ≠ 0 := neg_ne_zero.mpr (add_pos (px i) (px j)).ne'
    constructor
    · intro eq; have z : -(x i+x j)*(t-1)*(t*x i*x j-1)=0 := fac ▸ sub_eq_zero.mpr eq
      rcases mul_eq_zero.mp z with l|r
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left nz))
      · exact Or.inr (sub_eq_zero.mp r)
    · rintro (e|e) <;> apply sub_eq_zero.mp <;> rw [fac] <;> simp [e]
  refine ⟨fiber,pilot,?_,by norm_num [dir,raw]⟩
  intro h i j k l ne a b; obtain ⟨t,pt,eq⟩ := fiber.mp h; rw [eq,eq] at a b
  have t1 : t=1 := by
    rcases (pilot _ pt _ _).mp a with one|one; · exact one
    rcases (pilot _ pt _ _).mp b with two|two; · exact two
    exact (ne (mul_left_cancel₀ pt.ne' (by linear_combination one-two))).elim
  funext z; rw [eq,t1,one_mul]

end MathlibExt.Probability.DiscordantOrientationScalePilots
