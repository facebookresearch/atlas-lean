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
# Hidden single or double replication in failure surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan uses independent repetitions. A hidden common
multiplicity and two unlabelled failure horizons form a distinct inverse question.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedUnloggedDoubletFailureRate

/-- **Mean and dispersion in a hidden single-or-double failure assay.** Let $x$ be the
one-tick failure probability of a single copy. With prior odds $c^2$ for two copies rather
than one, the multiplicity stays fixed throughout a read. Conditional on it, copies and ticks
fail independently with probability $x$, and the read fails if every copy fails throughout it.
The one-tick conditional failure level is $x$ or $x^2$. A one-tick read measures its mean $m$;
a two-tick read measures its second moment. The registers are $m$ and the nonnegative square
root of the difference between that moment and $m^2$, for $0<x<1$ and $c>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan amplifies a trial by independent repetition.
The unreported cohort-wide multiplicity and these two registers are defined here. -/
noncomputable def moments (c x : ℝ) :=
  ((x+c^2*x^2)/(1+c^2),c*x*(1-x)/(1+c^2))

private theorem fiber (c x C X : ℝ) (pc : 0 < c)
    (pC : 0 < C) (px : x ∈ Set.Ioo (0 : ℝ) 1) :
    let m := (moments c x).1; let d := (moments c x).2
    moments C X=moments c x ↔ X=m+C*d ∧ (C=c ∨ c*C*(2*m+(c+C)*d)=1) := by
  intro m d
  have p : 0<d := div_pos (mul_pos (mul_pos pc px.1) (sub_pos.mpr px.2)) (by positivity)
  have hi (a y : ℝ) : (moments a y).1+a*(moments a y).2=y := by dsimp [moments]; field_simp; ring
  have lo (a y : ℝ) : a*(y^2-(moments a y).1)= -(moments a y).2 := by
    dsimp [moments]; field_simp; ring
  have hx : m+c*d=x := hi c x; have lx : c*(x^2-m)= -d := lo c x
  constructor
  · intro obs; have H := hi C X; have L := lo C X; rw [obs] at H L
    change m+C*d=X at H; change C*(X^2-m)= -d at L
    refine ⟨H.symm,?_⟩; by_cases eq : C=c
    · exact Or.inl eq
    · right; apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr eq) p.ne')
      rw [←hx] at lx; rw [←H] at L; linear_combination c*L-C*lx
  · rintro ⟨rfl,h⟩
    rcases h with rfl|cross
    · rw [hx]
    · have equ : C*((m+C*d)^2-m)= -d := by
        apply mul_left_cancel₀ pc.ne'; rw [←hx] at lx; linear_combination C*lx+(C-c)*d*cross
      apply Prod.ext
      · change ((m+C*d)+C^2*(m+C*d)^2)/(1+C^2)=m
        apply (div_eq_iff (by positivity : 1+C^2≠0)).mpr; linear_combination C*equ
      · change C*(m+C*d)*(1-(m+C*d))/(1+C^2)=d
        apply (div_eq_iff (by positivity : 1+C^2≠0)).mpr; linear_combination -equ

/-- **Two different site difficulties exclude the single-site doublet alias.**
At all named sites the reference failure probability is strictly between zero
and one; the two candidate square roots of the prior doublet odds are positive.
For one site the alternate odds and the corresponding site rate must satisfy
the displayed equation, which also suffices. Two distinct reference rates fix
the switch and every site rate. A single strictly interior site really can fit
two different switches, as the rational pair of examples shows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan considers independent copies of randomized
decisions. Joint inference of a hidden multiplicity across sites is proved here. -/
theorem identify {I : Type*} (x X : I → ℝ) (a b : I) (c C : ℝ)
    (pos : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (pc : 0 < c)
    (pC : 0 < C) (sep : x a ≠ x b) :
    (∀ i,let m := (moments c (x i)).1; let d := (moments c (x i)).2
      moments C (X i)=moments c (x i) ↔ X i=m+C*d ∧ (C=c ∨ c*C*(2*m+(c+C)*d)=1)) ∧
    ((∀ i,moments C (X i)=moments c (x i)) ↔ C=c ∧ X=x) ∧
      moments (1/4) (1/3)=moments (9/2) (5/9) := by
  refine ⟨fun i ↦ fiber _ _ _ _ pc pC (pos i),⟨?_,by rintro ⟨rfl,rfl⟩; simp⟩,by norm_num [moments]⟩
  intro same; have fits i := (fiber c (x i) C (X i) pc pC (pos i)).mp (same i)
  have eq : C=c := by
    by_contra ne
    let A := 1+c^2; let B := c*C-c^2; let t := c*C
    have pa : 0<A := by dsimp [A]; positivity
    have pt : 0<t := mul_pos pc pC
    have bound : -A<B := by dsimp [A,B]; nlinarith only [mul_pos pc pC]
    have e i : t*(2*A*x i+B*x i*(1-x i))=A := by
      have z := (fits i).2.resolve_left ne; dsimp [moments] at z
      field_simp at z; dsimp [t,A,B]; linear_combination z
    have div : B*(x a+x b-1)=2*A := by
      apply mul_left_cancel₀ (mul_ne_zero pt.ne' (sub_ne_zero.mpr sep)); linear_combination e b-e a
    have big : 2*A<B := by
      rcases lt_or_ge 0 B with bp|bn
      · nlinarith only [div,mul_pos bp (show 0<2-(x a+x b) by linarith only [(pos a).2,(pos b).2])]
      · nlinarith only [div,bound,pa,mul_nonpos_of_nonpos_of_nonneg
          bn (add_pos (pos a).1 (pos b).1).le]
    have above : 1<x a+x b := by
      exact sub_pos.mp (pos_of_mul_pos_right
        (div ▸ by positivity : 0<B*(x a+x b-1)) (by linarith only [big,pa]))
    have high : 1<t := by dsimp only [A,B,t] at *; nlinarith only [big,sq_nonneg c]
    have extra i : 0<t*B*x i*(1-x i) :=
      mul_pos (mul_pos (mul_pos pt (by linarith only [big,pa])) (pos i).1) (sub_pos.mpr (pos i).2)
    nlinarith only [e a,e b,extra a,extra b,mul_pos (mul_pos pt pa) (sub_pos.mpr above),
      mul_pos pa (sub_pos.mpr high)]
  refine ⟨eq,funext fun i ↦ ?_⟩; subst C; have e := (fits i).1
  dsimp [moments] at e; rw [e]; field_simp; ring

end MathlibExt.Probability.SharedUnloggedDoubletFailureRate
