/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Correlated oracle-error effort allocation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle expectation. The two
independently budgeted channels here may have correlated errors with an unknown correlation up to
a cap.
-/

@[expose] public section
namespace MathlibExt.Probability.CorrelationCapOracleSplit

/-- **Variance of a sum of two noisy stratum estimates at a specified correlation.**
Take positive noise scales $a,b$ and let $z$ be the square root of the positive ratio
of the first effort to the second.
With unit total effort the individual variances are $a^2(1+z^2)/z^2$ and
$b^2(1+z^2)$. The covariance term uses the actual error correlation $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. We split a budget
between two stratum estimates whose errors may be correlated. -/
noncomputable def risk (a b r z : ℝ) := (1+z^2)*(a^2/z^2+b^2+2*r*a*b/z)

private noncomputable def slope (a b r z : ℝ) := b^2*z-a^2/z^3+r*a*b*(1-1/z^2)

private theorem increasing (a b r x y : ℝ) (pa : 0 < a) (pb : 0 < b) (pr : 0 ≤ r)
    (px : 0 < x) (xy : x ≤ y) : slope a b r x ≤ slope a b r y := by
  have py := px.trans_le xy
  have u := div_le_div_of_nonneg_left (sq_nonneg a) (pow_pos px 3) (pow_le_pow_left₀ px.le xy 3)
  have v := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (pow_pos px 2)
      (pow_le_pow_left₀ px.le xy 2)
  dsimp [slope]
  nlinarith only [u,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr xy),mul_nonneg (mul_nonneg
      (mul_nonneg pr pa.le) pb.le) (sub_nonneg.mpr v)]

/-- **The optimal split reveals the correlation cap when the first noise scale is larger.**
Assume $a>b>0$. At every positive square-root effort ratio the largest risk
for correlations from zero to a cap in $[0,1]$ is attained at the cap.
For every cap there is a unique optimal positive ratio. It is greater than
one, satisfies the displayed quartic, and yields the stated inverse for the
cap. The optimal ratio strictly decreases as the cap increases. No knowledge
of the realized correlation is needed to choose that robust split.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers a sampled oracle mean. The dependence
of the best two-channel allocation on a bounded error correlation is derived here. -/
theorem frontier (a b : ℝ) (order : 0 < b ∧ b < a) :
    let opt := fun r z ↦ 0<z ∧ ∀ y>0,risk a b r z≤risk a b r y
    (∀ r∈Set.Icc (0:ℝ) 1,∀ s∈Set.Icc (0:ℝ) r,∀ z>0,risk a b s z≤risk a b r z) ∧
    (∀ r∈Set.Icc (0:ℝ) 1,∃ z>1,(∀ y,opt r y ↔ y=z) ∧
      b^2*z^4+r*a*b*(z^3-z)=a^2 ∧ r=(a^2-b^2*z^4)/(a*b*(z^3-z))) ∧
    ∀ r∈Set.Icc (0:ℝ) 1,∀ R∈Set.Icc (0:ℝ) 1,r<R → ∀ x y,opt r x → opt R y → y<x := by
  intro opt; have pa := order.1.trans order.2; have pb := order.1
  have main (r : ℝ) (pr : 0≤r) : ∃ z>1,(∀ y,opt r y ↔ y=z) ∧ slope a b r z=0 := by
    let f := fun z : ℝ ↦ b^2*z^4+r*a*b*(z^3-z)-a^2
    have cont : Continuous f := by dsimp [f]; fun_prop
    let H := a/b; have ph : 1<H := (one_lt_div pb).mpr order.2
    have bh : b*H=a := by dsimp [H]; field_simp
    have neg : f 1<0 := by dsimp [f]; nlinarith only [mul_pos (sub_pos.mpr order.2) (add_pos pa pb)]
    have pos : 0≤f H := by
      dsimp [f]; rw [←bh]
      have h : 0≤H^2-1 := by nlinarith only [mul_pos (sub_pos.mpr ph) (by linarith : 0<H+1)]
      nlinarith only [mul_nonneg (sq_nonneg (b*H)) h,mul_nonneg (mul_nonneg (mul_nonneg pr
          (sq_nonneg b)) (sq_nonneg H)) h]
    obtain ⟨z,hz,zero⟩ := intermediate_value_Icc (f:=f) ph.le cont.continuousOn (show 0∈Set.Icc
        (f 1) (f H) from ⟨neg.le,pos⟩)
    have big : 1<z := lt_of_le_of_ne hz.1 (fun e ↦ neg.ne (e ▸ zero))
    have pz : 0<z := zero_lt_one.trans big
    have stat : slope a b r z=0 := by
      dsimp [slope]
      field_simp [pz.ne']
      dsimp [f] at zero
      linear_combination zero
    have strict y (py : 0<y) (ne : y≠z) : risk a b r z<risk a b r y := by
      have exp : risk a b r y-risk a b r z-2*(y-z)*slope a b r z=
          (y-z)^2*(b^2+a^2*(2*y+z)/(y^2*z^3)+2*r*a*b/(y*z^2)) := by
        dsimp [risk,slope]; field_simp [py.ne',pz.ne']; ring
      rw [stat,mul_zero,sub_zero] at exp
      exact sub_pos.mp (exp ▸ mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity))
    refine ⟨z,big,fun y ↦ ⟨?_,?_⟩,stat⟩
    · rintro ⟨py,h⟩; by_contra ne; exact (strict y py ne).not_ge (h z pz)
    · intro eq; subst y; refine ⟨pz,fun y py ↦ ?_⟩; by_cases e : y=z
      · rw [e]
      · exact (strict y py e).le
  refine ⟨?_,?_,?_⟩
  · intro r _ s hs z pz; dsimp [risk]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl; apply div_le_div_of_nonneg_right _ pz.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        hs.2 (by norm_num)) pa.le) pb.le
  · intro r hr; obtain ⟨z,big,fit,stat⟩ := main r hr.1
    have pz := zero_lt_one.trans big; have cube : 0<z^3-z := by
      nlinarith only [mul_pos (mul_pos pz (sub_pos.mpr big)) (add_pos pz zero_lt_one)]
    dsimp [slope] at stat; field_simp [pz.ne'] at stat
    refine ⟨z,big,fit,by linear_combination stat,?_⟩
    apply (eq_div_iff (mul_pos (mul_pos pa pb) cube).ne').mpr; linear_combination stat
  · intro r hr R hR diff x y ox oy
    obtain ⟨z,large,p,s⟩ := main r hr.1; obtain ⟨Z,Large,P,S⟩ := main R hR.1
    rw [(p x).mp ox,(P y).mp oy]; by_contra! le
    have pz := zero_lt_one.trans large; have mon := increasing a b R z Z pa pb hR.1 pz le
    have one : 1<(z:ℝ)^2 := by nlinarith only [mul_pos (sub_pos.mpr large) (add_pos pz zero_lt_one)]
    have delta := mul_pos (mul_pos (mul_pos (sub_pos.mpr diff) pa) pb) (sub_pos.mpr
        ((div_lt_one (sq_pos_of_pos pz)).mpr one))
    dsimp only [slope] at s S mon; linarith only [s,S,mon,delta]

end MathlibExt.Probability.CorrelationCapOracleSplit
