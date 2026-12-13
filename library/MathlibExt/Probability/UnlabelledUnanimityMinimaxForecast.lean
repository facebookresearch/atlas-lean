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
# Forecasting from unanimity without a panel size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats independent decisions. The size-blind
ternary observation and worst-mean forecasting problem are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnlabelledUnanimityMinimaxForecast
open Set

/-- **Squared error when only unanimous positive, mixed and unanimous negative are reported.**
For a panel of $n\ge 1$ independent signs with common mean $m$ in $[-1,1]$, use real
predictions $u,z,v$ respectively after the three reports. The scorer never
reveals how many signs were positive in a mixed report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent repetitions to reduce error.
Here the objective is predicting the mean from a coarsened report. -/
noncomputable def risk (n : ℕ) (m u z v : ℝ) :=
  let p := ((1+m)/2)^n; let q := ((1-m)/2)^n
  p*(u-m)^2+(1-p-q)*(z-m)^2+q*(v-m)^2

private noncomputable def B (a : ℝ) := 1-3*a/2+3*a^2/4

/-- **A balanced pair and a biased triple jointly price the hidden panel size.**
The panel size can be two or three, the common sign mean is anywhere in
$[-1,1]$, and one real-valued rule must serve both sizes. There is a magnitude
$a$ between $0.62$ and $0.64$ whose symmetric predictions $a,0,-a$ have worst
squared error $a^2/2$. No other triple of real predictions meets that bound.
It is attained with a balanced pair and with a strictly biased triple. The
bias of the latter is given below without an optimization over panel means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats a randomized test independently. Here
the estimator cannot see either the panel size or the counts within a mixed panel. -/
theorem minimax : ∃ a∈Icc (31/50:ℝ) (16/25),
    (1-3*a/2+3*a^2/4)^2=a^3/2 ∧
    let m := Real.sqrt ((1-3*a/2+3*a^2/4)/a)
    m∈Ioo (0:ℝ) 1 ∧ risk 2 0 a 0 (-a)=a^2/2 ∧ risk 3 m a 0 (-a)=a^2/2 ∧
    ∀ u z v : ℝ,(∀ n : ℕ,n=2 ∨ n=3 → ∀ s∈Icc (-1:ℝ) 1,risk n s u z v≤a^2/2) ↔
      u=a ∧ z=0 ∧ v= -a := by
  let f := fun a : ℝ ↦ (B a)^2-a^3/2
  have cf : Continuous f := by dsimp [f,B]; fun_prop
  have iv := intermediate_value_Icc' (f:=f) (show (31/50:ℝ)≤16/25 by norm_num) cf.continuousOn
  obtain ⟨a,ha,zero⟩ := iv (show (0:ℝ)∈Icc (f (16/25)) (f (31/50)) by norm_num [f,B])
  have pa : 0<a := by linarith [ha.1]
  have eq : (B a)^2=a^3/2 := sub_eq_zero.mp zero
  let x := B a/a; have ax : a*x=B a := by dsimp [x]; field_simp
  have lo : 13/25≤x := by
    apply (le_div_iff₀ pa).mpr
    dsimp [B]
    nlinarith only [ha.2,sq_nonneg (a-16/25)]
  have hi : x≤59/100 := by
    apply (div_le_iff₀ pa).mpr; dsimp [B]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.1) (sub_nonpos.mpr ha.2),ha.1]
  have px : 0≤x := by linarith
  let m := Real.sqrt x
  have mm : m^2=x := Real.sq_sqrt px
  have pm : 0<m := Real.sqrt_pos.mpr (by linarith); have small : m<1 := by nlinarith only [mm,hi,pm]
  have bind : a*x^2=a^2/2 := by apply mul_left_cancel₀ pa.ne'; linear_combination eq+(a*x+B a)*ax
  have pair (m d : ℝ) : risk 2 m d 0 (-d)=d^2/2+(d^2/2-2*d+1)*m^2 := by unfold risk; ring
  have triple (m d : ℝ) : risk 3 m d 0 (-d)=d^2/4+B d*m^2-d*m^4/2 := by unfold risk B; ring
  have cost (s : ℝ) : risk 3 s a 0 (-a)=a^2/2-a*(s^2-x)^2/2 := by
    rw [triple]; linear_combination -(s^2)*ax+bind/2
  refine ⟨a,ha,eq,⟨pm,small⟩,?_,?_,?_⟩
  · rw [pair]; ring
  · change risk 3 m a 0 (-a)=a^2/2; rw [cost,mm]; ring
  intro u z v; constructor
  · intro ok; let d := (u-v)/2; let b := (u+v)/2
    have ueq : u=b+d := by dsimp [b,d]; ring
    have veq : v=b-d := by dsimp [b,d]; ring
    have p := ok 2 (Or.inl rfl) 0 (by norm_num); rw [ueq,veq] at p; dsimp [risk] at p
    have cap : d^2+b^2+z^2≤a^2 := by linarith only [p]
    have da : d≤a := by nlinarith only [cap,sq_nonneg b,sq_nonneg z,sq_nonneg (d-a),pa]
    have atp := ok 3 (Or.inr rfl) m ⟨by linarith,small.le⟩
    have atm := ok 3 (Or.inr rfl) (-m) ⟨by linarith,by linarith⟩
    have avg : risk 3 m d 0 (-d)≤(risk 3 m u z v+risk 3 (-m) u z v)/2 := by
      rw [ueq,veq]; unfold risk
      have bz := mul_nonneg (sq_nonneg b) (sq_nonneg m)
      have zz := mul_nonneg (sq_nonneg z) (show 0≤1-m^2 by nlinarith only [mm,hi])
      linarith only [sq_nonneg b,bz,zz]
    have strict : a*(1+3*x)<x*(3+x) := by
      have lhs := mul_le_mul ha.2 (show 1+3*x≤1+3*(59/100:ℝ) by linarith) (by linarith :
          0≤1+3*x) (by norm_num : 0≤(16/25:ℝ))
      have rhs := mul_le_mul lo (show 3+13/25≤3+x by linarith) (by norm_num : (0:ℝ)≤3+13/25) px
      linarith only [lhs,rhs]
    have de : d=a := by
      by_contra ne; have neg := lt_of_le_of_ne da ne
      have big := mul_pos (sub_pos.mpr neg) (sub_pos.mpr strict)
      have bonus := mul_nonneg (sq_nonneg (a-d)) (show 0≤1+3*x by linarith)
      have h : a^2/2=risk 3 m a 0 (-a) := by rw [cost,mm]; ring
      have sub : risk 3 m d 0 (-d)≤risk 3 m a 0 (-a) := by linarith only [h,avg,atp,atm]
      rw [triple,triple,show m^4=(m^2)^2 by ring,mm] at sub; dsimp [B] at sub
      linarith only [sub,big,bonus]
    rw [de] at cap ueq veq; have B0 : b=0 := by nlinarith only [cap,sq_nonneg z,sq_nonneg b]
    have z0 : z=0 := by nlinarith only [cap,sq_nonneg b,sq_nonneg z]
    exact ⟨by linarith only [ueq,B0],z0,by linarith only [veq,B0]⟩
  · rintro ⟨rfl,rfl,rfl⟩ n (rfl|rfl) s _
    · rw [pair]; have neg : u^2/2-2*u+1≤0 := by
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.1) (sub_nonpos.mpr
            ha.2),ha.1]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg s)]
    · rw [cost]; nlinarith only [mul_nonneg pa.le (sq_nonneg (s^2-x))]

end MathlibExt.Probability.UnlabelledUnanimityMinimaxForecast
