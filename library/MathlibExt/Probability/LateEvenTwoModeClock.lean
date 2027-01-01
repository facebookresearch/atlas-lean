/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Idle tickets in a two-mode walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, p. 40. Vadhan describes contraction using walk eigenmodes. The clock here is designed to
annihilate two specified modes rather than bound all modes by one gap.
-/

@[expose] public section
namespace MathlibExt.Probability.LateEvenTwoModeClock
open Finset Filter

private noncomputable def idleWeight (u : ℝ) (m : ℕ) := u^(m+2)*∑ i∈range m,u^i
private noncomputable def tickWeight (u : ℝ) (m : ℕ) := u^m*∑ i∈range (m+1),u^i

/-- **Idle probability of a clock using ages zero, one, and a final even age.**
Write the final age as $2k+2=m+1$. The unnormalized weights of zero and one
are $u^{m+2}\sum_{j<m}u^j$ and $u^m\sum_{j\le m}u^j$; the last weight is one.
The clock averages away the two walk modes with eigenvalues $-u,-u^2$ for
$0<u<1$. The expression at one is the limiting choice, not an assertion
that two distinct modes are present there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, p. 40. Vadhan measures contraction through walk eigenvalues. These clock weights target
exactly two negative modes while permitting a positive probability of not moving. -/
noncomputable def idle (u : ℝ) (k : ℕ) :=
  let m := 2*k+1; let a := u^(m+2)*∑ i∈range m,u^i
  let b := u^m*∑ i∈range (m+1),u^i
  a/(1+a+b)

/-- **An even stopping age beating every early candidate can be arbitrarily late.**
At each $0<u<1$ and every $k$, exactly one normalized law on the three named
ages kills both modes, and its idle mass is the displayed one. At fixed $u$
these idle masses tend to zero as the even age diverges. Yet for every cutoff
index $N$ there is one interior $u$ at which the next age, $2N+4$, has greater
idle probability than every menu ending at $2k+2$ with $k\le N$. This is a
comparison among the indicated three-point clocks, not among general laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, p. 40. Vadhan studies the spectral gap of a walk. The clock support comparison concerns
exact annihilation and maximizing the mass retained at time zero. -/
theorem late : (∀ u∈Set.Ioo (0:ℝ) 1,∀ k : ℕ,let m := 2*k+1
    ∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0<c ∧ a=idle u k ∧
      ∀ x y z : ℝ,(x+y+z=1 ∧ x-u*y+u^(m+1)*z=0 ∧ x-u^2*y+(u^2)^(m+1)*z=0) ↔
      x=a ∧ y=b ∧ z=c) ∧
    (∀ u∈Set.Ioo (0:ℝ) 1,Tendsto (idle u) atTop (nhds 0)) ∧
    ∀ N : ℕ,∃ u∈Set.Ioo (0:ℝ) 1,∀ k≤N,idle u k < idle u (N+1) := by
  have nonneg (u : ℝ) (hu : 0≤u) (m : ℕ) : 0 ≤ idleWeight u m ∧ 0≤tickWeight u m := by
    unfold idleWeight tickWeight; constructor <;> positivity
  refine ⟨?_,?_,?_⟩
  · intro u hu k m; let A := idleWeight u m; let B := tickWeight u m; let D := 1+A+B
    have nn := nonneg u hu.1.le m
    change 0≤A ∧ 0≤B at nn
    have pd : 0<D := by
      dsimp [D]
      linarith only [nn.1,nn.2]
    have s : (∑ i∈range (m+1),u^i)=1+u*(∑ i∈range m,u^i) := by
      rw [sum_range_succ']
      simp [pow_succ',mul_sum,add_comm]
    have eq1 : A-u*B+u^(m+1)=0 := by dsimp [A,B,idleWeight,tickWeight]; rw [s]; ring
    have eq2 : A-u^2*B+(u^2)^(m+1)=0 := by
      have g := geom_sum_mul u (m+1); rw [←pow_mul] ; dsimp [A,B,idleWeight,tickWeight] at *
      linear_combination eq1-u^(m+1)*g
    refine ⟨A/D,B/D,1/D,div_nonneg nn.1 pd.le,div_nonneg nn.2 pd.le,one_div_pos.mpr pd,rfl,?_⟩
    intro x y z; constructor
    · rintro ⟨tot,f,g⟩
      have Y : y=B*z := by
        apply mul_left_cancel₀ (mul_pos hu.1 (sub_pos.mpr hu.2)).ne'
        linear_combination g-f-z*(eq2-eq1)
      have X : x=A*z := by linear_combination f-z*eq1+u*Y
      have Z : z=1/D := (eq_div_iff pd.ne').mpr (by dsimp [D]; linear_combination tot-X-Y)
      exact ⟨by rw [X,Z]; ring,by rw [Y,Z]; ring,Z⟩
    · rintro ⟨rfl,rfl,rfl⟩; refine ⟨?_,?_,?_⟩ <;> field_simp [pd.ne']
      · dsimp [D]; ring
      · linear_combination eq1
      · linear_combination eq2
  · intro u hu; let H := 1-u; have ph : 0<H := sub_pos.mpr hu.2
    have upper (k : ℕ) : idle u k≤u^k/H := by
      let m := 2*k+1
      have nn := nonneg u hu.1.le m
      let A := idleWeight u m
      let B := tickWeight u m
      change A/(1+A+B)≤_; change 0≤A ∧ 0≤B at nn
      have pd : 0<1+A+B := by linarith only [nn.1,nn.2]
      have sq : A≤A*(1+A+B) := by nlinarith only [sq_nonneg A,mul_nonneg nn.1 nn.2]
      apply le_trans ((div_le_iff₀ pd).mpr sq)
      apply (le_div_iff₀ ph).mpr
      have g := geom_sum_mul u m
      have bound : (∑ i∈range m,u^i)*H≤1 := by
        dsimp [H]
        linarith only [g,pow_nonneg hu.1.le m]
      have le : u^(m+2)≤u^k := pow_le_pow_of_le_one hu.1.le hu.2.le (by dsimp [m]; omega)
      dsimp [A,idleWeight]
      nlinarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg hu.1.le (m+2)),le]
    have low (k : ℕ) : 0 ≤ idle u k := by
      have nn := nonneg u hu.1.le (2*k+1)
      change 0 ≤ idleWeight u (2*k+1)/(1+idleWeight u (2*k+1)+tickWeight u (2*k+1))
      exact div_nonneg nn.1 (by linarith only [nn.1,nn.2])
    apply squeeze_zero low upper
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu.1.le hu.2).div_const H
  · intro N; have atOne k : idle 1 k=(2*(k:ℝ)+1)/(4*(k:ℝ)+4) := by
      simp [idle]; ring
    have continuous (k : ℕ) : ContinuousAt (fun u ↦ idle u k) 1 := by
      let m := 2*k+1
      have geom (n : ℕ) : Continuous (fun u : ℝ ↦ ∑ i∈range n,u^i) := by
        induction n with
        | zero => simpa only [range_zero,sum_empty] using
            (continuous_const : Continuous (fun _ : ℝ ↦ (0:ℝ)))
        | succ n ih => simp only [sum_range_succ]; exact ih.add (continuous_id.pow n)
      have ac := (continuous_id.pow (m+2)).mul (geom m)
      have bc := (continuous_id.pow m).mul (geom (m+1))
      apply ac.continuousAt.div ((continuous_const.add ac).add bc).continuousAt
      change 1+idleWeight 1 m+tickWeight 1 m≠0
      have nn := nonneg 1 zero_le_one m; linarith only [nn.1,nn.2]
    have near : ∀ᶠ u in nhds (1:ℝ),∀ k∈range (N+1),idle u k < idle u (N+1) := by
      apply (range (N+1)).finite_toSet.eventually_all.mpr; intro k hk
      apply (continuous k).eventually_lt (continuous (N+1)); rw [atOne,atOne]; push_cast
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have le : (k:ℝ)≤N := by exact_mod_cast (show k≤N by simpa using hk)
      nlinarith only [le]
    obtain ⟨e,pe,h⟩ := Metric.eventually_nhds_iff.mp near
    let d := min (e/2) (1/2); have pd : 0<d := lt_min (by linarith) (by norm_num)
    have d1 := min_le_right (e/2) (1/2:ℝ); have de := min_le_left (e/2) (1/2:ℝ)
    refine ⟨1-d,⟨by dsimp [d]; linarith only [d1],by linarith only [pd]⟩,?_⟩
    intro k hk; apply h _ k (mem_range.mpr (by omega))
    rw [Real.dist_eq,abs_of_nonpos (by linarith only [pd])]
    change -((1-d)-1)<e; linarith only [de,pe,show d=min (e/2) (1/2) by rfl]

end MathlibExt.Probability.LateEvenTwoModeClock
