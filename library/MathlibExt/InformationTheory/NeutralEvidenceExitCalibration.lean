/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace InformationTheory
open Real

private theorem part (a z den d h u : ℝ) (dn : d ≠ 0) (hn : h ≠ 0) (nz : den ≠ 0)
    (val : u * h = a * z) : (a ^ 2 / d) * (d * z ^ 2 / (den * h ^ 2)) = den⁻¹ * u ^ 2 := by
  calc _ = (a*z)^2/(den*h^2) := by field_simp
       _ = _ := by rw [←val,mul_pow]; field_simp

/-- **Calibrating a two-vote lead from the exit verdict and duration.**
Start at a tie. Ticks are independent and identically distributed with probabilities $a>0$,
$b>0$ and $1-a-b\ge0$ for positive, negative and neutral evidence. Stop when either side leads
by two. At a tie, opposing successive nonneutral votes return the score to a tie; matching
votes decide the verdict. The positive
verdict has probability $p=a^2/(a^2+b^2)$ and its defective time generating function is $p$
times the full time generating function. The mean exit time $M$ is $2(a+b)/(a^2+b^2)$.
Together $p$ and $M$ identify both per-tick probabilities, including the neutral rate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (Bernoulli observations).
Proved here: the stopped evidence transforms and inversion from two exit summaries.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem neutral_evidence_exit_calibration (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (norm : a + b ≤ 1) :
    let c := 1-a-b; let d := a^2+b^2; let p := a^2/d; let M := 2*(a+b)/d
    let F := fun z : ℝ => d*z^2/((1-c*z)^2-2*a*b*z^2)
    (∀ z∈Set.Icc (0:ℝ) 1,let u := a*z/(1-c*z); let v := b*z/(1-c*z)
      HasSum (fun n : ℕ => c^n*a*z^(n+1)) u ∧
      HasSum (fun n : ℕ => (2*u*v)^n*u^2) (p*F z) ∧
      HasSum (fun n : ℕ => (2*u*v)^n*v^2) ((1-p)*F z)) ∧
      F 1=1 ∧ HasSum (fun n : ℕ => (2*a*b/(a+b)^2)^n*(2/(a+b))) M ∧
      a=2*sqrt p*(sqrt p+sqrt (1-p))/M ∧ b=2*sqrt (1-p)*(sqrt p+sqrt (1-p))/M := by
  intro c d p M F
  have dp : 0<d := add_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have tot := add_pos ha hb; have cn : 0≤c := by dsimp only [c]; linarith
  have one : 1-c=a+b := by dsimp only [c]; ring
  have den : (1-c*1)^2-2*a*b*1^2=d := by rw [mul_one,one]; dsimp only [d]; ring
  have cp : 1-p=b^2/d := by dsimp only [p,d]; field_simp; ring
  refine ⟨?_,by dsimp only [F]; rw [den]; simp [dp.ne'],?_,?_⟩
  · intro z hz u v; have cut : 0<1-c*z := by linarith only [one,tot,mul_le_of_le_one_right cn hz.2]
    have uv : u+v≤1 := by
      dsimp only [u,v]; rw [←add_div,div_le_one cut]; dsimp [c]; nlinarith only [hz.2]
    have up : 0≤u := div_nonneg (mul_nonneg ha.le hz.1) cut.le
    have vp : 0≤v := div_nonneg (mul_nonneg hb.le hz.1) cut.le
    have prod := mul_nonneg (sub_nonneg.mpr uv) (by linarith : 0≤1+u+v)
    have small : 2*u*v<1 := by nlinarith only [sq_nonneg (u-v),prod]
    have uq : u*(1-c*z)=a*z := div_mul_cancel₀ _ cut.ne'
    have vq : v*(1-c*z)=b*z := div_mul_cancel₀ _ cut.ne'
    have e : (1-2*u*v)*(1-c*z)^2=(1-c*z)^2-2*a*b*z^2 := by
      calc _ = (1-c*z)^2-2*(u*(1-c*z))*(v*(1-c*z)) := by ring
           _ = _ := by rw [uq,vq]; ring
    have nz := (sub_pos.mpr small).ne'
    have gs := hasSum_geometric_of_lt_one (show 0≤2*u*v by positivity) small
    refine ⟨?_,?_,?_⟩
    · have clock := hasSum_geometric_of_lt_one (mul_nonneg cn hz.1) (by linarith only [cut])
      convert clock.mul_right (a*z) using 1
      · funext n; rw [mul_pow,pow_succ]; ring
      · dsimp only [u]; ring
    · convert gs.mul_right (u^2) using 1
      dsimp only [p,F]; rw [←e]; exact part a z _ d _ u dp.ne' cut.ne' nz uq
    · convert gs.mul_right (v^2) using 1
      rw [cp]; dsimp only [F]; rw [←e]; exact part b z _ d _ v dp.ne' cut.ne' nz vq
  · have prob : 2*a*b/(a+b)^2<1 := (div_lt_one (sq_pos_of_pos tot)).mpr (by
      nlinarith only [sq_pos_of_pos ha,sq_pos_of_pos hb])
    have gs := (hasSum_geometric_of_lt_one (by positivity) prob).mul_right (2/(a+b))
    convert gs using 1
    have id : 1-2*a*b/(a+b)^2=d/(a+b)^2 := by dsimp only [d]; field_simp; ring
    rw [id]; dsimp only [M]; field_simp [dp.ne',tot.ne']
  · have root := sq_sqrt dp.le; have rp := sqrt_pos.mpr dp
    have A : sqrt p=a/sqrt d := by dsimp only [p]; rw [sqrt_div (sq_nonneg _),sqrt_sq ha.le]
    have B : sqrt (1-p)=b/sqrt d := by rw [cp,sqrt_div (sq_nonneg _),sqrt_sq hb.le]
    rw [A,B]; dsimp only [M]
    constructor <;> field_simp [rp.ne',dp.ne',tot.ne'] <;> nlinarith only [root]

end InformationTheory
