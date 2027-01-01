/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory Set

private noncomputable def kernel (a b : ℕ) (x : ℝ) := x^a*(1-x)^b
private noncomputable def moment (a b : ℕ) : ℝ := ∫ x in (0:ℝ)..1,kernel a b x

private theorem moment_pos (a b : ℕ) : 0<moment a b := by
  apply intervalIntegral.integral_pos (by norm_num) (by fun_prop [kernel])
  · intro x hx; exact mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  · exact ⟨1/2,by constructor <;> norm_num,by norm_num [kernel]⟩

private theorem moment_next (a b : ℕ) : ((a:ℝ)+b+2)*moment (a+1) b=((a:ℝ)+1)*moment a b := by
  let f := fun x : ℝ => x^(a+1)*(1-x)^(b+1)
  let h := fun x : ℝ => ((a:ℝ)+1)*kernel a b x-((a:ℝ)+b+2)*kernel (a+1) b x
  have der x : HasDerivAt f (h x) x := by
    have e := ((hasDerivAt_id x).pow (a+1)).mul (((hasDerivAt_id x).const_sub 1).pow (b+1))
    convert e using 1 <;> first | rfl |
      dsimp [f,h,kernel]; push_cast; simp only [pow_succ]; ring
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun x _ => der x)
    (by apply Continuous.intervalIntegrable; dsimp [h,kernel]; fun_prop)
  dsimp only [h] at int; rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at int
  · simpa [moment,f] using sub_eq_zero.mp (show _=0 by simpa [f] using int) |>.symm
  all_goals apply Continuous.intervalIntegrable; fun_prop [kernel]

/-- **Minimax shrinkage for a bottom-rank cardinality reading.**
Take the $(k+3)$rd smallest, denoted by $U$, of $N=k+b+3$ independent hash readings with the
continuous uniform law on $(0,1)$.
For the estimator $c/U$ of $N$, its relative squared risk uses the order-statistic density
proportional to $u^{k+2}(1-u)^b$. The risk below is its normalized integral after canceling
the inverse powers. Over all admissible cardinalities, the unique minimax multiplier is
$k+1$, not the unbiased $k+2$. The worst relative risk is $1/(k+2)$ and the finite-size
gap to the worst risk is explicit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178 (order statistics).
Proved here: relative-risk evaluation and the minimax multiplier for reciprocal readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bottom_rank_size_shrinkage (k : ℕ) :
    let N := fun b : ℕ => (k:ℝ)+b+3
    let J := fun (j b : ℕ) => ∫ u in (0:ℝ)..1,u^j*(1-u)^b
    let risk := fun (b : ℕ) (c : ℝ) =>
      (∫ u in (0:ℝ)..1,u^k*(1-u)^b*(c-N b*u)^2)/((N b)^2*J (k+2) b)
    let W := fun c : ℝ => 1/((k:ℝ)+2)+(c-(k+1))^2/(((k:ℝ)+1)*(k+2))
    (∀ b : ℕ,J (k+1) b/J (k+2) b=N b/(k+2)) ∧
      (∀ b c,risk b c=W c-c^2/(((k:ℝ)+1)*(k+2)*N b)) ∧
      (∀ c,IsLUB (Set.range (fun b => risk b c)) (W c)) ∧
      (∀ c,1/((k:ℝ)+2)≤W c ∧ (W c=1/((k:ℝ)+2) ↔ c=k+1)) := by
  intro N J risk W
  have np b : 0<N b := by dsimp [N]; positivity
  have step b := moment_next k b
  have step' b := moment_next (k+1) b
  change ∀ b,((k:ℝ)+b+2)*J (k+1) b=((k:ℝ)+1)*J k b at step
  have eq b : N b*J (k+2) b=((k:ℝ)+2)*J (k+1) b := by
    have e := step' b; push_cast at e; change _*moment (k+2) b=_ at e
    change ((k:ℝ)+b+3)*moment (k+2) b=((k:ℝ)+2)*moment (k+1) b
    linarith only [e]
  have ratio b : J (k+1) b/J (k+2) b=N b/(k+2) := by
    have pos : 0<J (k+2) b := moment_pos _ _
    apply (div_eq_div_iff pos.ne' (show (k:ℝ)+2≠0 by positivity)).mpr; linarith only [eq b]
  have id (b : ℕ) (c : ℝ) : risk b c=W c-c^2/(((k:ℝ)+1)*(k+2)*N b) := by
    have pt u : u^k*(1-u)^b*(c-N b*u)^2=c^2*kernel k b u-
        (2*c*N b)*kernel (k+1) b u+(N b)^2*kernel (k+2) b u := by simp only [kernel,pow_succ]; ring
    have ik j : IntervalIntegrable (kernel j b) volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop [kernel]
    dsimp only [risk]; simp_rw [pt]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · change (c^2*J k b-2*c*N b*J (k+1) b+(N b)^2*J (k+2) b)/_= _
      have pos : 0<J (k+2) b := moment_pos _ _
      have u : J (k+1) b=N b*J (k+2) b/((k:ℝ)+2) := by
        apply (eq_div_iff (by positivity : (k:ℝ)+2≠0)).mpr; linarith only [eq b]
      have z : J k b=(N b-1)*J (k+1) b/((k:ℝ)+1) := by
        apply (eq_div_iff (by positivity : (k:ℝ)+1≠0)).mpr; dsimp only [N]; linarith only [step b]
      rw [z,u]; dsimp only [W]; field_simp [pos.ne',(np b).ne']; ring
    · exact (ik _).const_mul _
    · exact (ik _).const_mul _
    · exact ((ik _).const_mul _).sub ((ik _).const_mul _)
    · exact (ik _).const_mul _
  refine ⟨ratio,id,?_,?_⟩
  · intro c; let D := ((k:ℝ)+1)*(k+2); have pos : 0<D := by dsimp [D]; positivity
    refine ⟨?_,?_⟩
    · rintro _ ⟨b,rfl⟩; change risk b c≤W c; rw [id]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_pos pos (np b)).le)
    · intro y hy; by_contra! small; have d := sub_pos.mpr small
      obtain ⟨b,hb⟩ := exists_nat_gt (c^2/(D*(W c-y)))
      have lt : c^2/(D*N b)<W c-y := by
        apply (div_lt_iff₀ (mul_pos pos (np b))).mpr
        have e := (div_lt_iff₀ (mul_pos pos d)).mp hb
        have f := mul_pos (mul_pos pos d) (show 0<(k:ℝ)+3 by positivity)
        dsimp only [N]; linarith only [e,f]
      have cap := hy (Set.mem_range_self b); change risk b c≤y at cap
      rw [id] at cap; change W c-c^2/(D*N b)≤y at cap; linarith
  · intro c; dsimp only [W]; have den : 0<((k:ℝ)+1)*(k+2) := by positivity
    refine ⟨le_add_of_nonneg_right (div_nonneg (sq_nonneg _) den.le),?_⟩
    rw [add_eq_left,div_eq_zero_iff,or_iff_left den.ne',sq_eq_zero_iff,sub_eq_zero]

end InformationTheory
