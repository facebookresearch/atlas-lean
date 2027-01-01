/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory Polynomial Finset Filter
open scoped BigOperators

/-- **A monic interval rule is determined by its truncated moment constraints.** For an atomless
real measure consider the indicator that a monic degree-$d$ polynomial is negative, and assume that
this indicator itself has integrable weighted moments up to order $d$. Among $[0,1]$-valued rules
with the same moments of orders below $d$ and integrable weighted moments up to $d$, it uniquely
minimizes the moment of order $d$, up to null sets. Thus two such indicators of the same degree,
both with these integrable moments, agree almost everywhere if their moments agree through order
$d-1$. For $2k$ distinct sorted endpoints the negative region of their monic root product consists
of the $k$ intervening alternate intervals; endpoint conventions do not affect Gaussian moments.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 11.50, p. 345, treats Gaussian sets made of finitely many
separated intervals. The identifying moments and extremal characterization are proved here. -/
theorem gaussian_interval_moment_identification (μ : Measure ℝ) [NullSingletonClass μ] (d : ℕ) :
    let rule := fun (P : ℝ[X]) x => if P.eval x<0 then (1:ℝ) else 0
    let mom := fun (f : ℝ → ℝ) (j : ℕ) => ∫ x, x^j*f x ∂μ
    let ok := fun f : ℝ → ℝ => (∀ᵐ x ∂μ,f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ j≤d,Integrable (fun x => x^j*f x) μ
    let agree := fun f g => ∀ j<d,mom f j=mom g j
    (∀ P : ℝ[X], P.Monic → P.natDegree=d → ok (rule P) →
      ∀ f,ok f → agree f (rule P) → mom (rule P) d≤mom f d ∧
        (mom (rule P) d=mom f d ↔ f=ᵐ[μ] rule P)) ∧
      ∀ P Q : ℝ[X], P.Monic → Q.Monic → P.natDegree=d → Q.natDegree=d →
        ok (rule P) → ok (rule Q) → agree (rule P) (rule Q) → rule P=ᵐ[μ] rule Q := by
  classical
  intro rule mom ok agree
  have opt (P : ℝ[X]) (mon : P.Monic) (deg : P.natDegree=d) (pr : ok (rule P))
      f (hf : ok f) (same : agree f (rule P)) : mom (rule P) d≤mom f d ∧
        (mom (rule P) d=mom f d ↔ f=ᵐ[μ] rule P) := by
    let a := rule P
    let g := fun x => P.eval x*(f x-a x)
    have nn : ∀ᵐ x ∂μ, 0≤g x := by
      filter_upwards [hf.1] with x h; dsimp only [g,a,rule]; split_ifs with e
      · exact mul_nonneg_of_nonpos_of_nonpos e.le (sub_nonpos.mpr h.2)
      · exact mul_nonneg (not_lt.mp e) (sub_nonneg.mpr h.1)
    have expand (x : ℝ) : g x=∑ j∈range (d+1), P.coeff j*(x^j*f x-x^j*a x) := by
      dsimp only [g]; rw [P.eval_eq_sum_range' (n := d+1) (by omega) x,sum_mul]
      apply sum_congr rfl; intro j _; ring
    have int j (hj : j∈range (d+1)) : Integrable (fun x => P.coeff j*(x^j*f x-x^j*a x)) μ :=
      ((hf.2 j (Nat.le_of_lt_succ (mem_range.mp hj))).sub (pr.2 j
        (Nat.le_of_lt_succ (mem_range.mp hj)))).const_mul _
    have ig : Integrable g μ :=
      (integrable_finsetSum _ int).congr (Eventually.of_forall fun x => (expand x).symm)
    have val : (∫ x,g x ∂μ)=mom f d-mom a d := by
      simp_rw [expand]; rw [integral_finsetSum _ int]; have term j (hj : j<d+1) :
          (∫ x,P.coeff j*(x^j*f x-x^j*a x) ∂μ)=P.coeff j*(mom f j-mom a j) := by
        rw [integral_const_mul,integral_sub (hf.2 _ (by omega)) (pr.2 _ (by omega))]
      rw [sum_congr rfl (fun j hj => term j (mem_range.mp hj)),sum_range_succ]
      have z : (∑ j∈range d,P.coeff j*(mom f j-mom a j))=0 := by
        apply sum_eq_zero; intro j hj
        rw [same j (mem_range.mp hj),show a=rule P from rfl,sub_self,mul_zero]
      rw [z,←deg,←leadingCoeff,mon.leadingCoeff,zero_add,one_mul]
    have nonroot : ∀ᵐ x ∂μ,P.eval x≠0 := by
      have hn := P.roots.toFinset.finite_toSet.measure_zero (μ := μ)
      rw [ae_iff]; convert hn using 2; ext x; simp [mem_roots mon.ne_zero,IsRoot]
    refine ⟨by linarith only [val,integral_nonneg_of_ae nn],⟨?_,?_⟩⟩
    · intro e; have z : (∫ x,g x ∂μ)=0 := by rw [val]; exact sub_eq_zero.mpr e.symm
      have ag := (integral_eq_zero_iff_of_nonneg_ae nn ig).mp z
      filter_upwards [ag,nonroot] with x h nz
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)
    · intro e; exact (integral_congr_ae (e.mono (fun x h => congrArg (fun t => x^d*t) h))).symm
  refine ⟨opt,?_⟩; intro P Q p q dp dq cp cq eq
  have a := opt P p dp cp _ cq (fun j h => (eq j h).symm)
  have b := opt Q q dq cq _ cp eq
  exact b.2.mp (le_antisymm b.1 a.1)

end MathlibExt.Probability
