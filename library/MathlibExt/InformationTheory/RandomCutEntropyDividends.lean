/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Finset

/-- **Diminishing entropy gains from random cuts of an existing interval partition.**
A unit-uniform signal is reported by its cell. Add independent unit-uniform cut locations
and make the locations known to the decoder. Write $S_j$ for the sum of the $j$th powers
of the initial cell lengths. The expected gain in cell-label entropy from one cut is
$S_2/2$ nats. The second cut adds $S_2/2-S_3/6$ in expectation. In particular the decline
in marginal information is strictly positive for every finite partition, including the
single-cell starting design. Zero-length cells need not be removed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent unit-uniform draws).
Proved here: the first and second cut gains as weighted integrals over the relative cut location.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_cut_entropy_dividends {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) :
    let S := fun (j : ℕ) => ∑ i,(p i)^j
    let H := fun a u : ℝ => negMulLog (a*u)+negMulLog (a*(1-u))-negMulLog a
    let G := ∑ i,p i*(∫ u in (0:ℝ)..1,H (p i) u)
    let next := fun i u => S 2-(p i)^2+(p i*u)^2+(p i*(1-u))^2
    let F := ∑ i,p i*(∫ u in (0:ℝ)..1,next i u/2)
    (∀ a : ℝ,(∫ u in (0:ℝ)..1,H a u)=a/2) ∧ G=S 2/2 ∧ F=G-S 3/6 ∧ F<G := by
  intro S H G next F
  let A := fun u : ℝ => u*negMulLog u/2+u^2/4
  have one : (∫ u in (0:ℝ)..1,negMulLog u)=1/4 := by
    have der x (hx : x∈Set.Ioo (0:ℝ) 1) : HasDerivAt A (negMulLog x) x := by
      convert (((hasDerivAt_id x).mul (hasDerivAt_negMulLog hx.1.ne')).div_const 2).add
        (((hasDerivAt_id x).pow 2).div_const 4) using 1
      · rfl
      · simp [negMulLog]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by apply Continuous.continuousOn; dsimp only [A]; fun_prop) der
      (continuous_negMulLog.intervalIntegrable _ _)]; norm_num [A]
  have rev : (∫ u in (0:ℝ)..1,negMulLog (1-u))=1/4 := by
    simpa using (intervalIntegral.integral_comp_sub_left negMulLog 1 (a:=0) (b:=1)).trans
      (by simpa using one)
  have part a : (∫ u in (0:ℝ)..1,H a u)=a/2 := by
    have row u : H a u=a*(negMulLog u+negMulLog (1-u)) := by
      dsimp only [H]; rw [negMulLog_mul,negMulLog_mul]; ring
    simp_rw [row]; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (continuous_negMulLog.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),one,rev]; ring
  have gain : G=S 2/2 := by dsimp only [G,S]; simp_rw [part,←mul_div_assoc,←sq,←sum_div]
  have avg i : (∫ u in (0:ℝ)..1,next i u/2)=S 2/2-(p i)^2/6 := by
    have row u : next i u/2=S 2/2+(-(p i)^2)*u+(p i)^2*u^2 := by dsimp only [next]; ring
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,
      intervalIntegral.integral_const_mul,integral_pow]; simp; ring
  have second : F=G-S 3/6 := by
    dsimp only [F]; rw [gain]; simp_rw [avg,mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul]
    congr 1; simp_rw [←mul_div_assoc,show ∀ i,p i*(p i)^2=(p i)^3 by intro; ring,←sum_div]; rfl
  have nz : ∃ i,0<p i := by
    by_contra! z; have zero i := le_antisymm (z i) (hp i)
    simp only [zero,sum_const_zero] at norm; norm_num at norm
  have positive : 0<S 3 := Finset.sum_pos' (fun i _ => pow_nonneg (hp i) _) (by
    obtain ⟨i,h⟩ := nz; exact ⟨i,mem_univ _,pow_pos h _⟩)
  exact ⟨part,gain,second,by linarith only [positive,second]⟩

end InformationTheory
