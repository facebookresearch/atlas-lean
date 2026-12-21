/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **A logarithmic rank moment controls the entropy of an integer law.**
Write $p_i$ for the probability of positive integer $i+1$, starting the index at zero, and
allow atoms of zero mass. A finite mean of $\log(i+1)$ implies finite Shannon entropy in nats.
If the masses are nonincreasing in index, the converse holds as well: the logarithmic moment
is finite exactly when the entropy is finite. Here finiteness means summability, with the
entropy contribution at a zero mass taken to be zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.5(a,b), p. 175, asks for both implications for a
positive-integer law, requiring decreasing probabilities for the converse. The summability
formulation with zero-based indexing and natural logarithms is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem log_rank_entropy_finiteness (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (pn : HasSum p 1) :
    let moment := fun n : ℕ => p n * log ((n : ℝ) + 1)
    let ent := fun n => negMulLog (p n)
    (Summable moment → Summable ent) ∧
      (Antitone p → (Summable ent ↔ Summable moment)) := by
  intro moment ent
  have leone n : p n≤1 := by
    rw [← pn.tsum_eq]; exact pn.summable.le_tsum n (fun i _ => hp i)
  have enn n : 0≤ent n := negMulLog_nonneg (hp _) (leone _)
  have mnn n : 0≤moment n := mul_nonneg (hp n) (log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) n] : 1≤(n:ℝ)+1))
  let ref := fun n : ℕ => 1/((n:ℝ)+1)^2
  have sr : Summable ref := by
    simpa [ref] using (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have fwd (h : Summable moment) : Summable ent := by
    refine Summable.of_nonneg_of_le enn (g := ent) (f := fun n => 2*moment n+ref n)
      ?_ ((h.mul_left 2).add sr)
    intro n; have pos : 0<ref n := by dsimp [ref]; positivity
    rcases (hp n).eq_or_lt with he|he
    · simp [ent,moment,← he,pos.le]
    have hlog := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos pos he)) he.le
    have eq : p n*(ref n/p n)=ref n := by field_simp [he.ne']
    rw [log_div pos.ne' he.ne',mul_sub (p n) (ref n/p n),eq] at hlog
    have lr : log (ref n) = -2*log ((n:ℝ)+1) := by simp [ref,log_pow]
    rw [lr] at hlog; dsimp [ent,moment,negMulLog]; nlinarith
  refine ⟨fwd,fun mono => ⟨?_,fwd⟩⟩; intro h
  apply Summable.of_nonneg_of_le mnn _ h; intro n
  have psum := pn.summable.sum_le_tsum (range (n+1)) (fun i _ => hp i)
  rw [pn.tsum_eq] at psum
  have rank := sum_le_sum (s := range (n+1)) (f := fun _ => p n) (g := p)
    (fun i hi => mono (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at rank
  rcases (hp n).eq_or_lt with e|e
  · simp [ent,moment,← e]
  have pos : 0<(n:ℝ)+1 := by positivity
  have r : p n ≤ 1/((n:ℝ)+1) := (le_div_iff₀ pos).mpr (by linarith)
  have z := log_le_log e r
  rw [log_div one_ne_zero pos.ne',log_one,zero_sub] at z
  dsimp [ent,moment,negMulLog]; nlinarith [mul_le_mul_of_nonneg_left z e.le]

end InformationTheory
