/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unknown activation in an isolation census

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan counts unique neighbours of a selected set. The
independently activated inventory model and calibration question are introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.IsolatedBucketUptakeRoot
open Polynomial Finset

/-- **Singleton response at a commanded activation level.** The coefficient at index $k$ of the
real inventory polynomial $P$ is $k+1$ times the mass of buckets of load $k+1$. For $0\le rt\le 1$,
nominate each resident independently with probability $rt$ at control $t$, where $r$ is the
common uptake. The response is then the expected singleton count. Outside this range it is
only a polynomial extrapolation. Empty buckets do not contribute and are not inventoried.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan counts unique neighbors reached from a left set. Here
residents are independently nominated and only buckets with exactly one nominee are counted. -/
noncomputable def singles (P : ℝ[X]) (r t : ℝ) := r*t*P.eval (1-r*t)

private theorem positive (P : ℝ[X]) (live : P ≠ 0) (nn : ∀ k, 0 ≤ P.coeff k) (s : ℝ) (ps : 0 < s) :
    0<P.eval s := by
  rw [eval_eq_sum,Polynomial.sum]; apply sum_pos
  · intro k fk
    exact mul_pos (lt_of_le_of_ne (nn k) (Ne.symm (mem_support_iff.mp fk))) (pow_pos ps _)
  · exact support_nonempty.mpr live

/-- **The boundary of the singleton response identifies uptake without a known inventory size.**
Both finite load inventories are nonzero, have nonnegative coefficients, and
contain no bucket of load one. Both uptake probabilities are in $(0,1]$. The algebraic
comparison allows arbitrary real controls: more than one plus the larger polynomial degree in
distinct controls suffice. They need not include any extrapolated root. The first positive root
is the reciprocal uptake, and the readings fix both the uptake and every
positive-load stratum. Allowing a load-one stratum permits two different
interior uptakes and distinct nonnegative inventories to agree everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan calls a neighbor unique when a single incident edge was
selected. Calibration by the first positive root of an extrapolated isolation panel is derived
here. -/
theorem identify (P Q : ℝ[X]) (r R : ℝ) (S : Finset ℝ)
    (live : P ≠ 0 ∧ Q ≠ 0) (nn : ∀ k, 0 ≤ P.coeff k ∧ 0 ≤ Q.coeff k)
    (hole : P.coeff 0 = 0 ∧ Q.coeff 0 = 0) (uptake : r ∈ Set.Ioc (0 : ℝ) 1 ∧ R ∈ Set.Ioc (0 : ℝ) 1)
    (many : max P.natDegree Q.natDegree + 1 < S.card) :
    IsLeast {t : ℝ | 0<t ∧ singles P r t=0} (1/r) ∧
      ((∀ t∈S,singles P r t=singles Q R t) ↔ r=R ∧ P=Q) ∧
      (∀ t : ℝ,singles (X:ℝ[X]) (1/3) t=singles (C (1/4)+C (1/4)*X) (2/3) t) := by
  have first (P : ℝ[X]) (r : ℝ) (pr : 0<r) (pos : ∀ k,0≤P.coeff k) (nz : P≠0) (h : P.coeff 0=0) :
      IsLeast {t : ℝ | 0<t ∧ singles P r t=0} (1/r) := by
    refine ⟨⟨one_div_pos.mpr pr,?_⟩,?_⟩
    · have unit : r*(1/r)=1 := by field_simp
      simp only [singles,unit,sub_self,one_mul,←coeff_zero_eq_eval_zero,h]
    · intro t ht; by_contra! early; have left := (lt_div_iff₀ pr).mp early
      have val := positive P nz pos _ (by linarith : 0<1-r*t)
      exact (mul_pos (mul_pos pr ht.1) val).ne' ht.2
  refine ⟨first P r uptake.1.1 (fun k ↦ (nn k).1) live.1 hole.1,⟨?_,?_⟩,?_⟩
  · intro panel; let repr := fun (p : ℝ[X]) (u : ℝ) ↦ (C u*X)*p.comp (1-C u*X)
    have deg (p : ℝ[X]) (u : ℝ) : (repr p u).natDegree≤p.natDegree+1 := by
      have a : (C u*X).natDegree≤1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
      have b : (1-C u*X).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp) a)
      have c := natDegree_comp_le (p:=p) (q:=1-C u*X)
      have e : p.natDegree*(1-C u*X).natDegree≤p.natDegree*1 := Nat.mul_le_mul_left _ b
      have f := natDegree_mul_le (p:=C u*X) (q:=p.comp (1-C u*X)); dsimp only [repr]; omega
    have eq : repr P r=repr Q R := by
      have dp := deg P r; have dq := deg Q R
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S _ (by omega)
      intro t ht; simpa [repr,singles] using panel t ht
    have full t : singles P r t=singles Q R t := by simpa [repr,singles] using congrArg (eval t) eq
    have hp := first P r uptake.1.1 (fun k ↦ (nn k).1) live.1 hole.1
    have hq := first Q R uptake.2.1 (fun k ↦ (nn k).2) live.2 hole.2
    simp_rw [full] at hp; have scale := hp.unique hq
    have same : r=R := by field_simp [uptake.1.1.ne',uptake.2.1.ne'] at scale; linarith only [scale]
    subst R; refine ⟨rfl,?_⟩
    have z := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr uptake.1.1.ne') (X_ne_zero :
        (X:ℝ[X])≠0)) (show C r*X*P.comp (1-C r*X)=C r*X*Q.comp (1-C r*X) from eq)
    have inv := congrArg (fun f : ℝ[X] ↦ f.comp (C (1/r)*(1-X))) z
    have cancel : (1-C r*X).comp (C (1/r)*(1-X))=X := by
      simp only [sub_comp,one_comp,mul_comp,C_comp,X_comp]
      have e : C r*C (1/r)= (1:ℝ[X]) := by
        rw [←map_mul]
        simp [uptake.1.1.ne']
      rw [←mul_assoc,e,one_mul]; ring
    simpa only [comp_assoc,cancel,comp_X] using inv
  · rintro ⟨rfl,rfl⟩; simp
  · intro t; simp [singles]; ring

end MathlibExt.Probability.IsolatedBucketUptakeRoot
