/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset MeasureTheory Set Filter
open scoped Topology

/-- **Relative entropy as the integral of the negative log slope of a finite testing frontier.**
Let $p_i,q_i$ be positive probabilities on $n$ ordered atoms, indexed from zero, listed with
$q_i/p_i$ nondecreasing. At required acceptance $u$ under $p$, take atoms in that order,
randomizing on the last one if necessary, and let $B(u)$ be the resulting acceptance under $q$.
Then $B(1)=1$; for every $u$ between the cumulative $p$-masses before and after some atom,
$B(u)$ is minimal among randomized tests with $p$-acceptance at least $u$; and
$-\int_0^1\log B'(u)\,du=\sum_i p_i\log(p_i/q_i)=D(p\Vert q)$ in nats. Tied slopes are allowed.

Sources: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.8, (III.1), p. 331, for the integral formula, and
Theorem 14.11, p. 284 (not read; unverified), for the optimality of the threshold test. The
statement is the case of finitely many atoms of positive mass; for such atoms, the threshold
test of Theorem 14.11 and Remark 14.1, p. 285 (not read; unverified), where the lower boundary
of the testing region is the convex hull of the threshold points, give the sorted-atom polygon
$B$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem testing_frontier_log_slopes (n : ℕ) (p q : ℕ → ℝ) (pp : ∀ i < n, 0 < p i)
    (qp : ∀ i < n, 0 < q i) (pn : ∑ i ∈ range n, p i = 1) (qn : ∑ i ∈ range n, q i = 1)
    (sorted : ∀ i j, i ≤ j → j < n → q i / p i ≤ q j / p j) :
    let F := fun j => ∑ i ∈ range j, p i
    let T := fun u i => min 1 (max 0 ((u - F i) / p i))
    let B := fun u => ∑ i ∈ range n, q i * T u i
    B 1 = 1 ∧ (∀ i < n, ∀ u ∈ Set.Icc (F i) (F (i + 1)),
      IsLeast {v | ∃ t : ℕ → ℝ, (∀ j < n, t j ∈ Set.Icc 0 1) ∧ u ≤ ∑ j ∈ range n, p j * t j ∧
        v = ∑ j ∈ range n, q j * t j} (B u)) ∧
      -(∫ u in (0 : ℝ)..1, log (deriv B u)) = ∑ i ∈ range n, p i * log (p i / q i) := by
  intro F T B
  have step i : F (i+1)=F i+p i := sum_range_succ _ _
  have mono : ∀ j ≤ n, ∀ i ≤ j,F i ≤ F j := by
    intro j; induction j with
    | zero => intro _ i hi; have ii : i=0 := Nat.eq_zero_of_le_zero hi; rw [ii]
    | succ j ih => intro hj i hi; rcases Nat.eq_or_lt_of_le hi with rfl|h
                   · rfl
                   · rw [step]; linarith [ih (by omega) i (by omega), pp j (by omega)]
  have pieces i (hi : i<n) u (hu : u ∈ Set.Icc (F i) (F (i+1))) j (hj : j<n) :
      T u j=if j < i then 1 else if j = i then (u-F i)/p i else 0 := by
    dsimp only [T]; split <;> rename_i ji
    · have h := mono i hi.le (j+1) ji; rw [step] at h
      have le : 1≤(u-F j)/p j := (le_div_iff₀ (pp j hj)).mpr (by linarith [hu.1])
      rw [max_eq_right (by linarith),min_eq_left le]
    · split <;> rename_i eq
      · subst j
        rw [max_eq_right (div_nonneg (sub_nonneg.mpr hu.1) (pp _ hi).le),
          min_eq_right ((div_le_one (pp _ hi)).mpr (by linarith [hu.2,step i]))]
      · have h := mono j hj.le (i+1) (by omega)
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (pp _ hj).le),
          min_eq_right zero_le_one]
  have calcRow (r : ℕ → ℝ) i (hi : i < n) u (hu : u ∈ Set.Icc (F i) (F (i+1))) :
      (∑ j ∈ range n,r j*T u j)=(∑ j ∈ range i,r j)+r i*((u-F i)/p i) := by
    have e j (hj : j ∈ range n) : r j*T u j=(if j < i then r j else 0)+
        (if j = i then r i*((u-F i)/p i) else 0) := by
      rw [pieces i hi u hu j (mem_range.mp hj)]
      split_ifs <;> simp_all
    rw [sum_congr rfl e,sum_add_distrib]
    have sub : (range n).filter (· < i)=range i := by
      ext j; simp only [mem_filter,Finset.mem_range]; omega
    simp only [← sum_filter,sub]; simp [hi]
  have valid u j : T u j ∈ Set.Icc 0 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have end1 : B 1=1 := by
    have t1 j (hj : j ∈ range n) : T 1 j=1 := by
      have h := mono n le_rfl (j+1) (mem_range.mp hj); rw [step,show F n=1 from pn] at h
      have le := (le_div_iff₀ (pp j (mem_range.mp hj))).mpr (by linarith : 1*p j≤1-F j)
      dsimp [T]; exact min_eq_left (le.trans (le_max_right _ _))
    dsimp only [B]; apply Eq.trans _ qn; apply sum_congr rfl; intro j hj; rw [t1 j hj,mul_one]
  have derivative i (hi : i<n) u (hu : u ∈ Set.Ioo (F i) (F (i+1))) : HasDerivAt B (q i/p i) u := by
    have linear :=
      ((((hasDerivAt_id u).sub_const (F i)).div_const (p i)).const_mul (q i)).const_add
        (∑ j ∈ range i,q j)
    change HasDerivAt (fun v => (∑ j ∈ range i,q j)+q i*((v-F i)/p i)) _ u at linear
    have lin : HasDerivAt (fun v => (∑ j ∈ range i,q j)+q i*((v-F i)/p i)) (q i/p i) u := by
      convert linear using 1
      ring
    apply lin.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht; exact calcRow q i hi t ⟨ht.1.le,ht.2.le⟩
  refine ⟨end1,?_,?_⟩
  · intro i hi u hu
    have exactP : (∑ j ∈ range n,p j*T u j)=u := by
      rw [calcRow p i hi u hu]
      change F i+p i*((u-F i)/p i)=u
      field_simp [(pp _ hi).ne']
      ring
    refine ⟨⟨T u,fun j _ => valid u j,exactP.ge,rfl⟩,?_⟩
    rintro _ ⟨t,ht,pu,rfl⟩
    let z := q i/p i
    have comp j (hj : j ∈ range n) : z*(p j*(t j-T u j)) ≤ q j*(t j-T u j) := by
      have jl := mem_range.mp hj; rcases lt_trichotomy j i with lt|eq|gt
      · rw [pieces i hi u hu j jl]; simp only [lt,↓reduceIte]; rw [← mul_assoc]
        exact mul_le_mul_of_nonpos_right ((div_le_iff₀ (pp j jl)).mp (sorted _ _ lt.le hi))
          (sub_nonpos.mpr (ht _ jl).2)
      · subst j; rw [← mul_assoc,div_mul_cancel₀ _ (pp _ hi).ne']
      · rw [pieces i hi u hu j jl]
        simp only [not_lt.mpr gt.le,gt.ne',↓reduceIte,sub_zero]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pp j jl)).mp (sorted _ _ gt.le jl))
          (ht _ jl).1
    have h := sum_le_sum comp; simp_rw [← mul_sum,mul_sub,sum_sub_distrib,exactP] at h
    dsimp only [B]; nlinarith [mul_nonneg (div_pos (qp i hi) (pp i hi)).le (sub_nonneg.mpr pu)]
  · let f := fun u => log (deriv B u)
    have ii i (hi : i<n) : F i ≤ F (i+1) := mono _ (by omega) _ (by omega)
    have const i (hi : i<n) : Set.EqOn f (fun _ => log (q i/p i)) (Set.Ioo (F i) (F (i+1))) :=
      fun u hu => congrArg log (derivative i hi u hu).deriv
    have integ i (hi : i<n) : IntervalIntegrable f volume (F i) (F (i+1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ii i hi)]
      exact (integrableOn_const (μ := volume) (C := log (q i/p i))
        (s := Set.Ioo (F i) (F (i+1))) (measure_Ioo_lt_top.ne)).congr_fun
        (const i hi).symm measurableSet_Ioo
    have eq i (hi : i<n) : (∫ u in F i..F (i+1),f u) = p i*log (q i/p i) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (ii i hi) (const i hi),
        intervalIntegral.integral_const,step]
      simp
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := n) integ
    change _ = (∫ u in F 0..F n,f u) at h; rw [show F 0=0 by simp [F],show F n=1 from pn] at h
    change -(∫ u in (0:ℝ)..1,f u)=_; rw [← h,← sum_neg_distrib]; apply sum_congr rfl; intro i hi
    rw [eq _ (mem_range.mp hi),← inv_div,log_inv]; ring

end InformationTheory
