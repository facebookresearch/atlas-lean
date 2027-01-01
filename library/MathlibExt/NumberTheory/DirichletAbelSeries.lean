/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.NumberTheory.LSeries.AbelContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries

/-!
# Abel's series for a nonprincipal Dirichlet character

One-based character partial sums are bounded because their sum over each complete period
is zero. Taking a first difference of the inverse powers yields absolute convergence even
where the original Dirichlet coefficients need not yield an absolutely convergent series.

## References

* K. S. Kedlaya, *Dirichlet characters and Dirichlet L-series*, p. 2, Theorem 2, formula (3),
  <https://kskedlaya.org/18.785/lfunc.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset Complex Filter Asymptotics Set
open scoped Topology

private abbrev A {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := abelPartialSum (χ ·) n
private lemma partial_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    A χ n = ∑ j ∈ range n, χ (j+1:ℕ) := by
  rw [Finset.range_eq_Ico,Finset.sum_Ico_add' (fun k : ℕ ↦ χ k) 0 n (c := 1)]
  simp only [Finset.Ico_add_one_right_eq_Icc]; rfl
private lemma bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖A χ n‖ ≤ q := by
  have eqv (x : Fin q) : ZMod.finEquiv q x = (x.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact (Fin.cast_val_eq_self x).symm
  have block (b : ℕ) : ∑ j ∈ range q, χ (b+j+1:ℕ) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]; have eq := χ.sum_eq_zero_of_ne_one hχ
    rw [← ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft ((b:ZMod q)+1))).sum_comp] at eq
    simpa [eqv,add_assoc,add_left_comm,add_comm] using eq
  have cyc (b : ℕ) : A χ (b+q) = A χ b := by simp only [partial_eq,sum_range_add,block,add_zero]
  have red : A χ n=A χ (n%q) := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    generalize n%q=m; generalize n/q=v; induction v with
    | zero => simp
    | succ v ih => rw [Nat.mul_succ,← Nat.add_assoc,cyc,ih]
  rw [red,partial_eq]
  calc _ ≤ ∑ j ∈ range (n%q), ‖χ (j+1:ℕ)‖ := norm_sum_le ..
       _ ≤ ∑ _ ∈ range (n%q), (1:ℝ) := sum_le_sum fun _ _ ↦ χ.norm_le_one _
       _ ≤ _ := by simpa using (Nat.mod_lt n (NeZero.pos q)).le

private lemma gap (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : 0 < n) :
    ‖(n:ℂ)^(-s) - (n+1:ℂ)^(-s)‖ ≤ ‖s‖*(n:ℝ)^(-s.re-1) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ns : -s ≠ 0 := neg_ne_zero.mpr (fun h ↦ by simp [h] at hs)
  have D (x : ℝ) (h : x ∈ Set.Icc (n:ℝ) (n+1)) :=
    (hasDerivAt_ofReal_cpow_const (hn'.trans_le h.1).ne' ns).hasDerivWithinAt
      (s := Set.Icc (n:ℝ) (n+1))
  have B (x : ℝ) (h : x ∈ Set.Ico (n:ℝ) (n+1)) :
      ‖-s*(x:ℂ)^(-s-1)‖ ≤ ‖s‖*(n:ℝ)^(-s.re-1) := by
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hn'.trans_le h.1)]
    simp only [sub_re,neg_re,one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' h.1 (by linarith))
      (norm_nonneg _)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' D B (n+1)
    (Set.right_mem_Icc.mpr (by linarith))
  simpa [norm_sub_rev] using H

/-- **Abel's absolutely convergent series for a nonprincipal Dirichlet L-function.**
Let $\chi$ be a nonprincipal complex character of positive level $q$, and write
$A_n=\sum_{j=1}^n\chi(j)$. For $\Re s>0$ the continued Dirichlet $L(s,\chi)$ is the sum of
$A_n(n^{-s}-(n+1)^{-s})$ for $n\ge1$, and this transformed series converges absolutely.

Source: K. S. Kedlaya, *Dirichlet characters and Dirichlet L-series*, Theorem 2, formula (3)
and its proof, p. 2, MIT 18.785, Spring 2007, <https://kskedlaya.org/18.785/lfunc.pdf>. -/
public theorem dirichlet_abel_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 (n+1), χ j) *
      (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))) (χ.LFunction s) := by
  let F := (fun n : ℕ ↦ χ n)
  let B (n : ℕ) := A χ (n+1) * (((n+1:ℕ):ℂ)^(-s)-((n+2:ℕ):ℂ)^(-s))
  have hg : (fun n ↦ abelPartialSum F n) =O[atTop] fun n ↦ ((n:ℝ)^ (0:ℝ)) := by
    apply IsBigO.of_bound (q:ℝ); exact Eventually.of_forall fun n ↦ by simpa using bound hχ n
  have sumB : Summable (fun n ↦ ‖B n‖) := by
    have hh : Summable (fun n : ℕ ↦ (n:ℝ)^(-s.re-1)) := Real.summable_nat_rpow.mpr (by linarith)
    apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (B n)) _
      (((summable_nat_add_iff 1).mpr hh).mul_left ((q:ℝ)*‖s‖))
    intro n; rw [show ‖B n‖ = _ from norm_mul ..]; rw [mul_assoc]
    apply mul_le_mul (bound hχ _) _ (norm_nonneg _) (Nat.cast_nonneg _)
    simpa only [Nat.cast_add_one,Nat.cast_ofNat,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      gap s hs (n+1) (Nat.succ_pos _)
  have eq : abelContinuation F s = χ.LFunction s := by
    let U := {z : ℂ | 0 < z.re}
    have hU : IsOpen U := isOpen_lt continuous_const continuous_re
    have HA : AnalyticOnNhd ℂ (abelContinuation F) U :=
      hU.analyticOn_iff_analyticOnNhd.mp (analyticOn_abelContinuation F hg)
    apply HA.eqOn_of_preconnected_of_eventuallyEq
      (hU.analyticOn_iff_analyticOnNhd.mp ((Complex.analyticOn_iff_differentiableOn hU).mpr
        (χ.differentiable_LFunction hχ).differentiableOn)) (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := (2:ℂ)) (by norm_num [U]) _ hs
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (1:ℝ)<(2:ℂ).re)] with z hz
    rw [abelContinuation_eq_LSeries F (by norm_num : (0:ℝ)≤0) (by linarith : 0<z.re)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz) hg,χ.LFunction_eq_LSeries hz]
  have hL := tendsto_abelContinuation_Icc F hs hg; rw [eq] at hL
  have rem : Tendsto (fun n : ℕ ↦ A χ n*((n+1:ℕ):ℂ)^(-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := (tendsto_rpow_neg_atTop hs).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hh.const_mul (q:ℝ))
    rw [norm_mul,norm_natCast_cpow_of_pos (Nat.succ_pos _),neg_re,Nat.cast_add_one]; exact
      mul_le_mul_of_nonneg_right (bound hχ _) (by positivity)
  have finite (n : ℕ) : ∑ j ∈ range n, B j = ∑ j ∈ Icc 1 n, LSeries.term F s j -
      A χ n*((n+1:ℕ):ℂ)^(-s) := by
    induction n with
    | zero => simp [A,abelPartialSum]
    | succ n ih =>
      rw [sum_range_succ,ih,
        show Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) by ext j; simp; omega]
      have HA : A χ (n+1)=A χ n+χ (n+1:ℕ) := by simp [partial_eq,sum_range_succ]
      simp [B,HA,LSeries.term_of_ne_zero,F,Complex.cpow_neg,div_eq_mul_inv,Nat.cast_add_one]
      ring_nf
  change HasSum B _; apply (hasSum_iff_tendsto_nat_of_summable_norm sumB).mpr
  simp_rw [finite]; simpa using hL.sub rem

private lemma partial_interpolate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) {n : ℕ} (hn : 0 < n) :
    ‖A χ n‖ ≤ (q : ℝ) ^ u * (n : ℝ) ^ (1 - u) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases le_total (q : ℝ) (n : ℝ) with h | h
  · refine (bound hχ n).trans ?_
    calc
      _ = (q : ℝ) ^ u * (q : ℝ) ^ (1 - u) := by
        rw [← Real.rpow_add hq, show u + (1 - u) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by gcongr
  · have hsum : ‖A χ n‖ ≤ n := by
      rw [partial_eq]
      simpa using (norm_sum_le_of_le (range n) (f := fun j ↦ χ (j + 1 : ℕ))
        (fun _ _ ↦ χ.norm_le_one _))
    refine hsum.trans ?_
    calc
      _ = (n : ℝ) ^ u * (n : ℝ) ^ (1 - u) := by
        rw [← Real.rpow_add hn', show u + (1 - u) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by gcongr

/-- For every real $0 < u ≤ 1$, the $L$-function of any nonprincipal complex Dirichlet
character modulo $q>0$ is bounded by $C q^u |s|$ on $\Re s ≥ 1-u/2$, for a positive
constant $C$ depending only on $u$. -/
public theorem norm_LFunction_le_rpow_mul {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - u / 2 ≤ s.re → ‖χ.LFunction s‖ ≤ C * (q : ℝ) ^ u * ‖s‖ := by
  let f (k : ℕ) := ((k + 1 : ℕ) : ℝ) ^ (-1 - u / 2)
  have hf : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hp : 0 < ∑' k, f k :=
    hf.tsum_pos (fun k ↦ by unfold f; positivity) 0 (by simp [f])
  refine ⟨_, hp, ?_⟩
  intro q _ χ hχ s hs
  have hs' : 0 < s.re := by linarith
  apply (dirichlet_abel_series χ hχ s hs').norm_le_of_bounded
    ((hf.hasSum.mul_right ((q : ℝ) ^ u)).mul_right ‖s‖)
  intro k
  have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by simp
  have hgap : ‖((k+1 : ℕ) : ℂ) ^ (-s) - ((k+2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((k+1 : ℕ) : ℝ) ^ (-s.re - 1) := by
    simpa only [Nat.cast_add_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
      gap s hs' (k+1) (Nat.succ_pos _)
  rw [norm_mul]
  refine (mul_le_mul (partial_interpolate hχ hu hu₁ (Nat.succ_pos k)) hgap
    (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = ((k+1 : ℕ) : ℝ) ^ (1 - u + (-s.re - 1)) * (q : ℝ) ^ u * ‖s‖ := by
      rw [Real.rpow_add (by positivity)]; ring
    _ ≤ _ := by
      unfold f
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) (by positivity)) (norm_nonneg _)

end MathlibExt.NumberTheory
