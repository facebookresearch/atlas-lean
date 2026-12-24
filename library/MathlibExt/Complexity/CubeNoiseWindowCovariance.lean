/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Dist
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter Polynomial
open scoped BigOperators Topology

/-- **The covariance accumulated by a cube-noise time window has a closed spectral formula.**
For a centered score, sum its lag stabilities over ordered time pairs in a window of $N$
steps at rate $0<r<1$. A label of positive size has $q=r^{|S|}$; its multiplier is
$N(1+q)/(1-q)-2q(1-q^N)/(1-q)^2$. Dividing by $N$ gives a limiting multiplier
$(1+q)/(1-q)$. Finite differences of the windows recover lag stabilities. Interpolating
those differences at the distinct level multipliers recovers every level energy.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the Walsh-level formula for noise stability.
The exact centered covariance sum for a time window with geometric lag correlations, the
limiting variance inflation and explicit recovery of every level energy from the window sums are
proved here, not stated by that theorem. -/
theorem cube_noise_window_covariance {n : ℕ} (f : BoolCube n → ℝ) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (center : (𝔼 x, f x) = 0) :
    let q := fun S : Finset (Fin n) => r^S.card
    let e := fun S => boolFourierCoeff n f S^2
    let A := (univ : Finset (Finset (Fin n))).erase ∅
    let V := fun N : ℕ => ∑ i∈range N,∑ j∈range N,boolNoiseStab (r^(Nat.dist i j)) f
    let lag := fun k : ℕ => if k=0 then V 1 else (V (k+1)-2*V k+V (k-1))/2
    let Q := fun d : ℕ => ∏ j ∈ (range (n+1)).erase d,(X-C (r^j) : ℝ[X])
    (∀ N,V N=∑ S∈A,e S*((N:ℝ)*(1+q S)/(1-q S)-2*q S*(1-(q S)^N)/(1-q S)^2)) ∧
      Tendsto (fun N : ℕ => V N/(N:ℝ)) atTop (𝓝 (∑ S∈A,e S*((1+q S)/(1-q S)))) ∧
      ∀ d ≤ n, (∑ k ∈ (Q d).support,(Q d).coeff k*lag k) =
        (Q d).eval (r^d)*(∑ S ∈ A with S.card=d,e S) ∧ (Q d).eval (r^d)≠0 := by
  classical
  intro q e A V lag Q
  have bounds S (mem : S∈A) : 0<q S ∧ q S<1 := by
    have ne := ne_of_mem_erase mem
    exact ⟨pow_pos hr.1 _,pow_lt_one₀ hr.1.le hr.2
      (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ne))⟩
  let W := fun (a : ℝ) (N : ℕ) => ∑ i∈range N,∑ j∈range N,a^(Nat.dist i j)
  have scalar a (ha : a<1) N : W a N=(N:ℝ)*(1+a)/(1-a)-2*a*(1-a^N)/(1-a)^2 := by
    have den := sub_pos.mpr ha; induction N with
    | zero => simp [W]
    | succ N ih =>
      let B := ∑ i∈range N,a^(N-i)
      have boundary : B=a*(∑ i∈range N,a^i) := by
        rw [←sum_range_reflect (fun i => a^i)]; dsimp only [B]; rw [mul_sum]; apply sum_congr rfl
        intro i hi; rw [show N-i=N-1-i+1 by have := mem_range.mp hi; omega,pow_succ,mul_comm]
      have geom : B*(1-a)=a*(1-a^N) := by
        rw [boundary]; have g := geom_sum_mul a N; linear_combination -a*g
      have next : W a (N+1)=W a N+2*B+1 := by
        dsimp only [W]; rw [sum_range_succ,sum_range_succ]
        simp_rw [sum_range_succ (f := fun j => a^(Nat.dist _ j)),sum_add_distrib]
        have l i (hi : i∈range N) : Nat.dist i N=N-i :=
          Nat.dist_eq_sub_of_le (le_of_lt (mem_range.mp hi))
        have u i (hi : i∈range N) : Nat.dist N i=N-i := by rw [Nat.dist_comm,l i hi]
        rw [sum_congr rfl (fun i hi => congrArg (a^·) (l i hi)),
          sum_congr rfl (fun i hi => congrArg (a^·) (u i hi))]; simp [B]; ring
      rw [next,ih,Nat.cast_succ,pow_succ]; field_simp [den.ne']; linear_combination 2*(1-a)*geom
  have repr N : V N=∑ S∈A,e S*((N:ℝ)*(1+q S)/(1-q S)-2*q S*(1-(q S)^N)/(1-q S)^2) := by
    have zero : boolFourierCoeff n f ∅=0 := (expect_eq_boolFourierCoeff_empty _).symm.trans center
    have stab k : boolNoiseStab (r^k) f=∑ S∈A,e S*(q S)^k := by
      rw [boolNoiseStab_eq_sum,←sum_erase_add _ _ (mem_univ ∅),zero]
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero]
      apply sum_congr rfl; intro S _; dsimp only [q,e]; rw [←pow_mul,←pow_mul,Nat.mul_comm,mul_comm]
    dsimp only [V]; simp_rw [stab]; rw [sum_comm]
    simp_rw [sum_comm (s := range N) (t := A),←mul_sum]; apply sum_congr rfl; intro S hs
    rw [sum_comm (f := fun i j => (q S)^(Nat.dist j i))]; change _*W _ _=_
    rw [scalar _ (bounds S hs).2]
  refine ⟨repr,?_,?_⟩
  · simp_rw [repr,sum_div]; apply tendsto_finsetSum; intro S hs
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (bounds S hs).1.le (bounds S hs).2
    have inv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have v := ((tendsto_const_nhds (x := (1:ℝ))).sub lim).const_mul (2*q S)
    have h := (v.div_const ((1-q S)^2)).mul inv
    have l : Tendsto (fun N : ℕ => e S*((1+q S)/(1-q S)-(2*q S*(1-(q S)^N)/(1-q S)^2)*(N:ℝ)⁻¹))
        atTop (𝓝 (e S*((1+q S)/(1-q S)))) := by
      simpa using ((tendsto_const_nhds (x := (1+q S)/(1-q S))).sub h).const_mul (e S)
    apply l.congr'; filter_upwards [eventually_ge_atTop 1] with N hp
    field_simp [show (N:ℝ)≠0 by exact_mod_cast (by omega : N≠0)]
  · have readLag k : lag k=∑ S∈A,e S*(q S)^k := by
      cases k with
      | zero =>
        dsimp only [lag]; simp only [ite_true,pow_zero,mul_one]; rw [repr]
        apply sum_congr rfl; intro S hs; have den := (sub_pos.mpr (bounds S hs).2).ne'
        simp only [Nat.cast_one,pow_one]; field_simp [den]; ring
      | succ k =>
        dsimp only [lag]; simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        rw [repr,repr,repr,mul_sum,←sum_sub_distrib,←sum_add_distrib,sum_div]
        apply sum_congr rfl; intro S hs; have den := (sub_pos.mpr (bounds S hs).2).ne'
        simp only [Nat.cast_add,Nat.cast_one,pow_succ]; field_simp [den]; ring
    intro d hd
    have inject : Function.Injective (fun k : ℕ => r^k) :=
      (pow_right_strictAnti₀ hr.1 hr.2).injective
    have atD : (Q d).eval (r^d)≠0 := by
      dsimp only [Q]; rw [eval_prod]; apply prod_ne_zero_iff.mpr; intro j hj
      simp only [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (fun eq =>
        (ne_of_mem_erase hj) (inject eq.symm))
    refine ⟨?_,atD⟩; simp_rw [readLag,mul_sum]; rw [sum_comm,sum_filter]
    apply sum_congr rfl; intro S hs
    have sym : (∑ k ∈ (Q d).support,(Q d).coeff k*(e S*(q S)^k))=e S*(Q d).eval (q S) := by
      rw [eval_eq_sum]; dsimp only [Polynomial.sum]; rw [mul_sum]
      apply sum_congr rfl; intro k _; ring
    rw [sym]; by_cases eq : S.card=d
    · simp [q,eq,mul_comm]
    · have zero : (Q d).eval (q S)=0 := by
        dsimp only [Q]; rw [eval_prod]; apply prod_eq_zero (i := S.card)
        · exact mem_erase.mpr ⟨eq,mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))⟩
        · simp [q]
      simp [zero,eq]

end BooleanCube
