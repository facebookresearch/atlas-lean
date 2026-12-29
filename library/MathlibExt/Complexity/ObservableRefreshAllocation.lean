/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **Optimal scan probabilities balance the marginal autocovariance cost of every bit.**
On the stationary fair cube, choose one coordinate with strictly positive probabilities
summing to one and redraw it fairly. For a real mean-zero observable, the sum of its lag
covariances from lag zero onward assigns each nonempty Walsh label its squared coefficient
divided by its probability of being hit. An interior design minimizes that sum among all
positive designs exactly when, for each bit, summing squared coefficients divided by squared
hit probabilities over labels containing the bit gives the same value. At any such design
the excess for a competitor is a sum of squared hit-probability changes with explicit weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.24, p. 49, describes coordinate averaging and its Fourier
action. The allocation criterion for integrated autocovariance is proved here. -/
theorem observable_refresh_allocation {n : ℕ} (f : BoolCube n → ℝ) (center : (𝔼 x, f x) = 0) :
    let B := (univ : Finset (Finset (Fin n))).erase ∅
    let w := fun S => (boolFourierCoeff n f S)^2
    let hit := fun (p : Fin n → ℝ) (S : Finset (Fin n)) => ∑ i∈S,p i
    let valid := fun (p : Fin n → ℝ) => (∀ i,0<p i) ∧ ∑ i,p i=1
    let P := fun (p : Fin n → ℝ) (g : BoolCube n → ℝ) (x : BoolCube n) =>
      ∑ i,p i*((g x+g (flipCoord x i))/2)
    let V := fun p => ∑ S∈B,w S/hit p S
    let marginal := fun p i => ∑ S∈B,if i∈S then w S/(hit p S)^2 else 0
    ∀ p,valid p → HasSum (fun k : ℕ => 𝔼 x,f x*((P p)^[k] f x)) (V p) ∧
      ((∀ q,valid q → V p≤V q) ↔ ∀ i j,marginal p i=marginal p j) ∧
      ((∀ i j,marginal p i=marginal p j) → ∀ q,valid q → V q-V p=
        ∑ S∈B,w S*(hit q S-hit p S)^2/((hit p S)^2*hit q S)) := by
  classical
  intro B w hit valid P V marginal p hp
  have positive (q : Fin n → ℝ) (hq : valid q) S (h : S∈B) : 0<hit q S :=
    sum_pos (fun i _ => hq.1 i) (nonempty_iff_ne_empty.mpr (ne_of_mem_erase h))
  have coeff g S : boolFourierCoeff n (P p g) S=(1-hit p S)*boolFourierCoeff n g S := by
    let c := boolFourierCoeff n g S
    have h i : boolFourierCoeff n (fun x => p i*((g x+g (flipCoord x i))/2)) S=
        (if i∈S then 0 else p i)*c := by
      have rep : (fun x => p i*((g x+g (flipCoord x i))/2))=
          fun x => (p i/2)*(g x+g (flipCoord x i)) := by funext x; ring
      rw [rep,boolFourierCoeff_const_mul,boolFourierCoeff_add,boolFourierCoeff_comp_flipCoord]
      by_cases e : i∈S <;> simp [e,c]; ring
    have lin : boolFourierCoeff n (P p g) S=∑ i,boolFourierCoeff n
        (fun x => p i*((g x+g (flipCoord x i))/2)) S := by
      simp only [P,boolFourierCoeff_eq_expect,sum_mul,expect_sum_comm]
    rw [lin]; simp_rw [h,←sum_mul]; congr 1
    have each i : (if i∈S then 0 else p i)=p i-(if i∈S then p i else 0) := by split <;> simp_all
    simp_rw [each,sum_sub_distrib,hp.2]; simp [hit]
  have iter k S : boolFourierCoeff n ((P p)^[k] f) S=(1-hit p S)^k*boolFourierCoeff n f S := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',coeff,ih,pow_succ]; ring
  have cov k : (𝔼 x,f x*((P p)^[k] f x))=∑ S∈B,w S*(1-hit p S)^k := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [iter]
    rw [←sum_erase_add _ _ (mem_univ ∅)]
    have zero := (expect_eq_boolFourierCoeff_empty f).symm.trans center
    rw [zero,mul_zero,zero_mul,add_zero]; apply sum_congr rfl; intro S _; dsimp only [w]; ring
  have series S (hs : S∈B) : HasSum (fun k : ℕ => w S*(1-hit p S)^k) (w S/hit p S) := by
    have le : hit p S≤1 := hp.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => (hp.1 i).le)
    have geom := hasSum_geometric_of_lt_one (sub_nonneg.mpr le)
      (by linarith only [positive p hp S hs] : 1-hit p S<1)
    simpa [div_eq_mul_inv] using geom.mul_left (w S)
  have balance q : (∑ S∈B,w S/(hit p S)^2*(hit q S-hit p S))=
      ∑ i,(q i-p i)*marginal p i := by
    dsimp only [marginal]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    dsimp only [hit]; rw [←sum_sub_distrib,mul_sum]; simp_rw [mul_ite,mul_zero]; simp [mul_comm]
  have residual q (hq : valid q) : V q-V p= -(∑ i,(q i-p i)*marginal p i)+
      ∑ S∈B,w S*(hit q S-hit p S)^2/((hit p S)^2*hit q S) := by
    dsimp only [V]; rw [←balance,←sum_sub_distrib,←sum_neg_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro S h; field_simp [(positive _ hq S h).ne',(positive _ hp S h).ne']; ring
  have gap (eq : ∀ i j,marginal p i=marginal p j) q (hq : valid q) := by
    have ex : Nonempty (Fin n) := by by_contra! h; have := hp.2; simp_all
    let i := Classical.choice ex
    have zero : (∑ j,(q j-p j)*marginal p j)=0 := by
      rw [sum_congr rfl (fun j _ => congrArg ((q j-p j)*·) (eq j i)),
        ←sum_mul,sum_sub_distrib,hq.2,hp.2]; ring
    have r := residual q hq; rw [zero,neg_zero,zero_add] at r; exact r
  refine ⟨?_,⟨?_,?_⟩,gap⟩
  · simp_rw [cov]; exact hasSum_sum series
  · intro best i j
    let dir := fun k : Fin n => (if k=i then (1:ℝ) else 0)-(if k=j then 1 else 0)
    let v := fun t k => p k+t*dir k
    have norm t : (∑ k,v t k)=1 := by simp [v,dir,sum_add_distrib,←mul_sum,sum_sub_distrib,hp.2]
    have norm0 : v 0=p := by funext k; simp [v]
    have val : ∀ᶠ t in 𝓝 (0:ℝ),valid (v t) := by
      have h : ∀ᶠ t in 𝓝 (0:ℝ),∀ k : Fin n,0<v t k := by
        rw [Filter.eventually_all]; intro k
        have c : Continuous (fun t => v t k) := by dsimp [v]; fun_prop
        exact c.continuousAt.eventually (lt_mem_nhds (by simpa [v] using hp.1 k))
      filter_upwards [h] with t ht; exact ⟨ht,norm t⟩
    have loc : IsLocalMin (fun t => V (v t)) 0 := by
      filter_upwards [val] with t ht; rw [norm0]; exact best _ ht
    have step S t : hit (v t) S=hit p S+t*hit dir S := by simp [hit,v,sum_add_distrib,mul_sum]
    have grad S (hs : S∈B) : HasDerivAt (fun t : ℝ => w S/hit (v t) S)
        (-(w S/(hit p S)^2*hit dir S)) 0 := by
      simp_rw [step]; have dh := (((hasDerivAt_id (0:ℝ)).mul_const (hit dir S)).const_add (hit p S))
      convert (hasDerivAt_const (0:ℝ) (w S)).div dh (by simpa using (positive _ hp S hs).ne')
        using 1 <;> first | rfl | (simp; ring)
    have vanish := (HasDerivAt.fun_sum grad).deriv
    change deriv (fun t => V (v t)) 0=_ at vanish
    rw [loc.deriv_eq_zero] at vanish
    have H : (∑ S∈B,w S/(hit p S)^2*hit dir S)=marginal p i-marginal p j := by
      have direction S : hit dir S=(if i∈S then 1 else 0)-(if j∈S then 1 else 0) := by
        dsimp only [hit,dir]; rw [sum_sub_distrib]; simp
      dsimp only [marginal]; rw [←sum_sub_distrib]; apply sum_congr rfl
      intro S _; rw [direction]; split_ifs <;> ring
    rw [sum_neg_distrib,H] at vanish; linarith only [vanish]
  · intro eq q hq; have e := gap eq q hq
    have nn := sum_nonneg (s := B) (fun S hs => div_nonneg
      (mul_nonneg (sq_nonneg (boolFourierCoeff n f S)) (sq_nonneg (hit q S-hit p S)))
      (mul_nonneg (sq_nonneg (hit p S)) (positive q hq S hs).le))
    linarith only [e,nn]

end BooleanCube
