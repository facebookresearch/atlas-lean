/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Filter Finset
open scoped BigOperators Topology

/-- **High Walsh degrees recover every atom of an unbounded noise clock.** Fix $0<r<1$.
Independently at each step and coordinate, keep the bit with probability $r$ and otherwise refresh
it with a fair bit. Take the clock $T$, a random nonnegative integer, independent of the noise and
input. A degree-$d$ character then has multiplier $E[(r^d)^T]$. After the atoms before $k$ have
been subtracted, dividing by $(r^d)^k$ estimates the mass at $k$ from above. The excess is at most
$r^d$ times the probability of a later time. No finite support or clock moment is required. Two
clocks with identical multipliers on any sequence of degrees tending to infinity have the same
law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.32, p. 63, asks for the semigroup identity for cube noise.
Recovery and comparison of unbounded integer clock distributions from high-degree responses are
proved here. -/
theorem unbounded_noise_clock (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let law := fun p : ℕ → ℝ => (∀ j,0≤p j) ∧ HasSum p 1
    let F := fun (p : ℕ → ℝ) (d : ℕ) => ∑' j,p j*(r^d)^j
    let peel := fun (p : ℕ → ℝ) k d => (F p d-(∑ j∈range k,p j*(r^d)^j))/(r^d)^k
    (∀ p,law p → ∀ k d,p k≤peel p k d ∧ peel p k d-p k≤r^d*(1-∑ j∈range (k+1),p j)) ∧
      (∀ p,law p → ∀ k,Tendsto (peel p k) atTop (𝓝 (p k))) ∧
      ∀ p q,law p → law q → ∀ N : ℕ → ℕ,Tendsto N atTop atTop →
        (∀ j,F p (N j)=F q (N j)) → p=q := by
  intro law F peel
  have bounds p (hp : law p) k d : p k≤peel p k d ∧ peel p k d-p k≤r^d*(1-∑ j∈range (k+1),p j) := by
    let x := r^d
    have px : 0<x := pow_pos hr.1 _
    have unit : x≤1 := pow_le_one₀ hr.1.le hr.2.le
    let V := fun k : ℕ => ∑' j : ℕ,p (j+k)*x^j
    have summ k : Summable (fun j : ℕ => p (j+k)*x^j) := Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hp.1 _) (pow_nonneg px.le _))
      (fun i => mul_le_of_le_one_right (hp.1 _) (pow_le_one₀ px.le unit))
      ((summable_nat_add_iff k).mpr hp.2.summable)
    have shift (g : ℕ → ℝ) (s : Summable g) k : (∑' j,g (j+k))=(∑' i,g i)-∑ i∈range k,g i := by
      linarith only [s.sum_add_tsum_nat_add k]
    have refr : peel p k d=V k := by
      dsimp only [peel,F]; change ((∑' i,p i*x^i)-∑ i∈range k,p i*x^i)/x^k=_
      rw [←shift _ (by simpa using summ 0) k]; dsimp only [V]; simp_rw [pow_add,←mul_assoc]
      rw [tsum_mul_right,mul_div_cancel_right₀ _ (pow_pos px _).ne']
    have next : V k=p k+x*V (k+1) := by
      dsimp only [V]; rw [←(summ k).sum_add_tsum_nat_add 1,sum_range_one];
      simp only [zero_add,pow_zero,mul_one]; rw [←tsum_mul_left]; congr 1; apply tsum_congr; intro j
      rw [show j+1+k=j+(k+1) by omega,pow_succ]; ring
    have nonneg : 0≤V (k+1) := tsum_nonneg (fun j => mul_nonneg (hp.1 _) (pow_nonneg px.le _))
    have top : V (k+1)≤1-∑ j∈range (k+1),p j := by
      rw [←hp.2.tsum_eq,←shift p hp.2.summable]; exact (summ _).tsum_le_tsum
        (fun i => mul_le_of_le_one_right (hp.1 _) (pow_le_one₀ px.le unit))
        ((summable_nat_add_iff _).mpr hp.2.summable)
    rw [refr,next]; exact ⟨by linarith only [mul_nonneg px.le nonneg],by
      linarith only [mul_le_mul_of_nonneg_left top px.le]⟩
  have limit p (hp : law p) k : Tendsto (peel p k) atTop (𝓝 (p k)) := by
    have top := (tendsto_const_nhds (x := p k)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const (1-∑ j∈range (k+1),p j))
    simp only [zero_mul,add_zero] at top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := p k)) top
    · exact Eventually.of_forall fun d => (bounds p hp k d).1
    · exact Eventually.of_forall fun d => by linarith only [(bounds p hp k d).2]
  refine ⟨bounds,limit,?_⟩; intro p q hp hq N large eq; funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have same j : peel p k (N j)=peel q k (N j) := by
      dsimp only [peel]; rw [eq]; congr 2
      apply sum_congr rfl; intro i hi; rw [ih i (mem_range.mp hi)]
    exact tendsto_nhds_unique ((limit p hp k).comp large)
      (((limit q hq k).comp large).congr (fun j => (same j).symm))

end BooleanCube
