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
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A negative-root test removes an independent Bernoulli offset from a tilted-unimodal law.**
Take observed masses supported on $0,\ldots,n$. At candidate odds $u>0$, divide the mass
in bin $i$ by $u^i$, obtaining $z_i$.
For a source supported below $n$ and an offset independent of the source, removal requires
writing $z_i$ as a sum of adjacent rescaled source masses, zero beyond both ends. If $z$ is
unimodal the only remaining feasibility condition is its alternating-sum zero, the
polynomial root at $-1/u$. The feasible rescaled source is unique through $n$. No assumption
that the source itself is unimodal is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. The sufficiency of the negative-root test for removing Bernoulli jitter from
a tilted-unimodal count profile is proved here. -/
theorem unimodal_bernoulli_divisor (n : ℕ) (p : ℕ → ℝ) (u : ℝ) (pu : 0 < u)
    (pos : ∀ i ≤ n, 0 ≤ p i) (m : ℕ) (hm : m ≤ n) :
    let z := fun i => p i/u^i
    let x := Nat.rec (motive := fun _ => ℝ) (z 0) (fun i v => z (i+1)-v)
    let fits := fun (y : ℕ → ℝ) => y 0=z 0 ∧ (∀ i < n,y (i+1)+y i=z (i+1)) ∧
      y n=0 ∧ ∀ i≤n,0≤y i
    (∀ i < m,z i≤z (i+1)) → (∀ i,m ≤ i → i < n → z (i+1)≤z i) →
      ((∃ y,fits y) ↔ (∑ i∈range (n+1),p i*(-1/u)^i)=0) ∧
        ((∑ i∈range (n+1),p i*(-1/u)^i)=0 → fits x ∧ ∀ y,fits y → ∀ i≤n,y i=x i) := by
  intro z x fits up down
  have nn i (hi : i≤n) : 0≤z i := div_nonneg (pos i hi) (pow_pos pu _).le
  have step i : x (i+1)+x i=z (i+1) := by change z (i+1)-x i+x i=_; ring
  have partSum k : (-1:ℝ)^k*x k=∑ i∈range (k+1),p i*(-1/u)^i := by
    induction k with
    | zero => simp [x,z]
    | succ k ih =>
      rw [sum_range_succ,←ih,pow_succ (-1:ℝ)]; change _=_+p (k+1)*(-1/u)^(k+1)
      rw [div_pow,pow_succ (-1:ℝ)]; dsimp only [x] at *
      change (-1:ℝ)^k*(-1)*(z (k+1)-_) = _; dsimp only [z]; ring
  have root : (∑ i∈range (n+1),p i*(-1/u)^i)=0 ↔ x n=0 := by
    rw [←partSum,mul_eq_zero,or_iff_right (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0))]
  have unique (y : ℕ → ℝ) (eq0 : y 0=z 0) (eq : ∀ i < n,y (i+1)+y i=z (i+1))
      i (hi : i≤n) : y i=x i := by
    induction i with
    | zero => exact eq0
    | succ i ih => linarith only [eq i (by omega),step i,ih (by omega)]
  have forward i (hi : i≤m) : 0≤x i ∧ x i≤z i := by
    induction i with
    | zero => exact ⟨nn 0 (by omega),le_rfl⟩
    | succ i ih =>
      obtain ⟨lo,h⟩ := ih (by omega); have z := up i (by omega)
      constructor <;> linarith only [step i,lo,h,z]
  have reverse (endp : x n=0) (k : ℕ) (hk : k≤n-m) : 0≤x (n-k) ∧ x (n-k)≤z (n-k) := by
    induction k with
    | zero => simpa only [Nat.sub_zero,endp] using (show 0≤(0:ℝ) ∧ 0≤z n from ⟨le_rfl,nn n le_rfl⟩)
    | succ k ih =>
      let j := n-(k+1); have succ : j+1=n-k := by dsimp only [j]; omega
      obtain ⟨lo,h⟩ := ih (by omega); have eq := step j; rw [succ] at eq
      have mon := down j (by dsimp only [j]; omega) (by dsimp only [j]; omega); rw [succ] at mon
      constructor <;> linarith only [lo,h,mon,eq]
  have good (e : x n=0) : fits x := by
    refine ⟨rfl,fun i _ => step i,e,fun i hi => ?_⟩
    rcases le_total i m with left|right; · exact (forward i left).1
    have v := (reverse e (n-i) (by omega)).1; rwa [Nat.sub_sub_self hi] at v
  exact ⟨⟨fun ⟨y,f⟩ => root.mpr ((unique y f.1 f.2.1 n le_rfl).symm.trans f.2.2.1),
    fun e => ⟨x,good (root.mp e)⟩⟩,fun e => ⟨good (root.mp e),fun y h => unique y h.1 h.2.1⟩⟩

end MathlibExt.Probability
