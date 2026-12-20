/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set
universe u

/-- **Composite independence tests realize precisely the channel coding LP powers.**
Fix a channel $W$ on finite nonempty alphabets and a positive message count $M$. The null
samples $X$ from a chosen prior $p$ and $Y$ from the corresponding channel row. Under each
alternative, $X$ retains that prior and $Y$ is independent with arbitrary law. Tests valued
in $[0,1]$ must accept with probability at most $1/M$ for every alternative. The attainable
null powers, multiplied by $M$, equal the attainable objectives $\sum_{xy} W(y|x)r_{xy}$
of the linear relaxation: $0\le r_{xy}\le\pi_x\le1$, $\sum_x\pi_x\le M$, and
$\sum_xr_{xy}\le1$ for each output $y$. Zero prior entries are permitted. The two objective sets
also agree for any real reward table $W$; row normalization is needed only for the
probabilistic interpretation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §22.3, pp. 429–430, identifies the optimized composite testing bound for a
channel with the coding LP of §18.7, (18.21)–(18.22), p. 368, after scaling by the message
count. This formalization proves equality of the entire sets of attainable objectives, including
zero prior entries and arbitrary real reward tables.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem composite_test_relaxation {X Y : Type u} [Fintype X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℝ) (M : ℕ) (hM : 0 < M) :
    let prob := fun {I : Type u} [Fintype I] (p : I → ℝ) => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
    {v | ∃ (p : X → ℝ) (t : X → Y → ℝ), prob p ∧ (∀ x y, t x y ∈ Set.Icc 0 1) ∧
        (∀ q : Y → ℝ, prob q → (∑ y, q y * ∑ x, p x * t x y) ≤ 1 / M) ∧
        v = M * ∑ x, ∑ y, p x * W x y * t x y} =
      {v | ∃ (π : X → ℝ) (r : X → Y → ℝ), (∀ x, π x ∈ Set.Icc 0 1) ∧ (∑ x, π x) ≤ M ∧
        (∀ x y, 0 ≤ r x y ∧ r x y ≤ π x) ∧ (∀ y, (∑ x, r x y) ≤ 1) ∧
        v = ∑ x, ∑ y, W x y * r x y} := by
  classical
  intro prob
  have mp : 0 < (M:ℝ) := by exact_mod_cast hM
  have obj (p : X → ℝ) (t : X → Y → ℝ) (r : X → Y → ℝ) (eq : ∀ x y, r x y=M*p x*t x y) :
      (M:ℝ)*(∑ x, ∑ y, p x*W x y*t x y) = ∑ x, ∑ y, W x y*r x y := by
    simp_rw [eq,mul_sum]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; ring
  ext v; constructor
  · rintro ⟨p,t,hp,ht,hq,rfl⟩
    let r := fun x y => (M:ℝ)*p x*t x y
    let π := fun x => min 1 ((M:ℝ)*p x)
    have col y : (∑ x, r x y) ≤ 1 := by
      let q := fun b => if b=y then (1:ℝ) else 0
      have h := hq q ⟨fun b => by dsimp [q]; split <;> norm_num,by simp [q]⟩
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ,
        ite_true, one_div, q] at h
      dsimp only [r]; simp_rw [mul_assoc,← mul_sum]
      rw [← one_div] at h; have z := (le_div_iff₀ mp).mp h; linarith
    have nn x y : 0 ≤ r x y := mul_nonneg (mul_nonneg mp.le (hp.1 _)) (ht _ _).1
    refine ⟨π,r,fun x => ⟨le_min zero_le_one (mul_nonneg mp.le (hp.1 _)),min_le_left ..⟩,
      ?_,?_,col,obj p t r (fun _ _ => rfl)⟩
    · exact (sum_le_sum (s := univ) fun x _ => min_le_right ..).trans_eq (by
        rw [← mul_sum,hp.2,mul_one])
    · intro x y; refine ⟨nn _ _,le_min ?_ ?_⟩
      · exact (single_le_sum (fun j _ => nn j y) (mem_univ x)).trans (col y)
      · exact mul_le_of_le_one_right (mul_nonneg mp.le (hp.1 x)) (ht x y).2
  · rintro ⟨π,r,hπ,budget,hr,hcol,rfl⟩
    let x₀ : X := Classical.arbitrary X
    let b := fun x => π x + if x=x₀ then (M:ℝ)-∑ i, π i else 0
    have bge x : π x ≤ b x := by dsimp only [b]; split <;> linarith
    have bn : ∑ x, b x = M := by dsimp only [b]; rw [sum_add_distrib]; simp
    let p := fun x => b x/M
    let t := fun x y => r x y/b x
    have eq x y : r x y = M*p x*t x y := by
      by_cases z : b x=0
      · have hr0 := (hr x y).2.trans (bge x); rw [z] at hr0
        simp [p,t,z,le_antisymm hr0 (hr x y).1]
      · dsimp [p,t]; field_simp [mp.ne',z]
    have factor x y : p x*t x y = r x y/M := by rw [eq,mul_assoc]; field_simp [mp.ne']
    refine ⟨p,t,⟨fun x => div_nonneg ((hπ x).1.trans (bge x)) mp.le,? _⟩,?_,?_,(obj p t r eq).symm⟩
    · dsimp [p]; rw [← sum_div,bn,div_self mp.ne']
    · intro x y; refine ⟨div_nonneg (hr x y).1 ((hπ x).1.trans (bge x)),?_⟩
      rcases ((hπ x).1.trans (bge x)).eq_or_lt with z|z
      · simp [t,← z]
      · exact (div_le_one z).mpr ((hr x y).2.trans (bge x))
    · intro q hq; simp_rw [factor,← sum_div,mul_div_assoc',← sum_div]
      apply div_le_div_of_nonneg_right _ mp.le
      calc _ ≤ ∑ y, q y*1 := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcol _) (hq.1 _)
           _ = _ := by simpa using hq.2

end InformationTheory
