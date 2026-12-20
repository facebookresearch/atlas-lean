/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Two low-count slice tests determine independence of an exchangeable split

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan gives the uniform joint law required of two distinct
evaluations of a pairwise independent hash family. The two-slice criterion for exchangeable counts
is local.
-/

@[expose] public section

namespace MathlibExt.Probability.TwoSliceExchangeableSplit

/-- **The zero, singleton and doubleton slices force separation of an entire split-count law.**
A positive summable total-count mass on the natural numbers is split into two counts.
Conditional on the total, each ordered bit word with $i$ ones and $j$ zeros has weight
$B(i,j)>0$, with unit weight at the empty word. Marginalizing the next bit gives the
Pascal recursion, so the splitting rule is exchangeable and consistent across totals.
Write $J(i,j)$ for the joint mass, including the number of bit orders. Suppose slices
one and two are each proportional to slice zero as functions of the second count.
Then the whole joint table factors: its cross products with the zero row and column
agree at every entry. The total mass's successive ratios, multiplied by the next count,
must be an arithmetic progression with slope in $[0,1)$. Thus two conditional slices
suffice without specifying a parametric law for either the splitting bias or the total.
Normalizing the supplied summable masses does not affect any conclusion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan specifies the uniform joint law of two distinct hash
evaluations. The two-slice test and the restriction on the total-count ratios are proved here. -/
theorem twoSlices (p : ℕ → ℝ) (B : ℕ → ℕ → ℝ) (pp : ∀ n, 0 < p n) (finite : Summable p)
    (bp : ∀ i j, 0 < B i j) (unit : B 0 0 = 1) (pascal : ∀ i j, B i j = B (i + 1) j + B i (j + 1)) :
    let J := fun (i j : ℕ) ↦ (Nat.factorial (i+j) : ℝ)*p (i+j)*B i j /
      ((Nat.factorial i : ℝ)*(Nat.factorial j : ℝ))
    (∀ j,J 1 j*J 0 0=J 1 0*J 0 j) → (∀ j,J 2 j*J 0 0=J 2 0*J 0 j) →
    (∀ i j,J i j*p 0=J i 0*J 0 j) ∧ ∃ d : ℝ,0≤d ∧ d<1 ∧
      ∀ n : ℕ,(n+1 : ℝ)*p (n+1)=(p 1/p 0+n*d)*p n := by
  intro J first second
  have jp (i j) : 0<J i j := by dsimp only [J]; positivity [pp (i+j),bp i j]
  have start : J 0 0=p 0 := by simp [J,unit]
  let R := fun n : ℕ ↦ (n+1 : ℝ)*p (n+1)/p n
  have bal (i j : ℕ) : (i+1 : ℝ)*J (i+1) j+(j+1 : ℝ)*J i (j+1)=R (i+j)*J i j := by
    dsimp only [R,J]; rw [show i+1+j=(i+j)+1 by omega,show i+(j+1)=(i+j)+1 by omega]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [(pp (i+j)).ne']; rw [pascal i j]
  let a := J 1 0/J 0 0; let b := J 2 0/J 0 0
  have ap : 0<a := div_pos (jp 1 0) (jp 0 0)
  have one (j) : J 1 j=a*J 0 j := by
    dsimp [a]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (jp 0 0).ne').mpr (first j)
  have two (j) : J 2 j=b*J 0 j := by
    dsimp [b]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (jp 0 0).ne').mpr (second j)
  have row (j : ℕ) : (j+1 : ℝ)*J 0 (j+1)=(R j-a)*J 0 j := by
    have e := bal 0 j; simp only [Nat.cast_zero,zero_add,one_mul,one j] at e; linarith only [e]
  let d := 2*b/a-a
  have step (j : ℕ) : R (j+1)=R j+d := by
    have e := bal 1 j; simp only [Nat.cast_one,Nat.add_comm 1 j,one,two] at e
    have h : R (j+1)*a=2*b+a*(R j-a) := by
      apply mul_right_cancel₀ (jp 0 j).ne'
      linear_combination -e+a*row j
    dsimp only [d]; field_simp [ap.ne']; linarith only [h]
  have rates (n : ℕ) : R n=R 0+n*d := by
    induction n with
    | zero => simp
    | succ n ih => rw [step,ih]; push_cast; ring
  have pm (n : ℕ) : (n+1 : ℝ)*p (n+1)=(R 0+n*d)*p n := by
    rw [←rates]; exact (div_mul_cancel₀ _ (pp n).ne').symm
  have rp (n) : 0<R n := div_pos (mul_pos (by positivity) (pp _)) (pp _)
  have non : 0≤d := by
    by_contra! neg
    obtain ⟨n,lt⟩ := exists_nat_gt (R 0/(-d))
    have t := (div_lt_iff₀ (neg_pos.mpr neg)).mp lt
    have h := rp n; rw [rates] at h; linarith
  have small : d<1 := by
    by_contra! big
    have low (n : ℕ) : p 1≤(n+1 : ℝ)*p (n+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pm]
        have e := mul_le_mul_of_nonneg_right big (show 0≤(n+1 : ℝ)*p (n+1) by positivity [pp (n+1)])
        push_cast; nlinarith only [ih,e,mul_pos (rp 0) (pp (n+1))]
    have s := (summable_nat_add_iff 1).mpr finite
    have h : Summable (fun n : ℕ ↦ (1 : ℝ)/(n+1)) := by
      apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ (s.mul_right (p 1)⁻¹)
      intro n
      rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (pp 1)]
      simpa [mul_comm] using low n
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp; simpa using h
  have factor (i : ℕ) : ∃ c : ℝ,∀ j,J i j=c*J 0 j := by
    induction i with
    | zero => exact ⟨1,fun j ↦ (one_mul _).symm⟩
    | succ i ih =>
      obtain ⟨c,eq⟩ := ih; refine ⟨(i*d+a)*c/(i+1),?_⟩; intro j
      have e := bal i j; rw [eq j,eq (j+1)] at e
      have rate : R (i+j)=R j+i*d := by rw [rates (i+j),rates j]; push_cast; ring
      rw [rate] at e
      field_simp; linear_combination e-c*row j
  refine ⟨?_,d,non,small,?_⟩
  · intro i j; obtain ⟨c,eq⟩ := factor i; rw [eq j,eq 0,start]; ring
  · intro n; simpa only [R,Nat.zero_add,Nat.cast_zero,zero_add,one_mul] using pm n

end MathlibExt.Probability.TwoSliceExchangeableSplit
