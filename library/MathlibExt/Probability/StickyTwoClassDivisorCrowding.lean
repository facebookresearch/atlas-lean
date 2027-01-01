/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Many alphabet sizes behind the same repeated-label runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan introduces walks on a state space. The transition here copies the previous
address or draws from a two-level stationary source.
-/

@[expose] public section
namespace MathlibExt.Probability.StickyTwoClassDivisorCrowding

/-- **Unlabelled no-change probability for two equally weighted stationary classes.**
The two classes have positive sizes $m,n$. Each class has mass one half, shared equally
among its labels. Let $0\le r\le1$. At each step toss a fresh coin independently of the
past: with probability $r$ copy the current label, otherwise draw independently from the
stationary law. Starting in that law, observe whether all $k$ transitions leave the label
unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan studies transitions of a random walk. This copying mechanism has two
classes of stationary atoms and the observation omits their names. -/
noncomputable def trace (m n k : ℕ) (r : ℝ) :=
  ((r+(1-r)/(2*m))^k+(r+(1-r)/(2*n))^k)/2

private def half : ℕ → ℕ
  | 0 => 0
  | k+1 => 3*half k+1

private theorem twice (k : ℕ) : 2*half k+1=3^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,←ih,half]; omega

/-- **An entire nonconstant run curve can conceal arbitrarily many integer alphabet sizes.**
For each natural $L$, one pair of distinct repeat probabilities strictly
between zero and one works for $L+1$ stationary inventories. As the index
increases their total alphabet sizes strictly increase. In every inventory
the first class has more labels than the second, both multiplicities are
positive integers, and the common copying probability of that inventory is
strictly between zero and one. All nonnegative run lengths give identical
readings across the inventories; the witnessing curve may depend on $L$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan motivates finite random walks. The construction arranges many integral
source multiplicities behind fixed repeat levels, rather than merely allowing real class sizes.
-/
theorem crowd (L : ℕ) : ∃ s t : ℝ,0<s ∧ s<t ∧ t<1 ∧
    ∃ m n : Fin (L+1) → ℕ,∃ r : Fin (L+1) → ℝ,StrictMono (fun i ↦ m i+n i) ∧
      ∀ i,0<n i ∧ n i<m i ∧ r i∈Set.Ioo (0:ℝ) 1 ∧ ∀ k,trace (m i) (n i) k (r i)=(s^k+t^k)/2 := by
  let K := 2*half (L+1)
  let H := fun i : Fin (L+1) ↦ half (i.val+1)
  let W := fun i : Fin (L+1) ↦ 3^(L-i.val)
  let m := fun i ↦ K*H i; let n := fun i ↦ W i*H i
  have kpos : 0<K := by simp [K,half]
  have hp i : 0<H i := by simp [H,half]
  have wp i : 0<W i := pow_pos (by decide) _
  have kdef : K+1=3^(L+1) := twice _
  have div i : W i*(2*H i+1)=K+1 := by
    rw [kdef,show 2*H i+1=3^(i.val+1) from twice _,←pow_add]
    congr 1
    omega
  have two i : 2*n i+W i=K+1 := by dsimp only [n]; nlinarith only [div i]
  have rel i : 2*m i*n i+K*n i=(K+1)*m i := by
    change 2*(K*H i)*(W i*H i)+K*(W i*H i)=(K+1)*(K*H i)
    nlinarith only [congrArg (·*(K*H i)) (div i)]
  have ord i : n i<m i := by
    apply Nat.mul_lt_mul_of_pos_right _ (hp i)
    have enough : 3≤2*H i+1 := by have := hp i; omega
    have h := Nat.mul_le_mul_left (W i) enough
    have w := wp i; have d := div i; omega
  have mono : StrictMono (fun i ↦ m i+n i) := by
    intro i j ij; have hval : i.val<j.val := ij
    have h := Nat.pow_lt_pow_right (by decide : 1<3) (show i.val+1<j.val+1 by omega)
    rw [←twice,←twice] at h; change 2*H i+1<2*H j+1 at h
    have u := Nat.mul_lt_mul_of_pos_left (show H i<H j by omega) kpos
    have v : W j≤W i := Nat.pow_le_pow_right (by decide) (by omega)
    have ti := two i; have tj := two j; change K*H i+n i<K*H j+n j; omega
  let t := 1-(K:ℝ)/(4*(K+1)); let r := fun i ↦ (3*(m i:ℝ)-2)/(4*m i-2)
  have pk : 0<(K:ℝ) := by exact_mod_cast kpos
  have dt : 0<4*((K:ℝ)+1) := by linarith
  refine ⟨3/4,t,by norm_num,?_,?_,m,n,r,mono,?_⟩
  · dsimp [t]
    rw [lt_sub_iff_add_lt,←lt_sub_iff_add_lt']
    norm_num
    apply (div_lt_iff₀ dt).mpr
    linarith
  · dsimp [t]; linarith only [div_pos pk dt]
  · intro i; have nn := Nat.mul_pos (wp i) (hp i); change 0<n i at nn
    have pn : 0<(n i:ℝ) := by exact_mod_cast nn
    have pm : 1≤(m i:ℝ) := by exact_mod_cast (show 1≤m i by have := ord i; omega)
    have den : 0<4*(m i:ℝ)-2 := by linarith
    have id : 2*(m i:ℝ)*n i+K*n i=((K:ℝ)+1)*m i := by exact_mod_cast rel i
    refine ⟨nn,ord i,⟨div_pos (by linarith) den,(div_lt_one den).mpr (by linarith)⟩,?_⟩
    have re : r i*(4*m i-2)=3*m i-2 := div_mul_cancel₀ _ den.ne'
    have f : r i+(1-r i)/(2*m i)=3/4 := by
      apply mul_right_cancel₀ (show (2*(m i:ℝ))≠0 by positivity)
      rw [add_mul,div_mul_cancel₀ _ (by positivity : 2*(m i:ℝ)≠0)]; linear_combination re/2
    have g : r i+(1-r i)/(2*n i)=t := by
      have nk : 0<4*((K:ℝ)+1) := by linarith
      have te : (1-t)*(4*((K:ℝ)+1))=K := by
        dsimp only [t]
        rw [sub_sub_cancel,div_mul_cancel₀ _ nk.ne']
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by positivity : 2*(n i:ℝ)≠0) den.ne')
          nk.ne')
      have factor (a b c d : ℝ) : a*(b*c*d)=a*b*c*d := by ring
      rw [factor,factor,add_mul,div_mul_cancel₀ _ (by positivity : 2*(n i:ℝ)≠0)]
      linear_combination (2*(n i:ℝ)-1)*(4*((K:ℝ)+1))*re + (2*(n i:ℝ))*(4*(m i:ℝ)-2)*te - 4*id
    intro k; simp only [trace,f,g]

end MathlibExt.Probability.StickyTwoClassDivisorCrowding
